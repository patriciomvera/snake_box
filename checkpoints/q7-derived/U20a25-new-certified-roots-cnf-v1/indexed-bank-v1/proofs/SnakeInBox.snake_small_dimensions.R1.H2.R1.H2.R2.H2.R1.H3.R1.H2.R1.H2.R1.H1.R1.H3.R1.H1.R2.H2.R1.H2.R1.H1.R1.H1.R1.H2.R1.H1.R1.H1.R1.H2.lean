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
    let pair : Nat × Nat := if page<104 then (if page<52 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then (0x378a010703bc042510030906025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f090102110803110e050c140b0d070302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010133ac101066040230ff6a01e00f10050408032d270e0c02018f1058080667060102b250302d1651060130ff02d11078061a4d070101e0100807040201f008040341050131ba1f200908703c070136bb0408250f2533070104b43284380c022806016e0c020424050103ad010503a9010503a038040321050130a303b357201d050101802d13031d181c070133d001801a030102e9019e2e31e1180809372024190b01314f1803010c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a050202d0110f11450503255b02021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,511) else (if page<2 then (0x1cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12040701990f09030735b90210010707060301e007090b040401bd01d70713040501d709110a0441060201d7190b04033e060202b30180121b1320060303d92fcc018d305001840c1108052d329c018d3001cf050a12010e11300c0236d7032404282506023484671040392f060301cf2109020420060301c11e11010e050304872f8603b240280504049d2ebc03ee100f071a0719090433df01f808110721060201c030020501af30110f031e060230a102bb01801f10410603318a018040200404318a01800206018802ff31a4020460411f1809032d02a530e62f10083960080402d23195100839250f2c0804019c2f8502bb018004062eea1b02bb166a40201018090201a50a2608020208070c0903070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d03150702039d050208480503019f182028040304872f8503f60c11140b070301c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090201e01807030e050204872f8503b3231d1430070303c4041c1904032f9902891f09030520100f0a27130425100c100202d231e008700e5a060331a901802f0e2238060330e002cb20510f07290703018732ff38019f09110e082109042f8501eb04400c307f0901030420100d0402e933b40c022c300f0a07020e0b041c0f11030d0f060332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a060335c908105e0f0c18081007080903050e00,641) else (0x1c11f180705030c070130ff02ca031c0809281810070e3b200b0e012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0101e01008073c05023801022020020218010230010310100202080102308601c01b21070188060333e5091728030185060333e50642030e7706033c01031c01030c01032f8502b301e11e040404872f8503d1093908071008090301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b08320807150305070901060101318a018008391f1816070202a101a916320107100313090201b7180828040332c4018040270721060333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c0390610040301c12e09070f050201c0200f10030c06025b019d329b7c11180603019f21380305019f1829030601c020180708070507013c0102039d300c03240502328c08670303202002021c0102300103101002020c0102380103180103080802020404020132a77c0460070950070232d35720030732d367104039050532d3774029040601bd01cf020d0210010e080301872f34bb026407111008074103050d00,496))) else (if page<4 then (0x36e605300f1c050233fb300801c7040301af08093f040301e333c620205009112e080301cf210b0420050331c61b213807180818080301c0270a0e040332c701af0f030534ab0186020635aa07083a040401af110205338c02d3080185040602d30870150338060402a301af1237040401c02711030401c03008030401c1300707040336f22d08030418060236ff010806190504019d5b30e672020c2f180f0a100b032d30d002bb2f10080199070533b62f091728034620080502bb01af14030602bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af11200110050301c10107630d0e01061910010e090232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c41030401c01b21030401c0201c03040301e11c020432d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f060330e2366901d71009080f030d11081f0e341e10032f853603c01e0e100603028f2d33c60c0401a10604378a09200304180d04081d0b060301c11621030401c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c35080333fc6122030503c0042510040331863b040801991c0c070301c01b210309030c050800,561) else (if page<5 then (0x36de24190a12050302ff30f9310197380504018e322f030432f004b702052f85028b02160201a61a2511090504a80f0709040301e32d01f72f850494120507080201c0011622040301c0011f18040401c02117030436e3380505120106070204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0237820c2c0202050236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050232fc0180610a054b060230871b028301804e12100146090202a62f9902a8030731913004720f0c3f070201e10a0c083c050233d16122030333fc610310040433fe07020e040501a708020707020f070334b30186020635b20712010e050301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c350f1c0c050700,603) else (0x36e303090318290602038c0c09030536da1104031c2506020c038408020b02151e13090236da28020636fa081904060e060230e0038c01020c091b130a0c1f0b012d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f181906034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c240402038c0441060e07060236da2503350403601f03060b0c21070332a55940241b091803180901039538040612030315080104872eea1c03a90188050233d010285006160438080231b8019f18030431e740300e0a1806030189018734c80206061711080332d458680f04033001cf12120c30060201e0130c032d05022008781f0403338450204709172807022e2d33af01803e061427080258575006130708111f090201f92f8503ea0921050301c10e12030301e302a42f8502d80192200a070301c0010e11040433c6112f0a0707031e08100609081b0204011e12022f8502b301b7092f050336d7071110012e06032d33fb01b73018050333ac097603020211070301c0011f010e050336a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f0139060336ef1001070729060301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb0188210704019f22020501b70a200304018e1130030533b1018e30110405018e320f12170714050800,620)))) else (if page<9 then (if page<7 then (0x2f33e21a10191106025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f04042f853f02fc26090504030c0903041806032d33a4028408384f010207180a04030c0903150706032d33b12801c80f09100b04190a02319360206711050231f32070082b050101805b150c030917070236da301d0328050103ad30ce3017100801a0070230a502f16011013e0602028f2d01f9308601db21071c20082c0b0232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a201914304042f8503b31f0e1302010c2009021f01402830050332f003a641071424060331b87a064017050301b72808180402348512080711050331b80180400116090f07022e33e77606041706042d33f901af05080410010e090401ef010801bd2001b608120807120e090230a402f1017930050302a301af30030401da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050401c01f0811040302850804032d050403860d01020712060711080a0301850e130f120707070231a93001873a07010624080130ff02ca03041107060b03130a1f110f062d162312012d33f901df120e050301c01f19030430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420050300,589) else (if page<8 then (0x2a7319510085e16060233a3045d0a0c5006015b30fc02d2110e423e064f0901038131c108491f061b070233d1610f0c4b050133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d0202d231d8107e2205022d34aa04018301072107022d34b2042054111f070235a60b010705050336da0c09031c050235a9083860040333a34c030c1018060232fc0180610a0513060201b52d33d004019405042d31d101f807113057070401e12d33f25a1c09060333d1220278040f060236de1d020536e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c06035b34d60702077e0a20080231865b20083d1b060231865b200838061a070231b83740490403318a018002052eef02b35d23083817070232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050101b501b5019d2f8502f2413828080232a4200180410f0f050c08022fac6401a8183f18110e321808330c0131b87a060859050201f92f8503b3372a050201b43293441b1232050700,603) else (0x2e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020a03040506071110050306013b1630140101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101bd4101180402019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060101b1020e020d053c070202860332060705040291022e020805051c080230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050101f831d1030c10080c0c101103240e660e0133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c1304032ef1029544201807030c0d1c0a0235a90838510f0502368f381f060a5c060133a3045d0a0557060102b343020402db1b3d41040201b632fc2040180f13070202f63d380952050102ba33bd14532450050700,559))) else (if page<11 then (if page<10 then (0x1b5019d31e17e3802010e08032d33f901b7280811060434b37e08320107071f080201c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05021001e10707090712070130010220200202100102380103180802021e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be11290705190b06010181060d00,381) else (0x1b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c0709060435b2413a122f0507018a45181e051306055a03d5080705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301b90739030501c01920030501d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060202d231e0087e3426060201b6231820071806025a318e01e01f140c2101210d060b0710290f03019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b01018008170e0a510807010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b02019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f02080900,613)) else (if page<12 then (0x33ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060232d301a70821080711070230fe03d20f3a040330df039b2908110503019d31a9724e2e0a060330fe03d20f3204042d31d602a301c0040530a402a301be0230050402a301c0012f0805032d3294038d0742050401c03001070721060101c0300807031e0601028e32c637087e3b060332934030080c05022d33a95001a80711100f20090333ae297738040433ae29018827040401b70a2618040335ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e09035b34ab0801c0040433df01dd020601a7080623040501af300811040401c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601100f102021030409250f13290c02318a0180370c142106022eea1b02bb166a1f4110080235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a8100a0e050332d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0404019f111001200e1011080900,569) else (0x2a060903020418060a09000180010131e008413d040234b208512d040202e90940121b62060103ad02040847050232a91d42030210100202180103080840030120023e03013808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d07010838020262010320180202300103101002023001031008080301400103200206030120100f077d050240010320040202020204030131b108473f0402201f0202300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f7828080600,410))))) else (if page<19 then (if page<16 then (if page<14 then (0x32bd010104a6010104a20101049201010180010160010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020003860d010202033030080131f3120e3e3a260601039f290204032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c02222030050401a040100807030c07040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e0602039b2907090805020187339f380186210811070336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050401c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0101e0130507052b06025b32f5107e3b050333ef0f071208071917080230a403e102380710060201c0012e030432f004b7020536ef380709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060133ef0f07120f191f070201f00807030213060235901d04387f070218080336ef180f1107090f0702379c041701020c060236fb1b0a1a0408070a0800,466) else (if page<15 then (0x18060100c03050302bd60120306028e01801f020a020109080232d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070130875602a0301019080f162f300b0101b45a30875601d1320e0f30050c100808252f0c24120134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c0309050202fd31d37e03040809111d110203180d01542b030608030904140901348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b00b0200,537) else (0x180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e070133d101052d32cf0180610f18060233d1611b0c0402027e6010020d09380c0900,399))) else (if page<17 then (0x31e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a0130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a010306380e0900,416) else (if page<18 then (0x18d33170a1e05022f8502bb019f241d17060233af01034001032008020201bd120e0a180503020602020401030201914d030a1202040809012eac03b337400907060101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012f8502d91108090719101909022ec910550401d2010904031503191016030f022eea1b01bb0196193128017709012eef03aa081376050102bd31dd0191031c180805232e0a510c0131d0071107090107073f090301e302d130f60721010e29162a0a0230e202e7031c050403050f09182708060b5010012eef03aa083e4b050102e930a302ea090f031610082d13480c012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060132f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e030202e9094d20040402e909521b23200602019e329f09681805023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f1107017a06082513211710080130a20390030710041559060a0e100c00,599) else (0x28e33a408285d11022108034330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090230861b02d801823018060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e010915090101bd330f03021306012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c001970303202002022001031010100301308702ce19100f140c2103324b0b0232bb7010124e1f09013709022f8501eb0180601f0903062f090233946d13601f03152908022e01b501f72f8501db30480801852a210b0202bc308702e70403090f05041721013415020b0b1e12025a308701f730401f051b21200f062f1c0e022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050402d7101f0302041a1e080702a13220071701153a20100a0233fe070920040433fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030151610a053f05020180610a050f30060201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03010f10140c560f330d0b09012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d0183172808110800,548)))) else (if page<22 then (if page<20 then (0x33a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b09022f8502a26977110f10070201e32d34c7071148060360019b042216210603328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c02018070302140700368f01010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03011b03cc021c10053b07015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030101ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f020333980104329118370303019d2f8603ad022b40060220200202339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050102e933921b0a1707280622090301f00f05051e191f110800,477) else (if page<21 then (0x36f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060132d42501b221070502018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e0101100101380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b0133ef0140410311270702038c0441060e07060236fc1d0309120309140800,433) else (0x31d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901a042018036071809011f01210d014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280901050108090232f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10160800,438))) else (if page<24 then (if page<23 then (0x1bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f043030230a3038a02022505022eef03902303022eef02ea20200905022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f070133d6126e0301121b53030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060133d130042d163d060101e0180703023c0601019d31a9681810301f31080101e0180711040201e01f020501f80703020c30060101d8081f060a2006022eea01ce7c4450012c1a29090133cd1051030232a738312804012eef03b3020302f0435d230401018901b432ee100f140c050c070c1d10050a2a1f1101019d2f8603a307700502019d329118106705022eac03a31003042eef02ea211f0927060303a310081f40050210081f3010050230a303a211081f310f1908012f85028b43250b370e083f0306080c0230fa5f202009050630b765202003183f0a07180a01018a31d502d2380199050230a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a040340090773040301c0201f0302040601329f035d200402028f31e1102e7d020103180900,551) else (0x30a17201e8093f2246070201ff061220040234c2087803030851271f040234b3770f13160502028f01cb2f8502e2415f0828080132be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f0402400102082002012f8602b2018040010e111f080134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a64838060301b70a020401b709011618050210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f850104432eac048a03032eef03bb4f030320200202201808030101c1010501c0010e08210502338c03f301160404318a018d330f080a17070202be2e32cb437a160602308702ef371020263b0703019d5a2eac028b01c03f06042f85028b01c0013e111007022f8602a3101c018b1d2b090709016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101b90720190602190700,513)) else (if page<25 then (0x18040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c020434d43503091805012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d77908070907410801028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d4516e030333e767020432f5304f1f040335bf010434e8010433a567070140050120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d84318081f190f0802020e0202040c30030133d010413d232f190700,409) else (0xf1020560f1320070202bc32f10c10202809250a1819070d0d012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f030501806f10060338060230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c0201e011b0600,430)))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then (0x3087018601e1030c15100b2101070825450e0230b502e7030c10051b210107081a0b1233081001039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b040304390601200103040838030120010304100202020e020208083003014001020420020136d703221d031e0601028f33801c030d0f1907050c100f050c150a25051a13012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db018003012ef102d92018077d06015b02a52ef102d02005230703308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e100501028e339c0f09072005230d2102400d1c0e00,524) else (if page<28 then (0x308501f601f1182711070504200a000180010132e102cc01850e4c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d231f080135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d319101804048080603060e1309180710011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080331d0251a0a170708070330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f04012ef202d303130a031308165208120c0101c03f020501fe0105040810060134ae03100f1e0500,509) else (0x19d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f060202bf019c31d43c4f3009070232ac01804708350503432fe001dd4f0a271a150a073f050c030180403f0302040602019d31910180404503180701318a01800e290a20060234eb3f0808317f0603018041023c040334881b023c5f200a0702018040013e040433b301ff212136103007040180411e2005050301b5019d31d00f30030205071f0a26081b020517110133e808530d08061b140a120a0135f7630c10061d030a11090103f031bf3c4749050232e102c90801884105025a33a23c2522050330e60180063d0419060235af3c4738110502019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f300905037302018b062d05040c060f1e040434b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f050401c1023c030433cd450f0a1312380a080335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e09200800,600))) else (if page<30 then (0x32860104329c020c0303328a01042eef03b30204329c06020432880408030331ef061a0a170703064f090231d0251a0a1707080a080332b809084604024040020202da40192d2a05022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b30204329c06020402043703032eef03bb020432880105020c0204328c082f0303202020030102b1261909080503019d309101c03f07030770080234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070132e601800f0838111f0901370a010180601f03020c060201eb01e01f060b050203d92f8502b21b021c601f0909030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f09010707020180601f0309053007010180601f03060b06020180601f060b01022d080101b543319742021c1f1108032d33e9601f030e07290801018901b532ac4808304e31080232ac01804708302106010180400b34031e200700,475) else (if page<31 then (0x2cd3e0503300a0e070201af12020501b70a300707050235aa1237010605060101c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080102d0182a067805012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f060102f310020d0207086d08016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef03900204038b052b0303328a01042eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11806052d1111273f0c010180023e0301018001032004020202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e4f20210500,430) else (0x41ad00202041acf02024001020180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a0818080706020b01030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601373e02493e0504018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380802013c010238080202040402014002022504002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e0601338d03ca0711132c06022d31ba5a038d070809271805240b00,384)))) else (if page<35 then (if page<33 then (0x30a302da40030333ad070946040233c601033398010332a93d02022e338f202604021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080130a302da4071040232911868030201b430a103950d0c045907022e70329f205118060131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030233b209710303370920510612060107051c170a1707080a500f0b0133ad0704057b050230c702b30130070a7a070233b80104329b0e7203023384101a2512510e070131fe01c828010e090315160a080b0132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002011001020801020240020106020601051c2107012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c270400,436) else (if page<34 then (0x19d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030334ab010433de4f070908050130e203e70708410502028e32f44708402e3b070230a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a1040130a102da400302018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010230a302da30100905027132a3020430a3039d020433b4010532970c02040180050101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020333ad070920040231e0370205329007090917050231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717120602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e280400,473) else (0x34b3010533cf087e030435aa0708030334d8010433fe010435b20187020435b1010534a901860107040301e334ce09030433a10291305602060140080110010308023e030110010308043c030130a1028b0180471838060135ab0f1003050f080820560f3307012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207073107012d31d701d201f90621060234af020c640707020612090235a3070708040e2f0701039a4812030235a3070f12012e060135e301032d35b8020310010308010301e334dd020434850104358c010533d70186020435b1010503970801200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f18030302e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a061018200f090130ce018f100216093107022d33a901f80721050301f807120f040334d231780e08060c21080201f801062104040870100511020f12080234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f4008290500,455))) else (if page<37 then (if page<36 then (0x818020231d50478081205142008011b01d12c047c5010010f040a0109190e01400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001012e2d34b103035c018733d7030301e333cf080187040202be32f408285f050235b2721d030235d3010334b3771003022d35b0020331d90187020334dd01820203080802022e3584080186040333a75e020334d001045c018734ce030433f601045d34b1020533d701050377020401b633a54f0f0140290700,414) else (0x1b50e0c33040335ad023c7f040430e201a404183f05040180430c300404048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080202ba339c081720050507070d040726340e0235aa080801b0040335ad023c7f04034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878082e060031bc3e02019204010180010131ba021e7404020c044003013e010132c214020210010304083803011001030420202d0400,444)) else (if page<38 then (0x400808030133ad0203050e09181d34090202bd32ee031c051b03020517350b290d02339c031c140c051f320a15150b0234a220204838050301f9328f030204010e03150908201f0a0631100031f3120e7804012c339c1f080d0b0a1e09253b0b0101f00f030204380601019c319001804718050201ff06030731050132e102ca070711090404301f1011300d0132e102ca031c060b50070e0b0803250d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04025b2d33f82b027c0f07042d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f090712060235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f030535ab027c020d09060435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d07015a32de2f02044b25070332c402e71f05010e0c210a0f0e0e0c0301f00f0622040231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f040230e101a857060a20060201ff030607110f060201f7080622040302e833f60810040401ff060a180811060132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0101f730e1019f0838110f092e090231c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a330608300700,645) else (0x30a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c0301308702e73f210709253a0801100802020206020204043803011f20560f2b0501019d2f8603bb1f162a0601018901b433ad211010070e030707290c0102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701028e33ac0f20210f05210a151b0b01039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac350505174817100801038b18181f310f0601018001034001030e161a020e050132c402e71f050417051c01342d0d0c01018001034004020202020c03011001ec030a03340b070131fb186e030232933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800808310400,449))))) else (if page<45 then (if page<42 then (if page<40 then (0x319802b8112a06010e07040e2a07050207210703670e01af11300106080e130a03019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0133b8010371329b4b350401018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490b0a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b0132c304082f3e02090701712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010333ae01042eac038b183704022dfe02ea202004032f8602ea20190730060230a302f04b1f40310600,514) else (if page<41 then (0x30a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a0601370b0004b1010133b601023388010232cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c7007016701c03e01060b010a65090132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f51506010f060231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f06016b01f50a0e03010f0c54090102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b06022f5801a60f08200a07070901180c0201c03b03011c050301c03f1105020414070201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b7064208260251360800,538) else (0x34b201802202490b0c1c0803039803041f0404039807051a02041d0701339d01021c03020202080f0901370f060b0f1a120101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e1514040334a5018518030401fe01110d0a1606023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104370800,568))) else (if page<43 then (0x2e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501019e31e02907070927530801029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030135ab0f09180f09010710270e340c0134b30f0840040434b3171030191633070132f102047818050235ad020183030335aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070135aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b072106022d35a4060819050232d67a062d04032837202009180f0613090234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f370600,493) else (if page<44 then (0x8100202020e30030108200202021e20030101fc030c1014140601329b0e67030202f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060101f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050235a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0404018831bd1b02ce2c083818080702100c0234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e0220080131b80180080633050201e332cf01807b04080713080235aa20204811050301f807050c040335802d0183030501fb04080911050201f9020421040334a240480f12050318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301ff03110d0f05022e348401800870100612010e110b0101ff03020c0720060201fb041111160906015b33ae22132d37280703010605060709061a06380a00,525) else (0x1fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff040e0f040201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc03111304190601019e2f854601c518186810084f050b0136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a0101fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050101b432ca02022013060133ac01043381067a030232fb40710302019d309101c0490710055b080231e03709180851063a08000180010171329b0e2f040202f033101f4005013c390200,501)))) else (if page<48 then (if page<46 then (0x19d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012b01012ed44302b348282021070133d01107060317071a02033b0b0233c93f111003043907020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d050135aa0838470404018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff0504081005021301850e0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d070106080a09061a060101fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e0101820501018001015a32910410400501380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0309092f3c0600,513) else (if page<47 then (0x31b7057b030133ac067a03010411101703020c07024302a40304053306042f852702b3102009060301020b0109180f0306090301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f851a02b13f09270602019d3091180e01b20e110807110a032e338f0818040230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae1810085005015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf019001cf290711090201e80306081007030e4809012f30a25d3004018c3f090817080a0c021f031d0a07100111070902019d31d1180e200a07091809031f05020a0f070a10010e090b0302cb0f09180f0908100f030601470d01061220112a46400700,603) else (0x2fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a06012e33fb08100659110610090234d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101ff05030911050201a00f02070a050235ad0184010b1007060234b3010601e332cf018602770f120116090132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c06012d32ab335301ff0513095710250b0c0133d851019304180502019e32a929061f050333cd7c070718050333ef070f1004032c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a0f060203d930d90180030531a831080199040301f90611110e050201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180400500,531))) else (if page<50 then (if page<49 then (0x6020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a9372907070927490801140d021518101246080101b534a50477040201e333cf086f4005015b34b60864023e060135b2185f04040202023c030132e1038b3e08040202060202040438030131d240330233050134a50477030333d0180605150a36070335b2050c101d030c110713100b02020e0202040c0202080802025b2d33e0450183030507022d35aa0302033006012f33ff0184067203030e08022f33ff018a7503010d2b080135b2047515040235af01830e03022ff602cf7c0c092a410700,405) else (0x32f41f020409160140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37050331a701e007090b34123f080132f91b2103031b10113f040235b70a4031040232f91b322e0402338c080204339301402130050102db16014021062a07015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b072807091906013393014039090f06011c184815150e060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800103200103100404030110100202100e0202180103080802022d328402a7080642570703180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c0411050131a701cf0809110a463208022001020801020410450300,424)) else (if page<51 then (0x32fd284f0708050333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060102b33d432d130f060101f801061111050201f80712060a050220010308020e03013680361c0d040120010308040c03011b02cc02018c04031b02d1018903031b03cc020c200502081802021b02d1019903031b03cc021c04031010020210010308080803012001031002020236890d50060d05090106090120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393014051480600,387) else (0x31fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201f1030c15080403050c300a022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330903090c0309020a0304051407180a0d023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d1030218038666030230b71b02ea10572e060130e21b02fa4026050230cb5d045901c90505050404030502010504030e381c140233c90f1002030c030c36120e1f0c0132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b04000180010101b501b430a303a3102d060201e17132a008300e22070103d931e101870302019d31d9503f04025b01b333c6221d050235d301032d35a8020331e17710030235db01032d35b0020334dd0182020334bd02730303368237020308010301e33398360108050201e333d70186030333f60f020333cf06027e040435aa010533d5027707080120490800,505))))))) else (if page<78 then (if page<65 then (if page<58 then (if page<55 then (if page<53 then (0x33bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030120010310010304400202083840030101e0100b04033e3b070101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d0901200103040808030131d501e0100f410116200802600103041c020210010333db18090f0304031c0a100a02700103100103040c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090c0303017d080102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c404c0a00,442) else (if page<54 then (0x18001032008020202060202040408030101d718100302035107005a338e070168061b070101f00f030204050201af50020401f00f060318050133d010081c0d0e06010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101c801f90e01090601090807380b0101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b09350340080101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102394e0800,426) else (0x18219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f30180030130ff02ca030b0108080908031d1712330e01038d04030c15050104030b0103120601039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a3103e060701359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0233f403041807020b1102030a1023240e0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b01040397010403930104180402621805030804020a040333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c510400,397))) else (if page<56 then (0x34d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c9107821050131d902ca030c0808070a031d1003052d0e0201b43386205005091307012d5b34a22068040b12080101f807030e10050101ff03050907090601442eab01eb01804808100f1003060b012f2ec1047c040232f3710b071d0458070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d10410401070104411f02022eef02b33d43081722070106022003011c0101411f0f130401080103021010030118074137040235ad7e06030501fe0105010b0d0a07011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050134cc1c040756050001800101080102042002011e01011010020135aa1030560a0c06011801021c0408030135af01910f070401060101018219d62002085806021e04550b00,427) else (if page<57 then (0x2001032eea1b03cc051902025d080035af7c06030301fc03030e100501339d1f76030202e71f0204040b10205605020f10200452050235af01042101041d7c15030235af018b060f040135af01042d01042101041d01910a055c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104012eef02ea40103605017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c020121050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f01590600,365) else (0x1e007180c040501e01f0903082d0f070230f61f0502020f0f0a10050a0b0208090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a010f0907090308130a10162a0b011f0302043807030e2809010711070903050711180903180705040807190709190a021f0908010e0a181808021a02b10612070302040f20100b035b33ca2304120c18071209021f0302041a1e0106030f0a0233e8071119070315070301a001901f090f19100f0803030d0f0702030c0d0209110502080a0f021f050c010e0a170111070a025b319702c80e113806041f050202081606081f090308130a10050a0901270c0134c20103135a020231ba1f0504083f070426090135ab0d12090803111c241c0a0130fc02d31868040233950161030201885b33ed01035e060235c109373118050134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060130ff02ca1f09082010270e0b0a0135a90f314908050333de09680602060a0701045a1c030435ca6e080402046007000180010102041c030104041803010210020208081003016020025f040001fe0105040810060135ad0188020301fe01090b0d5e06000180010104021e0301040802020206180301181b02d1018d040204100202020e100301602002022d01f931e1280305090b0803041c0403011c03eb0202018002025d0400,547)))) else (if page<61 then (if page<59 then (0x712160302020e0202040c0202080810030131db01a9273908070935080201b432ee0f090722030408070903042e0e0202bd30ca02a41f140c0504081309290c0233843c0c030c110709030c260b02048931e1043d15050232f3018b020330e101a84f08060a060108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f020602ca03041805050501ff030204040401e01f060308050331e901e0011e09040430080201020c1005010e2d080203110b0903050c24080201e31c0903050f06031404060b0708210702030319090305141c080206070a0705040818180902010e09070908011f080302cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c240802031c090305032d070301e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a36600b00,555) else (if page<60 then (0x1e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c0202083802021030400301030b010907150b050c0703090409092610012d018834a5047720060102021c030135ab027b0804020206020204041803012810610300,348) else (0x31e82020030331d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd0203018934b102032d358b0204018934af0204018833d502018004023591010435b110400303359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a07000180010101e32b33a408285f0601019d31d93003032e01e033ac28203f060101e32b339c0817200a07070c0c07031e0e0132fa2b4f0302019e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b57030201e32b33a4304f05030808080301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf0187030334ab0186020435aa070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e010208080202060267030001e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407660a000180650200,420))) else (if page<63 then (if page<62 then (0x2d34df02025b010334b301025b34b1020201e333d70180030101e333ce1079040132eb0e122049080601018934b17e030233d70a0272040233ce09074037050231ff01d808100305074101150a0233cf0878030301b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e04017132a3020330a30104432eac039d030333b40c02410401028e308702e70f21010e050c0709350c017131e04020260501308702e71f0504171809020509250c0133e3010232c620020134fc030c1005130d0408100705030a1c0f0133e8010204b431f01b030110010103db31ef0205048831c202085e050202d231e8200947050201f92fa002b00f100908030c061b0b0332c401a701df20050c10270802048831c2020839250e070135ca0240290b050108010135ea044408060501040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d901800e6a0500,443) else (0x1e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e0802319702b0260202021c070234a3030309190b110440090134a60a031817090c3408012d34ba0203018934af094031050133c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030135ab027b030332ad18039a4b080502020602020404087104002d34e102025b34df0180700400,446)) else (if page<64 then (0x1c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050102cb030408090707020803153e0c0102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e333ce18070161060101e333e60701035e060130fc02ea07011051780700,491) else (0x5102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f09081006042f8502d911090f1907090f090302ca4603071001030b0803308d02d70a2004060287010901ff010901e70109018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f38070504180805090902580801d8080305080304082c0d0c030a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e1221080606027901c02e0208071f070302c9102f09070f0603018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f008060141050102ca030c090711031d2a09012eef039d0226040101c0300807040201c038060121050102cb26190908101a070102b41c251f17050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018070301860600,511))))) else (if page<71 then (if page<68 then (if page<66 then (0x2d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060301e010080106050331a701e007090b050431a701e0100803050401e0100206328101e70205020902040803550401d20a0410040403410a0231a701e0100b04033e07025f010a019907070a100f11300802010e09010f08071908035b34a1030903090c0c07050a0a280d0231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e080333c907070a07072a07040106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c00206018801b60a3004050199072120040531c40108019d30a901c02e020807070301f10703042105020804030d090204251c09020a3505050707090117090202c910111e040402c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac07180238050401c0013703042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca0418070202021a1a090502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f090101870c00,533) else (if page<67 then (0x2ca460307110505019401c0042c010303070302b81f021e040602b423020b131a050208031a1f05010805021001d010080a0706032e070a020389020305170304030509020c030c11100309030a090138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041c140c0309040f070302d9083007080505070104010131e801e10f2116020f0703019f29110804042d31f202b8030e2a060107071f0b0202e7030b011005040b0c2101150c0202c9100f11080710070333c907210f110117070434a3070718022f090708030a0711070d01031803040f0b027901e702080e050401b60a2e02080718070307090f1907090f07080222070818090f0304080201f807070a0725041803040d02030d0102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a07410101870900,493) else (0x2a937040c0c0703020d090102be0117020f05030401ec0405030338070201e019060533050207050309010f020d191f0a0202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c001370304081c0c190404018801b60a300807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030401913f0a0306070731030705060406070709050307121f0703060f070201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c040407190805030c150f04071507080c11100604018d01d603070907030c08022d02e303180404038907030e0a030b070201b60d040f0a1006040e0a07050a0a0709050a0a02510291100f30050301af121f030431d0281703070717070302ac210137040402d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f070307110604100f3803051220060106050301d70a1a030402ca3f0a170304060302d90804200c0403080a01870a00,524))) else (if page<69 then (0x19f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c938020502b3013903061001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f01090602050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401b7180821040401c02018030401e10e0907040301d007021e021d02050d01870a00,437) else (if page<70 then (0x2e2d32f901c01f050501c31c110304030c090309200605030c05040c0c14040809032d32f901df030531c401b60a1f04050a0e020807120604070402a5030801c107073a04057501a9172a0601070708022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b7092a0402080106031f0e0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c050302af2d11010907060201ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c16080101c020020501d7091e010513060101a31d020502a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040432a101df19030432a101c03008040401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405036001980711072906040a0e0208071106041c0c110c18071201870800,496) else (0x1e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e07080201980401980c03101904060207090f03040201881100018419d40201018419d3020101e0070903080442070110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060107110709010818070202a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b060302c81003050720060201b531d101ff110718060401f709190f0818060232ae01c3080704040804030d0b04110f08024f01b0220e12050301b728080a040302b1070831040402b8081021090e060233c907110e11050402bd100206110e0208070504110707020b041907032001c018070514060301c02b0d030331a402a50106050c30070401c0032d030401a80705020a020e2008042d32fb01df0305338701d01108072201870700,510)))) else (if page<74 then (if page<72 then (0x3a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d070201e3028d432ec70830025e019f300a041b02d1120703021329080331d501b3019f4104042f8501a201b007182206042f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e0208071118090301bf1001b010200f06041001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b133070a070510090201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d100f030601880700,592) else (if page<73 then (0x1e9010601c52018030402fa0e0907050a060102c0010502b3370920040213029d0e01091b130a1f0902319802c927180403080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b000201f72f8502d32f0502080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c0301083802022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f10040508040309040305070802328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a507111028072101880800,437) else (0x1dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c719100f040234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e0202333007012701ff07031502190205032d0b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202b1070831090e060202bb37020402e3070908040202be1e02040705021a0f050407240c030402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102cf031d031b0115070102bc1d020401e107111038050301e1030c1504030d28080301f1031110041c1c070302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9201807050a018a0700,495))) else (if page<76 then (if page<75 then (0x43c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101e103111020050401c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101bb0c1424040301c01b2103040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d33080130010124010122010102021b030201030830150a01019f1e2a030301bd0327180402019f1e301204020214020132ad01bb0b15240502019f1c25030301bb0520030332ad01bb0b1a1f0502019f340205061d1e01021206011001010105041b2418060301be4001060e018b0600,421) else (0x20010302040c030120080202040408030102e23e020220200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e2003050183019f0d1e1321060401c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d0101c0031d030d0f0602141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e030140080202020608018d0400,388)) else (if page<77 then (0x103002022f85038a02032020020220010310101003012f8502e31003050719100f090140010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f0702101802022f8502f3270810050201fb04030d040240010320010301c0201908040202060202040103019f302d03040301ae0201db120f0104070202ed060a030308060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060130873602c910100b05081007090b0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240040c018f0400,439) else (0x30903190308040d28090102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c0301400103019d31f62a0303100103019d329709080402071101061819060331c401c02e020807060202060202040418030131ef0103433196401001910500,414)))))) else (if page<91 then (if page<84 then (if page<81 then (if page<79 then (0x1a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301ef1107041e050401b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad130903080435070102bc010602b9010602b4010602b1010602ad180403113001940700,422) else (if page<80 then (0x4001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e020110010232812001c007110719070301a701c106110709171107100a0101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e030809012f8502d208190f1811070801400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030131d708100702031b1f080201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308101003012020020233b501032018080301400103200103020404030120200202201e02023808020238010318060201970400,416) else (0x20200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c020111300601029e241a06041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab110701400501200103080202022f8502cb0705130207013e090120010308043c030101f807030528050220010308010333ef010401b53393020402af180110040202b00304071a0f0602020e020204010302b00721030402bc0f0904030c060202af010602a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212201990900,393))) else (if page<82 then (0x4023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020101f90309020c0c042908021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03019b0600,429) else (if page<83 then (0x2021c030140100202020e0202040c1001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220023e019d0400,461) else (0x1b70930030401b70a2f0b040301a6070034fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e030140041c01a10400,363)))) else (if page<87 then (if page<85 then (0x32ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007090805015001a8070a07013707022e308d02c91f04032e32cc1804020b06030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0803010605020a010315090e120b0102b1170118090f11070134a3010d010901030d0a07160a0c0102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e08070301a60800,440) else (if page<86 then (0x1f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060102b007071107042d070134e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817020f20090102a8090309040402bc080403211b06012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e04030f04029d070718060431d101f807110e0220070202b007071107041e070201ff060230090f060102b007071a210e01a90700,432) else (0x30309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010309030903090c0c1409010503050410080f07020c09070c080503030c091305030c110801030c0903090c140702340c01f0030b01101103110c01b00c000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f90303212001ac0600,417))) else (if page<89 then (if page<88 then (0x1e333c70102030118051b0903210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe011110040201ff0810092005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e030102020c03010201fc01020403053302010a0b01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020105040503060a0e0802060809010f0820070101f00f03061b1d01b00700,431) else (0x1f80703020c30060101f107050c040401a907070a070722070101f80703021c05022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d0502042501f8030601e1010601c10702055b31cf01f80106110e0703019907070a07070220080101f807050c11050201e331cf01f80711050402b007070a10011f070102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b110701328801c10106030513200601b80a00060240030101f80304030e310601080103021030030102a4021303022501f8030411042d070132ab01f807070a10060201f906051309050202b0010631d101f80711040402b007070a0e02210701080103022002021010020201f80705130a20060102130a061d050101fb04030e27050201ff05011b1d050202041805011a060232ab01ff070a0709060301e404180504050302b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a060332822301fe01020b0110140c03070c0101c1030408090c200501b70900,526)) else (if page<90 then (0x40438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c19060102a1030b010b050b0218090101fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850390020102024003010401030220020201fc03110b0620060102f520080e040131cd01ff04180605150608013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101f9060a1719050201ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f807030202013901b80900,449) else (0x1b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101ff04081014050201fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102083801bf0400,386))))) else (if page<97 then (if page<94 then (if page<92 then (0x2d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020234a7010433d001045b33ce1f030302b70718030333e8010402af010502ab11070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c70900,313) else (if page<93 then (0x1004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e030133e804070904012001030408020202a10318090403080701041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb0400,338) else (0x1e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f806010e13050101f806011110050133cc1c04070401040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e01d10400,345))) else (if page<95 then (0x801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c0401db0300,333) else (if page<96 then (0x1fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020202b7070108040110020603011004020202020401e9040006021003010c01e70200,316) else (0x1d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c601010288010102840101028002910200,278)))) else (if page<100 then (if page<98 then (0x1bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d602b70200,278) else (if page<99 then (0x1930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf02d90200,280) else (0x189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b0101019702fd0200,278))) else (if page<102 then (if page<101 then (0x6501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e039f0200,229) else (0x2e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd0200,216)) else (if page<103 then (0x2b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013103f70200,259) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f70200,61)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6605 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6605, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1156,0x100078838418206b02e00a4038011,25,0x1802051261b427080af022e3438242031509400de8cd98f6400443d4ccda8e3b1d6638e86130b7c136666f4ce288b0⟩,
⟨3924,0x1b7c08003f41e20e1064830417809d04c824410e06b,6,0x7aa139227fc51b4a419355⟩,
⟨90,0x10681c00d606101800a4032005,5,0x9900b460cc18b837a⟩,
⟨1156,0x8003c41c20c1035817005201c,47,0x65ecc7195bb21d0355468981f630d401682de0f542f563438ada90d426aa11b824216e1190a19fca41946d0d2e00887a999a4334c3d88cda8e3b1d6638e86130b7c13663e2c71c0e39115e66eccdb99b31ec866f4ce288b0⟩,
⟨1663,0x8e04001e20e106081ac0b8029,36,0x32f6638cae390a626aa5c84b8a03e508dc11c86870393018005b0cd98f64334866987b10e39115e66f4ce288b00d5a04900110f53336a38ec35304841d6638e86130b7c⟩,
⟨2223,0x8003c41c20c104881ac0b8029,43,0x482c8cf8c852f5607b0bdb134f2b8e65f0c9d10c921104da89aa99b733663d9071c88af337a6714c35981a27e021cc2de005a1f163acc71d0c2616f800887a999a61ec466d4c1998190cfe22c04d98e3b⟩,
⟨1156,0x4001e20e106081ac0b8029,40,0xd34362c1170211051212a4056831508dc22bcc27180030665fdcc15981b30346064c0b867f0d4c12100c0089012560de878599a4334c3d8801300221ea666d471d8eb31c7430985be09b3⟩,
⟨1164,0x10007e83c41c20bc05c02c015206b030817003a011,20,0x2ad845f0cdd97212e285c74ce6048c303a0360cdd19b733663d900110f53336a38ec2500b7c⟩,
⟨722,0x11808003c41d20e106081ac0b8011,39,0xb482de1803062c0278ce60c8533765548ab6037a337466dccd98f6400443d4c27704a028da1a5c2461547102824ac48299b2107a121071c8e381d6638e86130b7c334c3d88cda8e3b⟩,
⟨1663,0x1ac9d4e04602000fd07883a01c20d006082f01600a904e81ac0c2011,33,0xe2c23103e38642860f1c2a016404f031417da16f0763116f2f526710cde8f4906f43d907b00b7c1eac66987b1002209dc45f4b90917c2a8e520c7a999b5⟩,
⟨1663,0x11808003c41c20d006081ac0b8011,49,0x5bc1d740c50ce2828d3004673027080af30da61b868701170cfe5c848be037a33663d900110f53334826cc27704a0290652b475d946d0d2e1230aa3883d1c723acc71d0c2616f866987b10e38102812104958905336466d471d82d2⟩,
⟨722,0x8c04001e20e106081ac0b8011,41,0x116f1d8c5ea42de19bd013c1c9c64296e12e2819fc8be82d206f43d907b000221ea626cc27704a029061a5c2461547102824ac48299b2107a121071c0eb31c7430985be19a61ec466d471d8e39⟩,
⟨722,0x4001e20e106081ac0b8011,39,0x45f0b909714022e55b0cde99bb338a61a4ce6180b30200b48a418697091866e8cdb99b31ec866987b100221ea63acc71d0c2616f838e071c881412562414cd91547107a1210cda8e3b⟩,
⟨1127,0x1a9c08c83c41d00e407083301600a903581840b8010,29,0x467327264b06429912321e64380f610f2337a5eacce298693398602cc080f60336e66cc7b20f5600443d4c239046e334866987b119b5⟩,
⟨1164,0x353811807883841820bf05802b01520a004c02440d6061,25,0x15fc13ee3d680de90ae1c2a436884b10e12140321404f05bc06f43d907b00b7c1eac66987b100221ea666d4aa3936a⟩,
⟨1127,0x8003c41d00e106082740d605c,43,0x29c8ae489f71f8a6714cbc90c127d23ae8898048c295a3aec233959a22f845f486a14831ec03d4c7598e3a184c2df071c0e39102824ac48299b22a8e20f4242047226d411b816919a4334c3d88cda8e3b⟩,
⟨1164,0x2380e806803301820b0054828012208703581840b801d,15,0x638cc8910a621ea0f94687039302d866cc7b206ad024800883530b7c⟩,
⟨1164,0x1a9c07403401980c105802a414009103581840b801d,19,0x42c06aa8d191a2607d868719bd338a61acce6181a303a1230cd98f641eac00887a999b5⟩,
⟨1127,0x4001e20e807083040d605c,29,0x117c2e425c74246069708ce3d4c7598e3a184c2df071c0e39102824ac48299b22a8e20f4242047226d411b816919a4334c3d88cda8e3b⟩,
⟨722,0x2000f107083040d605c,37,0x1630b783e388638c852ad655a0aa9156c08ce4da8237047205a4205041e84841e9224144958f60337466dccd98f64336400887a999a4334c3d88cda8e3b1d6638e86130b7c⟩,
⟨1127,0x3c01d20c905481ac0c2030,12,0x315067304ba97ab1eee5540aa88f49336e66cc7b20f2b⟩,
⟨1156,0x69b81d20a90358184092019,15,0x3ed4ce61810013c058c1bd0f60337466dccd98f6416f83d880110f53⟩,
⟨1164,0x4001c20c806082c015209904882000d605c01e00e003a014,30,0x4fb91260d562dc81f2870f07261a987a999b51c7626ccc0e9850339859b07198f781d8066e8cdb99b31ec83d241690eb31c7430985be133d⟩,
⟨1164,0x2000e106403041600a904c824410006b02e00f0070014,32,0xd2e3ae09b2048c267a66987b118102e3a07b0c3719cc337a3df464280221ea666d471d8e331ef03b00cdd19b733663d907a482d21d6638e86130b7c⟩,
⟨1164,0x8003a41c20c105802a40d605c,47,0x2e414484db062c1280237048c169814bc5740cad1f962bdcc5a986130063e38ce60f761ef83de076005bc090832142338f4906f43d80cdd19b733663d900110f53334866987b119b51c763acc71d0c2616f826cc1690f2b⟩,
⟨1663,0xd4e03c019006b0340184060029,11,0x629cc1b09750324064c6428f6416f800887a999b5⟩,
⟨1707,0x69b80e206b0340184060029,11,0x264c1985bc31483b004ba837a334c3d880110f53⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1164,0x4001d20e106082c00d605c,58,0x1c986ad0db41a5c36b12bb215846cc8e103c208c84d780488086011416f0235846e05c20264078966c041e61b8c1b981d337a38ccce60f7d1ef01aac33f8180112020f42460f2b1e920de8cdd19b733663d907ab00221ea66690cd30f62336a38ec7598e3a184c2df04d982d2⟩,
⟨2223,0x100070830416007003581a00b8029,46,0xc9d10e521920f08232140f26bc024404305bc08dc0b8404c80f10cfe0de8cd219a6136612304480180337a3df4c1b986e041e67307b100221ea666d471d966c1c663de0cdd19b733663d907a482d21d6638e86130b7c⟩,
⟨1124,0x3757a6e08003f41d00e106483041600a004c82440d6061,12,0x241642dcc9d11c2219211909af04ee2cd8503c8478f53⟩,
⟨1124,0x10007083241820b004c81c00d605c,40,0x31d83ae42d713920d2e036008b84a008dc1190a0799a4334c1230cde8f7d303a61b810799cc1ec400887a999b51c7659b07198f78337466dccd98f641e920b487598e3a184c2df031193fe⟩,
⟨2224,0x100070830416009903801ac0b8029,46,0x91a9364036c4910cc4168f28403e380f602e20632321423213fe06f43d807ab19a6136612300c00f7c1c663acccde8f7d300660dcc37020f33983de0cdd19b733663d907a482d21ec400887a999b51c7630985be0e3a⟩,
⟨2223,0x8003841820b003801ac0b8029,69,0x63a01ca0d0023702300cee48d8c1806302d1e6248c4b8d9f1f1c31b86428e061c2a604c169830200b2027809e809700b40c5c3d505bc116022bc1079837302038ccce60f7d1ef83de05928f491df00de87858f5119bc3d80cdd19b733663d907ab19a4334c3d880130eb31c7430984d982d2091822405be018000443d4ccda8e3b⟩,
⟨2224,0xce809281c208a03881ac0c205c01800a4022005,36,0xc7419dc31800e51c0c36741180302027a025c16980d8301860ccc0c181130566298c5218a3314413605928f491ea23378013089016f806003d503170b783b00cd3037a⟩,
⟨3353,0x69b846020d074034019209804401ac0c2029,21,0xe2c20fa366c70a8302027a025cc060f491ec03d580110f5311202df03d503170b7866987b1037a⟩,
⟨3353,0xd3706441d00e106483040e206b0308170060029,40,0x2d1e5bc07c819cc1c6001b00b90d7f12e0629068c998531c863847a48f461e8e671c7b2889017f41ea846486ab062e16f0760037a08d64d7823708b0184c2df00110f531eac6690cd30f62⟩,
⟨3640,0x35360ce06601c40c2051,3,0x338868d0d5c⟩,
⟨3641,0x33a00ce06601c40d606102e01200700300120030010005,22,0x1810c2f07886030015985230d26290c51896f1c703be07a30cde33663d905fd0b7c024616f076019a6⟩,
⟨2223,0x4001c20c105801ac0b8029,52,0x5a608c001c182d30320e4c16386ad0d2e4aec71c86d607ca42b08d991c221d034649af046b08dc11c84580c85062e048c45087aa0b781aac7600bfa115e0600448037a1ec83d58cd219a61ec400980110f53336a38ec7598e3a184c2df04d9848c⟩,
⟨2224,0x3f8100070836c19a0c5057024411a07c03581700b0019,19,0x3fb8b2a83481eb41a5c96912bd25760de8ce30eec1e163be0cd30f62336a38ec2fa0b7c⟩,
⟨1815,0x10007083241820b004881c40d605c,65,0x16920e2c5af8b5e896f20ec38e0458071716e452b487198d4240c643cc871747332864e8c9811f624a242b885b90b41d9e5b9cb728e1523664708874135e212e428092b0f6033663d90ce30eec1e163be07ab09b30918551c5fd07aa0be816f07600eb31c743098cd30f6216f84cf48448f53107a22bccda8e3b⟩,
⟨2224,0x1c40d606102480c0032005,6,0xc52980d129202781bd0b7c⟩,
⟨64,0x4001c20c105801c40d605c,51,0x461c71601171f883674cde809306040ab002019c5301861a4ce618a63148628cc54031409ca13602370717190a22c009185f40f5416f07600f4906f466e8cdb99b31ec800887a999a4334c3d887598e3a184c2df04d9848c107a22bccda8e3b⟩,
⟨1815,0xd3704001e00e106482c015209804801c00d6061,28,0x180449707ba0e0c1c2a024c5f6846e06f43d807ab00221ea66690c0819cc1ef066e8cdb99b31ec83d243d505f40b7866987b10b7c⟩,
⟨1124,0x4001c20c906082c00d605c,51,0x372028e80911b4c3dd009c00660dac5b9cb7296f01c2a436884b935e0e2e048c2fa07aa0b7811908500f601eac6698759848c2a8e20f445799c01efa604010799cc1ef00100cdd19b733663d907a482d21ec400887a999b51c7630985be0e3a⟩,
⟨1815,0x35edac80cc064029c0e106682e01600a004c824411008703581840a8049,15,0x3698a0a8c8b2744476864810b11aaa47008660f4719bc66dccd98f64⟩,
⟨64,0x2000e106082c00d605c,57,0xeb9272406d838b81e7195a3dd08a118ee31c66440c891063331044c484705bc03d8027864284642cd8083cc3a986e3020600ccde99c01c6667307be8f780080551c41e88af09183d241bd0f60337466dccd98f64334c3d880110f53336a38ec7598e3a184c2df04d982d2⟩,
⟨1124,0x69b84cc0f007083041620990358170092030,51,0x316c6d3074a03ce3f2c7ba030528245054a100e15247c02c89c900b82e3a06d8146872731226184c0184db062c1280cde99c01c6667302370f7d1ef04cb87600f4906f466e8cdb99b31ec83d580110f53334866987b10eb3184c306060e8b7c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1124,0x34dc26607803841820b10358170092030,20,0x339860407bc009e116016f02320f4906f466e8cdb99b31ec866987b100221ea63acc6130b7c⟩,
⟨1164,0x6eab48597608c83c01c20c906082c411408703581840b8030,31,0x661cc9c968f239a5bc08ce88d11aaa11ac222046e1ab83cac26c097012ea6294718180d120a24ac7a30f47337a67145fd0f7b336e66cc7b20b7c⟩,
⟨2223,0x1b22cd109282300e103881ac0c205c01800a4032005,41,0x63a0d4e0acc14f022e05a619dcc2798330c606044c1598a7314862884b78d9f00a438186bf8609062e025c0b90180164a24ac1bd0f0b1ea23378cdb99b31ec8009831185f40bb6048c5fd0b7c⟩,
⟨1164,0x6eab4859d007803841920c1058822810e06b0308170060019,46,0x31d040e0cee03601f306323002366cc0c18111c0c014818118a63148628cc51009201900c5027284d8088822bc2460f7b338a2c947a4890512560de87a88cde336e66cc7b2002233466690cd30c260c4617d02ed8b7c⟩,
⟨2223,0x69b82e011807083041620710358184060019,16,0x27a11106bf84d812e02fe8482892b1e8c3d1ccd90f5600443d4c2ed8b7c⟩,
⟨3353,0xd3704601820b10358160040019,13,0x812027a0738482892b16f866c87ab19a61ec400887a98623⟩,
⟨3641,0xd64690b34419c0a604702200fd070830416209a03581840b805001800a0032005,18,0x95103e52e3a1a5c146811701b00c504090444120a24ac1bd19a4183030782ed8b7c⟩,
⟨1164,0x2000e106081ac0b8019,80,0x56618e811706ad30601c3cc4b829e3026014863702d300b40c5c1a581801c7263ec33b96220c6830086cf8f741c0c38306bf86090c18185870a8d19337a3df445798a830dc6140c1b981d3020600c71999cc0918048c2ed85f40c462c947a4892b1df00de87858f5119bc3d80cdb99b333643d58cd30f62004c00887a98eb3184c30745be0c8508c8010016909b31c7466d47b20e3b⟩,
⟨64,0x10007083040d605c,60,0x270a5d68ba3945926e43d407ba18eb247c52eca0599650b5c4e48b8e96db0d281a5c08b80d830dc607425019bd1c6667302370f7d1ef04cb8a078ec00b7812306428464183a307860c004005a426cc7598e3a184c3d247b019ba336e66cc7b20b7c1eac00887a999a4334c3d88cda8e3b⟩,
⟨722,0xd646a6f2ec1e008804001c20dc06c02c414008d030008003e005,10,0x20480bc1aaa11b8b9292be1b2a3a8c75009cc⟩,
⟨722,0xd9104402000e106e02c413208d035817004001c,39,0x13742370c85051a57d8844108f067c4fe882a869431de659416903e51ea200887a999a4334c3b544e613f3337a50646e90e1d1c5c5e14cdb99b31ec837bc33e8f62336a38ecb438040⟩,
⟨722,0x6c8822010007e8384162099035817004001c,38,0x7e917642cca3a8cb2399613326662491f18f731f463d894f82d229064e48a3986971ea23d58cd30ed52cb24fcca0c8dd21c3a38b8bc28f62336a38eccdb99b31ec837bcb438040⟩,
⟨1124,0x37afbabd9104001c20b104c81ac0b8020,41,0x171d1cea343884414a1016a11b836b039301b01a9035682d2222e04986e10dd22832367c70e99bd336e66cc7b20b7c00443d4ccd219a61daa5e147170def2d0e01009f98f62336a38ecc01981d⟩,
⟨1164,0x37afbab0800384162099035817004001d,42,0x642940b034038d085e94201efa0b9441d08df016c0218237039301b00490356890512563d907b00f6616f800887a999a4334c50ccbc28b102cb25a1c0200b2513984fcc7b119b51c766074c1b8464⟩,
⟨2223,0x1b2309404001fa0e106e03601780b104c82440d605c,33,0x10552e8463bccb019651d404d787360c8503403df441d108811be24144958f641ec02df00110f5328663b54bc28b102cb25a1c0200b2527e63d88cda8e3b⟩,
⟨2483,0x11884a02000fd070836016209904801ac0b801c,39,0x5694b9892481e563d70b90971401e04b3098c083d16064adc94f93e10d286464c6c18fb1eac00887a994332cb25e14b43804013984fcc9c9147329061a5c23719a4334c3d88cda8e3b⟩,
⟨2223,0x6f5f75610007e83841b00b104c81ac0b8020,44,0x2fd2508c7e297651ea0374c6aa840901785c946ca8ea31d406620cb289b308dc22bccd98f6400443d4ccd20ed51c3c5e1471709cc1bde4fccc01983708c819f4b43804028e6520c34b848c334c3d88cda8e3b⟩,
⟨2483,0x6f5f647af6d4e69b41c20d904c81700ac005,11,0x79c6d30fc5190a5048a0a9420281e3854cdb99b3⟩,
⟨1124,0x1bd7dd584001c20b10358170040018,32,0x2c5e16b8be493ff1efa3f1471a0725115e26cc34b848c08c83d907b00f6616f800887a98e1e2f0a38b84e60def2d0e01009f985bc334c3d88cda8e3b⟩,
⟨1164,0x6eab53823009404001f20e106c035c17006b,16,0x34020f46428f7a2adc5884b1619881ec066dccd98f6416f800887a999b5⟩,
⟨2223,0x6ea825011c08003e41c20d704c81ac0b8020,25,0x46e01b042f434a048c27fe2df00110f5333486698a19965927e65064ce299b733663d90bc2968700803d88cda8e3b⟩,
⟨3641,0xdd569bb48017007c02c412206b,15,0x25dc60a08d11ef620e846f890512563d187a399b733663d905be09cc⟩,
⟨1124,0xdeb84001c20b10358170040018,53,0x18ef20aa41f484796e1190a0bbc18a8198030020fc24c846e1c723e404578dd228323874cdd99c508c862a0c281837303a3d241bd0f60338e3d94cdb99b31ec82df00110f5333485e147170b102cb22c944e60def2d0e01009f985bc334c3d88cda8e3b⟩,
⟨2223,0x36f9a9c12584a01e20e106c035c13207903580c0052008,17,0x18ef20aa41f484796e1190a0bbc0cc0f641ec05e149f98f62030000887a999b5⟩,
⟨3642,0x6f5825210007082c4132079035817004001c,19,0x3fb81690c03300262f4c1a98321e8c3d447b019c71eca67187760f0b1df02df0ce299cc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨2223,0x6eab53824b09403c41c20b104c81e40d6011,18,0x4578315107e0de84e619bb2832374870e99c51c5c5e147b119b5336e66cc7b20def⟩,
⟨3692,0x1baa09403e01e006b01800a4022005,6,0x46880f1336e66cc7b20b7c⟩,
⟨3769,0x6eab53824b07c03841ae0a904c81c40d6069,33,0x15f61fa85c9083696db22a8421083e8f1f1e563d447c819c71eca3d248471136226a3d4c7b0193a27c25064ce299b733663d90bc294332cb24fcc7b119b5⟩,
⟨722,0x6f582000f807082c413206b02e0080038011,46,0x7f702d218066004c5e98a6314625dc75c883d1cd830507bd88af1c743d187a38f511ec067187760f0b1df02df00110f531398374870e99c51c5c5e147b119b51c7666dccd98f641bde5a1c0200f90338e3d947a499cc⟩,
⟨722,0x37ac10007c03841620990358170040011,27,0x1264457984e314a60ccc0d981a303203601690b7c1ec400887a999b51c765a1c02019bb336e66cc7b20f90338e3d947a499cc⟩,
⟨393,0x1bd608003e01c20b104c81ac0b8020,43,0x8b83858189309e60ccc1598a7314862884688c141c7220e846f846e05a42bdc7c80f49120a24ac78599c71eca66dccd98f6416f86690cd3002600443d4c58816592d0e01007b10b25336a38ec4e619cc⟩,
⟨722,0x8c41f20f006d03601800ba0588280132087,6,0x98c10bd27c26464a199687⟩,
⟨722,0x1bd608003e41e00e105882640d605c,48,0x2ec83a847fa8d95181225a04ab18a4190a60cc7959621091858b0cc4196505a43dec7a30f471ec067187760f0b1df02df07a98ed52cb227309f994191ba43874ce299cc1c5c5e147b119b51c7666dccd98f641bde5a1c02013ff⟩,
⟨393,0x4001c20b10358170040018,46,0x2281db0d280224642962c08dc06009f617c711be20fc16913ff03123748a0c8d9f1c3a6714ce60464120a24ac7b019b733663d905be00221ea66690bc28e2e162059645928def2d0e01009f985bc334c3d88cda8e3b⟩,
⟨722,0xdd504001f20e105881ac0b8018,37,0x183709180b489ff88df125624145881659164a63bc82a8dd21c3a38b86f7908808dc128c0c48b7c33484fcca0c99c5336e66cc7b217852d0e01002de19a61ec43d4ccda8e3b⟩,
⟨722,0x6ea82000e105881ac0b8018,60,0x1d140f089af0091010c321417081a0306661a4c5218a311a238e416918f031de63a882a8dd228323874cde8f7b338a3d80cdb99b31ec850cc76a97851c5c27306f793f311be24ac48290880b7822400c0083a08dc128c0c48b7c3348669858816592d0e01007b10b2500443d4ccda8e3b⟩,
⟨1124,0x4601c80e206682000f207083681b00d706482e814009b048822010e060,8,0x2d785ac49028e8a20fa46789af1751⟩,
⟨1164,0x9403e01e006b02480c0052005,10,0x7ba01a006a63d241bd19b733663d905be0180⟩,
⟨2223,0x1bab08003e01e00e106c034013208803801ac0b8056,23,0x658875098ec1ea041546e90e1d1ee83df47a499b733663d907a98ed52f0a38b8b43804027e63d88cda8e3b⟩,
⟨3642,0x2e007903881ac060029,6,0x4bb88c9180e3d187a38b7c⟩,
⟨1124,0x4001f00e105881ac0b8018,55,0x1190c9c192c31e063bcc7698eb31d441546e90e1d1f8a38e8457935e281e32142460f60336e66cc7b2002228663b54bc28e2e139837bc9f988df125624148440f530b7820e823704a303122df0cd219a616205964b4380401ec42c94cda8e3b306e62a0ce602d2⟩,
⟨393,0x2000e105881ac0b8018,38,0x64281922df83cacb1791e5217a4ffca100464306e6730169083a211011b8251818927e616f07b20f6016f800887a999a4334c50ccbc28b102cb25a1c0200f62164a66d471d89cc⟩,
⟨722,0x1bab08003e41c20d805882440d605c,56,0x190a4d7802c0ea01b3458c8c1615f9046027dca4182b30d2e19f47f786ad168e1c4079582d304400d2cc281837302067307a48f64334c009876a97851c5c27306f786230be8048c2ef0b7c268206000110f53062e20e858816592d0e01007b10b25336a38ec0c4837a⟩,
⟨722,0x8003e41c20d805882440d605c,39,0x68027b8c8508c4374870e8f7b338a0b48cdb99b31ec83d58cd219a61daa5e147170def0be82df0091818900443d4c277134111be24ac482883a16205964b4380401ec42c94cda8e3b⟩,
⟨722,0x4001f20e105882440d605c,33,0x58339836986448fc22ea65d841690fcc336e66cc7b20e1e2f0a38b86f785f416f806000110f53062e20e858816592d0e01007b10b25336a38ec0c4837a⟩,
⟨1124,0x33a00f807803000d604901800a4032005,6,0x24604f72d0e17d05be0123⟩,
⟨1124,0x4001c20b104881ac0d205c,62,0x34b94830d5a3a80388196304406140c9c0dc2339847344688f2b004c17d009185de16f84d046cf846b334866987ab04ee26bc46786e90e1d1c5c37bc7530c8508c866dccd98f642f0a0b9416908df125624140c000221ea60c5c41d0b102cb23d8859299b51c7606241bd09cc1ecc3b54b438040⟩,
⟨722,0x2000e105882440d605c,24,0x1c726290ce618330696026423202d210740de80110f531620596459289cc0bbc0624b43804016f83d88cda8e3b⟩,
⟨1124,0x19a209483e012008a03581680ac019,14,0x3050bed1f2060386cc99cc306a60c4c1b8f49338e3d945be0623⟩,
⟨2223,0xdd5668849612807c02400d606002e01680ac0300148080032005,32,0x18c40a3414401dd017061e4c000518301a602c0e70dc8033023243050d9f1f2067147a499c71eca66dccd98f640c46048c18a037a01e22df023719a4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1124,0x69b81f00c004801ac0c005c02b00c0052019,52,0x18dc624826b982b19a60a3c1180fef1f8a10381598b471c2019f4388072301b001485f6822006986140c0e98103006673045784a901e2060046a0ef81e16009831b86230be8048c0110f530bbc2df018a046e33480de82320e2e2d0e66987b10f56⟩,
⟨2223,0x1bd7ce8092c1f00f004802280d605c02b00c0032005,33,0x60a1b3e3dd07be84ea051e28d020702b30cfa03600290bed303a6040c018f491ea266dccd98f640c6e38b831185f4024617785be031408dc6690cd3037a⟩,
⟨3770,0x1a6e07c030016209003581800b8019,35,0x1264c2718a5301c60340e7060a1b3e3e40cdd99c5339822bc41f84641e92671c7b299b733663d907ab00221ea638b84e60def0c461778b438b7c08dc6690cd30f62⟩,
⟨3771,0xd646a6c4961e008003841b00d704e81c40a2011,7,0x5ca46aa8e8809c83654a198ed5⟩,
⟨3924,0x1baa08c84001c20b103581700b0028,67,0x8d81828409017020cc147828d12d03aecb190fb52a903dec41e883f1df03c2c7a30f471ec066e80130fc21f983ae876a99bd1ba43874ce28e2e2f0a66dccd98f641bde6154c52985e312a19f434b805c2fee60280110f53309c60384e605de062811b816919a406f46000c0685f403122df0b438040334c3d88cda8e3b⟩,
⟨3924,0xdd504642000e105881ac0b8058,53,0xd9018dc0a340ed80b80a302d3059a80f1027623507aa0ef81e162730311812300443d4c2ef0b7c062811b8cd219a606f43f3075d02d203123b546cf99c5336e66cc7b20e2e1ec466d471d8def2d0e0100c05982b308a6028c1a1800312a6034c27180e⟩,
⟨3771,0x1baa08c84001c20b103881ac0b8051,49,0x15f92c6457d875d84ea1ea23f087e619bd1ba43874ce297851bde1a5c02e17f7301400887a9984e301c27302ef031408dc66901bd1800301a17d05be19a62dfc184c7aa0e2e1ec43ae816901891daa5a1c02019b51c7666dccd98f64⟩,
⟨3771,0xdd504642000e105881c40d605c,76,0xa9627948cd02301b981c406aa84a918121048204840e016c20cc4b8028f051a25a075d8ef81e163d187a380260c6e3f087e619bd1ba43874bc2982b307c62a4c1a18a5312a19f402e17f7301400887a9984e301c27302ef031408dc6690cd3037a300060342fa0b7c0c02367cce28def2dfc184c7aa0e2e1ec43ae816901891daa5a1c02019b51c7666dccd98f64⟩,
⟨3771,0x6ea823210007082c40d605c,35,0x26441f8c6e1ef03aec3008f54312a60d0c068f491df00de878599ba00443d4c4e60fcc1d740b480c48ed51b3e6714cdb99b31ec838b87b119b51c7637bcb438040⟩,
⟨3924,0x6ea82000e105881ac0b8024,56,0x2ffc0a0801580af19de5c908cd09f714681038159867d008a3d4431b89cc02463f087e60dd21c3a01482fa031408dc66901bd0c4017da3d583118d9f1bde5bf80a40ebb338a5e1471705de16f866987b100221ea63ae816901891daa5a1c02019b51c7666dccd98f64⟩,
⟨703,0x375410007082c40d605c,43,0x661cc9c962d057e552041e81801ea80188b7f01481d76374870e99bd1f846714cdb99b31ec800887a997851c5c27306f785de16f80c5023719a4334c3d881bd0fcc1d740b480c48ed52d0e0100cda8e3b⟩,
⟨3771,0x2000e105881ac0b8028,62,0x8cd17481eec3df441e883f336e66cc7b217851c2a27dc2750dca18d013741478fcc1d7437bc76a8e2e1e922fb47ab172419de02bc141040e00a417d031b89cc300628d0159867d01b060742ef168700806040ce602bf16f8048c0110f530c460c5023702d2334866987b119b51c7606241bd0f51⟩,
⟨393,0x10007082c40d605c,54,0xc181897046031b8254834b1d7613a83ec84dd051e173451a040e053e0acc33e80d800a46140c1b981d3020600cce602bf1f983ae818a046e05a4177809185f40c4606244e60ef806f43c2c7a88b7c334866987b1002600443d4ccda8e3b0c6e3b54b438040⟩,
⟨671,0xdebe74018007803801ac0600290100064010005,31,0x31b802c18921b3460acc160230056619f43568710012e088009186231e923be01bd0f0b334c009871716873020614016982e111202df0c1b8180⟩,
⟨703,0x6f5c2000f907081c00d605c01800a4040008,31,0x11b806c10880d2e47942d7162f27fe50809f985bc053e3cac1708f6033486698bc2968700803d884480b7c030000887a999b51c763f30c0e9837⟩,
⟨722,0x4001f20e10358170052009,30,0x736905227fe42f46448c850b7811b82390319062e022019f037a1ec83d800110f5333486698a198ed52cb25e14b4380401ec466d471d8189⟩,
⟨3770,0xd7a04001f20f107403841b006b02e0090030008,32,0x8a076c2370c852110423c34b91e50b5c36dcb1793e427fe4fcc2de0f60336e66cc7b20b7c00443d4ccd219a628665964bc2968700803d88cda8e3b⟩,
⟨3771,0x37ac10007c83c41d00e106402e012006b02e00c0040019,38,0x7f70dc91fa05c5028c180b03b61c9c3008148190a3d44ce30eec1e163be05be19a61f843f30cde812303fa188cbc28e2e1ec46714ce600221ea666d471d9687008066dccd98f64⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨3771,0x37ac10007c83c41d00e105c02400d605c0180080032008,41,0x126c2d625eacb5e95c72336018875d997a327064b0cc31984330658b47ab19a4334c59640c48fc21f9866f4ba40dca03fa188c71700221ea66714ce617852d0e01007b119b51c7666dccd98f64⟩,
⟨205,0x2000f907082400e006b02e00c0052020,54,0x70067d30003560022980d19de076c0a300ca18dc0b84c4b1835019a27dcafb15f91d7611b877c0f0b1ea26690cd3089016f807f43118eba1c3a3de0cdd0f491f843f300c017851c5c3d88ce280221ea666d471d8f7a33980afc1691687008066dccd98f64⟩,
⟨205,0x10007c83840e006b02e00c0052020,60,0x16ce3968388013b1b922d30c66184e308a60ac28c180e301660280ed860109ee05206428462268213b806697481b9407f409186231d7438747bd0f781f846714ce602bf1e923c2ccdd19b733663d907ab19a4334c3b54bc28e2e2d0e01007b1089016f806000110f53336a38ec7e602d2⟩,
⟨205,0x8003e41c20700358170060029,33,0x1932f8a3cacb178e6d23ca414885e908808dc4ffca1004a30f141edc0668f641ec02df00110f5333486698a198ed52cb25e14b4380401ec466d471d8189⟩,
⟨703,0x359014c08003e41c209904881ac0b8010,29,0xc8c03ec35546428d0e219839b42351052217a42209ff94201ec066cc7b200221ea650cc76a96592f0a5a1c020018908e43d88cda8e3b⟩,
⟨1122,0xce8092c1f20f207483841920b0048822810e010,7,0x40f8b7e135e08d66690cd30472⟩,
⟨3771,0x19d012588c42980e1058024411008703801ac0b8010,13,0x19bd1a1c3df40fb136a1b2a11a881f18e433663d900110472⟩,
⟨3924,0x6f5f64410007c83841500910358170092010,8,0x57e334ccde99b51c765a1c020186e⟩,
⟨4048,0x2000f9074838415009103801ac0b8010,20,0x2f923df47aa0c8508c467307bd0f601ecc66dccd98f641ec43d4c7ab19b51c765a1c0200189⟩,
⟨4487,0x1f607b83bc1be0b6,2,0xbb295f0⟩,
⟨4680,0xd9184001f20e8070836012208803801ac0b8010,27,0x461cbb695c81d425858cc4198232f840d875d8f5328663b54b2c97852d0e01000c484721ec466d471d936a1efa61b8ce619c5⟩,
⟨4666,0xdebeb202000f107403401740b0050024411408703581700920240100074028008,15,0x48e8c7218df214c0f94687039300ba1ab47b019b31ec82df0011181d⟩,
⟨88,0x3647ac808003e41c20700358170092029,68,0x1aaa0ff874a8c531c9a01a44f882300ac61038159867d247462a8c180d9a1b3c385402c0052024601940b9078a0b780afc7a48f0b1e8e3378cd98f641eac669801306371daa38b80c48890030000887a98fcc05a411c87e804d516202c94b2c8f6211a84da87be887d019a5a1c02019b51c762df0c08183730dc61d4ce619c5⟩,
⟨88,0x1b2308003e41c20700358170092029,25,0x124821105dbc0e5805800443d4cbc28fd010fa2df026a80cd16202c94b2c968700803d88cda8e3b11a86040ce619c5⟩,
⟨88,0xd9184001f20e103801ac0b8029,24,0x249011ac6448c8500b03d907ab19a4334c5e147e8087d16f813540668b10164a5964b4380401ec466d471d88d4⟩,
⟨3733,0xd916b1f3a024b07403841920b0048822810e010,9,0x103e1cd44d7823599a4334c3b54bc28472⟩,
⟨88,0x4001f20e103801ac0b8029,60,0x2eca3a84bb69963330a6388c7090a607ca00b4ba4180d03b637280a401fd0bbc048c3118eba26d43de07e119cc1ea8321474a8e1d00b03f40239087d09aa03347a499ba336e66cc7b20b7c1eac669876a97851c5c2c40b2c968700803d88592818911a806000110f53336a38ec7e602d2⟩,
⟨205,0x1b2208003e41d00e104881ac0b8029,26,0xd281fd057e61a4c1901a0190a3a54cdb99b31ec82df07ab00221ea65e14717168700803d88cda8e3b0312016027719bd⟩,
⟨205,0xd9104001f20e104881ac0b8029,34,0x2de02bf0bf461a4ce61832306e321417084621e560334cde8f6033663d907ab19a61ec45a1c020018911a822400c000221ea666d471d82d210f601605be04ee⟩,
⟨205,0x4001f20e104881ac0b8029,35,0x40f883e935e08d632246428f2b03400b84c1b99cc338a03349a084ee1ec83d807ab19a4334c5e14b4380401ec40624448018000443d4ccda8e3b05a421ec02c0b7c⟩,
⟨703,0xd37078423010007c83a01b40d805001ac03e011,10,0x4fb95f901ca58c89250f56334c3d880110f53⟩,
⟨1122,0xdd584001f20e105001ac0b8029,46,0x2048ce2017603a0b6e8d951d1e3a8015f99b31daa600cc08067d1e560b84169089010f606006428c89034060dc7b2178529061a5c06c181d3398128cb43804008dc0334cd200221ea62df0cd30f62336a38ec71a0058⟩,
⟨1122,0x6eac2000f907081ac0b8029,32,0x504103805580520b784fcc231067d01b06074c08180333983d440110f530c6e2240169087b00b0128c23700cd33486698b43804016f83d88cda8e3b⟩,
⟨1530,0x8c04001f20e105081ac0b8029,57,0x186f08045ff46aa80bb233413a84fb8a340ac61038072867d008a5bf8620014800a4073c7a38f5119bc18dc448018000443d4c1690058094611b806699a416f83f087e619bd0b786698ba40dca1b5a4fcc46a0e1d1c5c671423117852d0e01007b119b51c7666dccd98f64⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨315,0x4001f20e105081ac0b8029,74,0x88d93b60aa45d90bb5055b1b983fd41180c090cfa467859a82d3027601707940f2b309c6000c1a18a9308a5fdcc1f182b05d66038c06980a302017e8ba40dba1b9436b42de13f3338c3bb07858ef8004c2350448018000443d4c1690f8b10f60160251846e019a6690cd30b7c33763f087e619b733663d9070e99c508c438b8bc2968700803d88cda8e3b⟩,
⟨277,0x1baad4e092c2320f907082801200710358170052008,62,0x67795f61ab057e42048e9601d0045405d8ff51b20302438582300cfa0188169805c1e503cacc27180030685fdcc1582eb301c6034c05980a30203d447b019c61dd83c2c77c00261daa2350448018000443d4c7c5887b094611b8cd219a616f866ec7e10fcc2f0a3d88cda99b733663d90cde99c5⟩,
⟨1530,0x24b08801c409a0300148080022005,2,0x7404e2⟩,
⟨3770,0x1ac8d4e69b43c011008003841b00a004e8180098030010007c022005,8,0x19c803807500c851d1e51e468719b3⟩,
⟨3924,0xdd56a701f20e903881ac052011,19,0x25a0c5204dc3066321407816fe1e563d187a399b733663d900110f53336a224043d8b7c⟩,
⟨4048,0x6eab5380c803881ac052011,20,0x314825a0c1984dc03403ca06428f461e8e00887a999b511a83e2c43d8b7c337666dccd98f64⟩,
⟨276,0x4001f20e1035817005201f,40,0x22803a02710d0e1d403a3c15f86970d483b547e10fcc2f0a66dccd98f64022a04ec7aa00621fa021ec02c02d2337a671423104a308dc0334b43804016f86690cd30f6200443d4ccda8e3b⟩,
⟨88,0x2000f907081ac0b8029,27,0x170c2718002fee606cc0d181701b019f408a04a308dc033443d805805a400887a999a4334c3d88cda8e3b2d0e01004480b7c⟩,
⟨205,0x4741f007103580a4022005,8,0x1cd860ccce61819303a3e2c43d8b7c⟩,
⟨243,0xdd5092c1f007103580a4022005,9,0xf311a23050cdb99b31ec83e2c43d8b7c⟩,
⟨276,0x19d012585c028008003881ac060011,7,0x28d0275070b12de3d442518b7c⟩,
⟨171,0x1a9c12583e01c20710358170052011,53,0x15f6227633bc9f98d551ab016f020480ab01760a246c8011400c43a986428f2b034017e807a18a830a060dcc0199cc01e619f406c00cd337a0b9418a84a309dc0de87a88f66336e66cc7b219a4334c3b54bc28f62112006000110f53336a3e2c43d8b7c⟩,
⟨205,0x4001c208103881ac0b8029,46,0xbb217471d425d5881f10361cfa3a989af046b190a0680c1b8fc51fec67306038c09181830507b019ba336e66cc7b20b7c1eac00887a994331daa5964bc281891f1611c823700ab00b05a1c02019a4334c3d88cda8e3b⟩,
⟨244,0x6f5f53824b07c038416008003881ac052010,24,0x1d2a3cac7e28c8512ee38e80d018a8306e3d187a399b733663d907ab00221ea621ec5be046e334866987b119b5⟩,
⟨171,0x2000e103881ac0b8029,60,0x2e3a0f0873e8ea6012202186428fee05c20680601983330d262f4c5218a31c7466f44688f90338a673007a00cd08dc11c8055887b1f163d247a30f511ec0671c7b299c61dd83c2c77c19b733663d90cd219a628663b54b2c97852d0e01007b1018911202df00c000221ea666d471d8058⟩,
⟨205,0xdbe6c8b58f9d012583c41c20c9058022810e010,6,0x74a96fb337411b8cd219a6⟩,
⟨244,0x364420d04001e40d606802d016004e006,7,0x2a1811818b1305a66dccd98f64⟩,
⟨277,0xd9105e42000fd07083400d605c02c0124020008,40,0x6802d409201da1b6e1a5c687175629065c74734941921100724c0718b3316066dccd98f6416f800887a994331daa59640c4847208dc6690cd319bd1c3a38b8bc2968700803d88cda8e3b⟩,
⟨244,0x1bd6080038410006b02e00a404e010,72,0x1cd03438844004f282436b46db982c1b9014bc1170ae8150c04547f70c03317c03d04958f461ea23d80ce30eec1e163be001314331daa596446a089016f806000110472337a3874bc2936a08dc6690cd308a21f20671c7b2831906f432ac64280cd1ef066e87a480ab337667140c48f561ea66730cdb99b31ec80160717168700803d88cda8e3b⟩,
⟨244,0xdeb04001c20800358170052010,57,0x17561b6e39a46e4141921102f9c57401c931646038c1a183500d003d0655831911443214066936a1c3a3de07c819bb338a67307a4837a338e3d94cdd19b733663d907ab00221ea650cc76a96592f0a38b8b438040031222405be0058015611c823719a4334c3d88cda8e3b⟩,
⟨79,0x1baad9104001c20800358170052010,64,0x9e3438c1617171cd214bc1170db7283242205740a8603ce01a06698cab0632228864280cd26d43de07c819bb1e9224ac1bd0f0b338e3d94cdd19b733663d907ab002628663b54b2c818911a822405be018000443d4c02c00ab08e411b8cd219a6306e62d407a19bd1c3a38b8bc2968700803d88cda8e3b⟩,
⟨277,0xd6405301c20d104881ac0b8005,6,0x68701f626c83654cd98f64⟩,
⟨315,0x1b22d63e74049610007e83841b00d0058022010e010,18,0x36b06a429421a5cba414832eac3a84734903628663b54b2c978508e411b8cd219a6⟩,
⟨703,0xdebec8b53824b054024411206b,7,0x334c642908821143d907a999b5⟩,
⟨79,0xd9104001c20800358170052010,29,0x1c51d0a04ec15f81151c6e013ccde99b733663d900110f531daa5e14b438040031223504480b7c08dc6690cd30f62336a38ecc3700f4⟩,
⟨722,0xd4e092c29811807083641a00b003801ac0b8010,21,0x17471d765048a0a9088039232142340e151ec83d805be00221ea65e14239046e334866987b119b5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨962,0x1bab0a604001fa0e106c034011007903801ac0b8010,23,0x5d1c7a817561d4239a481b0ebb1ec03d4ca198ed52cb25e14b438040031211c823719a4334c3d88cda8e3b⟩,
⟨79,0x4001c20800358170052010,32,0x39218142de0c85211042281e102d226d438dc7e28f7d338a013cc37181001e83d905be00221ea65a1c020018900b002ac23719a4334c3d88cda8e3b⟩,
⟨244,0xdebea704960f8054024411206b,16,0xc0a3f140e482bf30202df00110c8521143d902de10881ea666987b119b5⟩,
⟨244,0x6a704960f804882240d6029,25,0x1a41b7436b470e8cab1f206714ce600f4190a42208450f49338e3d94cdb99b31ec800887a997851c5c3d88cda88d4⟩,
⟨703,0x6f582000f807083601a008804081ac0b8010,16,0x276671460a99cc337466dccd98f6416f83d887a999b51c765a1c0200189⟩,
⟨1122,0xd916b1f3a024b07f83841be0dd,9,0x69728f61a90ba406d62ec85298cd31785⟩,
⟨1530,0x6c8b58f9d012583841ba0d806a83401600a80500244110087,15,0x6388c7691c2209642b036b06a40d2e36b4a3d8dca334c38747171785⟩,
⟨1122,0x1b2208003841b00d00358170052010,44,0x1fd0303c6070f901b8436dc2fd0462027638747a499c71eca67187760f0b1df066dccd98f6416f838b846a004f1cd23a8481b00f400b011b8cd219a62f0a3d4cb2c943303123b54b43804008e43d88cda8e3b⟩,
⟨79,0x8003841b00d00358170052010,20,0x78430047e299c508c461b815f8b7c0156013c07a046e334866987b119b500b05a1c0200e3b⟩,
⟨244,0x3841a209103801ac0b8005,10,0x8a986e337a67307be8f7b26d466dccd98f64⟩,
⟨703,0x36459d012583e01b206b0300124052005,20,0x3483e406dd19cc1b5a07147428e1d1e92671c7b299b733663d90bc28e2e11a822405be0e15⟩,
⟨79,0x2000e10358170052010,27,0xb48c3718103398671415f8c8508d0013c07a046e08e43d907b000221ea66690cd30f62336a38ec76a96870080062402c00ab⟩,
⟨703,0x19d012584601c20d906480e0022005,3,0x418a078e15⟩,
⟨722,0xd3704601f00c004c02400d606002e00c0052020,10,0x23200a00b780de8cd30f6200443d4c4480b7c⟩,
⟨962,0x364610007081ac0b8029,51,0x64dccb1120b1d40423c9f982d2057e467cbd495b5035851cca418c851e561a5c1a980f101b060dcc0e9810180267307e28f7d338a0de87b20f603348669876a8189112006000110f5300b002ac27704a32d0e01007b119b51c7612cc0278b7c⟩,
⟨1122,0x6f5c2000e106481ac0b8029,48,0x32c664e0750120b28f64470ba411da20aa63bc83e908f00c43d80cd2031506f466f49f9941905a4604027700581daa66dccd98f642f0a0f0834b80d8303a128cb438040334c3d8879580f1306e12cc0278b7c00443d4ccda8e3b⟩,
⟨722,0x37ae10007081ac0b8029,44,0x27f457d834a0cef32ca356075d00e00e4c321423106970cfa50649f980d805a46074c0818031ea266dccd98f641eac00887a999a4334c3b54bc2805809dc128cb4380401ec466d471d84b3009e2df0cde83c2⟩,
⟨1122,0x4001c20990358170092029,61,0x51c1b90076c0930db71d201a5c5f3805c31646130c0097f7306c60d0c19983530625c5065588a203301c9c0110f533348669876a889009dc128c2598b7c062a013c1bd19bd1c3a38b87c819c71eca01607bc19cc05a466e87a480ab27e65064cdb99b31ec85e14b4380401ec466d471d83c2⟩,
⟨171,0x2000e104c81ac0b8029,54,0xcb199381d40482ca3d911c2e9050d082591da20aa63d4c77907d211e0188b7d8c8508c450649f98f6000443d4ccd219a628663b54b2c978509dc128cb4380401ec466d471d84b316f80c54027837a337a0f08cdd8f7833980b48cdd19b733663d907a480ab⟩,
⟨79,0x10007081ac0b8029,25,0xdba08c836b42de00ab1c3a0f0825984ee009e016046a19b733663d905be19a61daa5e14717168700803d88cda8e3b⟩,
⟨88,0x10007c03a01c20d8068032414009d04c01ac0b8011,32,0x6860394a4189f71ce645e4592837a1ec067187760f0b1df000887a98ed52f0a062441e804f0f1417d02de19a616f819f435e0f62336a38ecb438040⟩,
⟨171,0x33a024b07c03a41920a904802280d605c02b00c0032005,9,0x19cc115e5eacaa915502aa266dccd98f64⟩,
⟨88,0x10007c03a01c20d806b83401920a004c01ac0b8011,20,0x29423a84a1a005828663b54b2c97852d0e01007b118f232c4462441e804f03123d4ccda8e3b⟩,
⟨171,0x1ac808003e01c20d806b832413009003581700aa030,55,0x6030c2601cf0e16182860a0f90339822bc02c15862f4455d4c9a89f722de45b4905907d22f249688fb00ab2402467884900621e923d80ce38f65336e66cc7b20f5600443d4cbc28189107a013c3c50b7c2d0e010018a046e334816f0cd30f62336a38ec1bd0dba⟩,
⟨722,0x6c8b5380f806d03200d605c02d0154040019,21,0xdc81f201460ce6180b302018040ed8148190a3d247b219c71eca2df0cd30f62024600887a999b5⟩,
⟨171,0x364410007c038413009003581700aa030,21,0xab1d4c0b48ba40dca336e66cc7b20ed52f0a38b82de19a60f142df07b119b51c765a1c02019bd⟩,
⟨962,0x1b22d7a6b1c49609803001680a8005,3,0x8046db8d9f⟩,
⟨98,0xd6465d81f20e106d03601920b0054824010e06b02e00c0040008,4,0x2310555c0310022⟩,
⟨98,0xd9104001c209804801ac0b8030,60,0x51e104826e05cd0cfa20dc5a600d8309c6254c00051830300854c07180d301618040ed8148190a0188bb08fcc2e9002ac6dd0dca07843874cde8ef81e1666dccd98f64004c18dc76a97851c5c062441e804f0f142df0b438040024600887a9831408dc66902de19a61ec466d471d837a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨98,0x4001c209804801ac0b8030,53,0x11672ad432147c084dd09d436548b7028f13ee28d020700e50cfa385406c005217da6074c08180333983bacce280621df03c2c7a88f641ec03d987ab00221ea618dcbc28189107a013c3c51687008017d05be031408dc66902de19a61ec466d471d837a⟩,
⟨171,0x6c8c2000e104c02400d605c,43,0x4980b0a0fc5029445e47ea89f71468039433e8e1501b02fb4c0e98102ad467307be99c51ea23d907b00f5600443d4cbc28e2e031220f402785bc0f145a1c02004cd00c42df023719a4334c3d88cda8e3b⟩,
⟨1122,0x1b22d4e036819007003581700b40550140080032008,21,0x837312a08547e6180d03b618041690148190a3be07858f6416f866987b1002600443d4ccda8dba⟩,
⟨88,0x8c84001c20d804c02400d605c,62,0xbd195b5287450e48b79936068601608b3920b23101a5cb70955201b03decc0c19cc301660405928f60338c3bb07858ef8286606242fa1092107a467823104cd00c40c5023719a406f41e285be05bc334c013cba40dca078438747170ed500443d4c05597852d0e01007b119b51c7666dccd98f64⟩,
⟨1124,0x69b84960f807083601920b005482600f0070035817002e011,26,0x2ad867d13ee03608bc981d2dc25548ce60f741f203d247b019c71eca66dccd98f6400443d4cbc285bc334c1e285be0f62⟩,
⟨88,0x4001c20d804c02400d605c,42,0xa7e125c18561190620060a00a42fb402c0f601eac062441e85f408c40f0870e8ed500443d4ccdb99b31ec802ac2668062062811b8cd2037a0f142df02de19a6009e38b8bc2968700803d88cda8e3b⟩,
⟨88,0x2000e104c02400d605c,30,0x753005808c40f0870e80ab099a018818a046e06f466dccd98f6400443d4ccd20ed52f0a38b802785bc334c1e285be0f62336a38ecb438040⟩,
⟨98,0x19d012583c81c20c905802a4122087,6,0x234103926bc13b89a09089⟩,
⟨171,0x353824b08c83841600a904c02440d605c,36,0x2a9043c0ab7191005a440f881883c2022a3874cde99c530d26730c059810336e66cc7b2002228663b54b2c97851c5c16f0cd3078a16f84d0484480621ea63d88cda8f60⟩,
⟨88,0x10007082600d605c,32,0x213058f4ab795481f8a05280a40bcd0156321403100580f1416f07b20f6016f83d58cd300221ea65964bc28e2e2d0e01007b10189107a013ccda8e3b⟩,
⟨171,0x6c8c2000f907903841b40a90500264114087,2,0xa10109b⟩,
⟨330,0x2980e106d03641740b00548280136099048821c0d605c,9,0x10312e880454a09141528343d80011108e⟩,
⟨171,0x364610007082440d605c,40,0x1b2a40cc5e418ea1efa414882793e002943f1405598a830dc6730ce28b7c1eac668ccd219a628665964bc293f3211c4fe402c0c8500c420f402781892d0e01007a98f62336a3d807b20e3b⟩,
⟨171,0x10007082440d605c,49,0xd7918286298ce6186c30dc045407a0d95206663a8ab70f2b20a4413c92293e027c25064cde80ab1e8c3d1c7b019b733663d905be0f560044668ccd219a628665964bc29687008006249f98f62211c3d4c9fc8058107a013ccda8e3b⟩,
⟨330,0x375410007083600d605c,59,0x5820bc917bd229a28284fb8a341d4612fc74584cd022266f47bc0cab338a3d24cdd19b733662df00110ed51c5c11b805593e032ca6608795956e190a555492299a3334866987ab13e1286659647b218f031d4413c9f9908e00b03d4c41e804f1ec05e14b4380401ec466d471d8189⟩,
⟨722,0x6b202000e106c01ac0b8050,54,0x2010e5408123a8c6aa8e8b1d12042c7a30f4719bc66cc76a9965190a555492299a31eac4f84a1996591ec863c0c75104f27e6423802c083d009e3d80bc2818930dc61d433e80d8303a67300a504a308dc02accd219a600443d4c5be0f62336a38ecb438040⟩,
⟨1122,0x6f5f5920f802e0168092005,5,0x1e71f8a32b06d719bd⟩,
⟨330,0x10007083600d605c,45,0xd951d140b48085846230dc67300a518f0190a63a8aaa956e209e49149f08f4619bc3d80cd98f641eac0088cd194331daa5964bc28e2e2d0e01000c493f3211c01607a9883d009e11b805599a4334c3d88cda8e3b⟩,
⟨79,0x8003840d605c,42,0x8b0f2b13666184afb1131339844acba399c5282e5048a0a8e85281e38540a5046e01564fcc02c083d009e062470f0e2e2f0a3b54b43804033480088cd30f531ec466d471d8f511ec066dccd98f64⟩,
⟨88,0x36479a207483841b20a90358124022005,6,0xfe04dc1efa55a87b004ee⟩,
⟨171,0xdebeeaf4dc23108003a41c20d9054821c0d606002d0124022005,40,0x1ee8255c40a04c1222c44b44db95f61d665a1cbc2810b1c3a66f402c174b28245054a1001ce09dc3d24482892b1e8c3378cdb99b31ec8392c02788d430dc66c8cd301cf1ec43854c080b7c⟩,
⟨330,0xce808c42300db05482801220870300160082005,10,0xde912d21b857d851a13471d665a1cbc29901⟩,
⟨393,0xce80700230100054826012206b0300160092005,17,0x14950f701e18afb1347056c3a9075996870630048c2fa01c90b780de85be19a6⟩,
⟨171,0x6f5f757a6e11884001d20e106c82a410e06b0300168092005,27,0x431c4e60d9512962f207be956a1f8a3a14a100189029411b80558f60336e66cc7b2192a3150073c70a981016f86690cd30f62⟩,
⟨722,0x690b2ec23106803041520a004c821c0d6010,6,0x863844408dc241449588d4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨171,0x37afbabd4e08c42000e907083641900a904381ac0b4005,43,0x55b07ba0f8e13620a2402c008909dc0b48a1005bc017235e0b43809e1d96360872207981daa02accd201cf334c3d88cd90c85336a3d241bd0f60337466dccd98f6416f8013c70a980330206184c540f2b⟩,
⟨171,0x1bd7dd588c42000e907083641900a904381ac0b4005,20,0x180e2ba057b8f7d1f1c3710ab5156f338836b8cde99b801563d247b00b7c009e3854c5a8f2b⟩,
⟨722,0x6f5f757ac90e003a41c20d905481ac0ba05b,29,0xa8e14683d3075989cc1b043d204bb8d78180e3df47e2956a2ede5068cde8f461e8e3d805be0e1530206140c540f2b1c585a1c31b866d⟩,
⟨88,0x6eaf647a42cd1092838017007483841b20a905001ac092005,17,0xeb31e9832d07a404441efa3e3802c156a2ade67107a4890512563d8046a1687⟩,
⟨88,0xdebeeac46210007483841b20c8054821c0d6005,28,0x13c06240e705bc283201600e799a61ec466c864299b533700b4831b866d1c5802ac1bd19b733663d905be004f1c2a64a8c0818a8⟩,
⟨88,0x6f5f75623108003a41c20d9054821c0d6005,36,0x2942b306cf81ce180e379c57b81cf334c38b07c70f622e905eb47bb97aa2aa45b94b7396f02aa05544aab140f00b03cac7a48f60337466dccd98f6416f83854c0818b5⟩,
⟨171,0x37afb2211883841ac0d406482a413008703581740b0005,29,0x428080435546c10e40215040f49a3814a2d0e0738bc281cf334c3d88cda99b82e9066f47a38cde336e66cc7b20b7c31c86040c3a9092⟩,
⟨722,0x2310a703a01c20c906082a414009104381ac0bc050,14,0x21404021aaa48e4854103d268e3d1c66f19b31ec863908511092⟩,
⟨1124,0xdeb88c41d00e106c832415208703581840ba005,30,0x7be896e2a6a273083219b8336a3d88cd301ce05a4551cb438ec81b04390076a8b7c32266040c3a98a821243f1405596e52dce503c70a96f0⟩,
⟨1128,0x3757b23d64892835010007403841b60d006482a410e07903581800b0055,13,0xc0712e63df44e6118d20c857d87520eb32d0e42486008b7c⟩,
⟨1128,0x6eaf6479a311884602000e807083641920a904381ac0c0005,39,0x4d0c934106421de54ec4fb01360cec11b836a00cf0f125e10bc194a50b4e50cc31b84681b4e5baccdc19b51ec466987b08e1532264288b6f90922dce5b9457b8b7c1bce3f14b78140f⟩,
⟨330,0x1ac9cd1092c46211808003f41c20d906482a414008703581800ac005,34,0x9a1925d24d05ea8aca17202f126640cb0996202da66d475106971ec45170a2c8676290205286d396eb1c96013c85116df2dce5b940e70e15281e2df031b9433⟩,
⟨330,0xcd1092c46211808003f41c20d906482a414008703581800ac005,13,0x46c00c43d88cda99b802943d8085104ee039c3854a078b7c⟩,
⟨330,0x6eaf34423108c04001c20d906482a414008703c81ac0c0005,13,0xf4c268e59b07599687029464a86008de7039c3854a078b7c⟩,
⟨1530,0xd2167444620e806803341920b0054824410e06b,9,0x12bd1eba46c48b690b424a263908511092⟩,
⟨330,0x6f5f75623108003841b20c9054821c0d6005,42,0x7be8721247827302fd016d0cec5e106d396eb337066d435694330c6e3d8834b968726824cd899e87b70294073823404641bce3f1405596e52dce5bc0a0796df1ec22df00278e1521446040c280058⟩,
⟨1124,0x92c46217006c83201620a904882280d6060,17,0xf7d129666f473119b80cec3218cda92681eb84d089a4934316f818dca1989cc⟩,
⟨1128,0x1ac912583841b20c805882a413206b,12,0x190c33487b117841f8a16a4a0d19bd1ec23b543119420⟩,
⟨2223,0x334424b11884601d00e106c83201620a9048021c0d6005,25,0x1fc1efa3a14bc284dd107e3d8864299b5337011a0afb113427e411b80e719a41ea266dccd98f6416f8385446a0ed5⟩,
⟨1124,0xdeb892c4620e807083641900b1054821c0d6005,22,0x6690e62162232880e68468337a66e064319b51ec466984578464164a3d845be0e1521446040c540ed5⟩,
⟨1128,0x5e00f20740388160092041,4,0x15d0301c6630af7⟩,
⟨2223,0x1ac908003f41e20e807083781b40d005e02e81600a9050021c0d6060,16,0x2cca3f48b2395ca33206624850996332c265807510f511ec0392c02790a2⟩,
⟨2481,0x1a9d12584601e20e106c834412008a0358124040005,12,0xb5005002370a3402243f54b8a0f511ec2385476a99b8⟩,
⟨2223,0x1bd7dd5ea744961a808003a01c20da06c83201600a9048021c0d6005,52,0x14e427d8a9d917c2a085c84089043700ae0cf88fb116f2f5422bcada89b11efa11a06430f6218022bdc58899a61f8a5b38bb0077c039a0738bb7974928342c947b08f6016f8392c70a90a2302062d476a9185337a37286e20dae337019b431b804f⟩,
⟨2481,0x11883a01c20d905802a4132087,2,0x89893f2⟩,
⟨2223,0xdebeeac4961a808003a01c20d906402c0152098048021c0d6005,10,0x65108af190c66d47b119a6039c2df070a9810⟩,
⟨3639,0x92c2300db06402600d6058,4,0x190c3d886511785⟩,
⟨3643,0x12588c42300e106402d8160098048822010e06b02e8160090005,20,0x7ba0f046ca8c41147a11a881f01cf1b5c27dc7b119b8190c32147b20b7c31c819b431b84ee⟩,
⟨1124,0x6f5f75624b11884001c20d9054821c0d6005,37,0x15b526d43df42340dc41b5c66f460099b81cc45ea8cda8f62179a38ec71b916e23ec43c884488af13624614232066d1daa18dc5be0e4b009e3854c8990a2302062d402c014a⟩,
⟨3639,0x37afa6f08003a01b80d006402f01700b005482601200870358184092005,18,0xb90811222f811b87be85ba040c02785ed037a334e3d845be1810337a37c4cdc19b5⟩,
⟨3643,0x1babcffe7444ce1b607383041700b2053025810e06b,13,0x161b1dcc4eb4539090d222657d851a0b2512563be07858b7c⟩,
⟨3639,0x1bd7dd5e9bc46210007083641600a904381ac092005,33,0xe371d963acc71d88f0334c42340e7106421e445bccdc17aa336a24145be0e4b009e3854c8f9810029446144d8918329e253a88b2991300b0551cb438464⟩,
⟨3639,0xdebeeac46210007083641600a904381ac092005,14,0x4f01890b780738cd30f621c6e0de85be0e15325460404d88058⟩,
⟨3639,0x6f5f75623108003841b20b0054821c0d6005,18,0xe719a624723d88cdc0c86190a38dc4d88f6416f83854851181000b00528b438464⟩,
⟨3643,0x37afa6e12508c41d00e106402c415208703581740b0005,34,0xcdc0c85337a0c587be828d1d8036083cc0eb32bec02c889a01ce334866982220f6233642414495837a1ec8392cc7d88d4300660404e60c1816f854d49a39687⟩,
⟨330,0x37afbab11884001c20d9054821c0d6005,26,0xafb0c0b2ec63acc7e28e62129225584a58f7d337a66e064319b51c7654d44e60e372d0e11900a5005816f8013c70a98a8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨1124,0x1bd7dd508c41c20c105882a410e06b02e8160092005,20,0x12963ed47bc0e3b2a6a30987a48f60337466dccd98f6416f862a0cda99b8337a67144e60cd4⟩,
⟨1124,0xdebeea84620e106c82c41520870358174092005,16,0x28325e140e4968708c866dccd98f6416f83854c080f62336a66e0cde99c5⟩,
⟨171,0x6f5f64423107083641920a904381ac0ba005,5,0xab2dca5b9ca078e15⟩,
⟨2377,0x33a01c008c04001520980358160092005,7,0x2780c485bc039c0de85be19a6⟩,
⟨171,0x1bd711884001c20d9054821c0d6005,35,0x2a187e597851c5827dcafb0f2b1f2050648969131284025242320c880156073c7b119b5337066f4ce2814a316a60407a499c71eca66dccd98f6416f8013c70a992a⟩,
⟨330,0x1baa12508c41600a9050026410e06b,13,0xec01d663de0afb156c225a44c47a499ba337666dccd98f64⟩,
⟨1124,0x1baa11883841b20c8054826410e06b,30,0x7598a341d8012fc7bc04442a6a27300a516872f0a38b0a0c942027e43d24482892b337466dccd98f641c2a2350cd90f62336a66e0cde99c5⟩,
⟨3639,0x6ea849411908003841620a904c01ac092005,42,0x34b849d015a3acc14484d8021613703d90f7808884d1ca9a8c182d0e3d24482892b1e8c3378cdd19b733663d905be08d433640c602de19a61ec466d4cdc19bd338a0de8c34980b314a6000c0689cc⟩,
⟨1177,0xdd508c42000e106c82c415209804501ac092005,29,0x17611ba4126470e846c107e37bc3c517851c5c38dc5be08d4337666dccd98f64314a6034c27180e12923d88cda99b8337a6714c950e15⟩,
⟨3643,0x4001fa0f107603a01b80d005e02c0152087,6,0xcc8166432f0591cae3917c⟩,
⟨3688,0x4001fa0f107403841b80cd05e02c0152087,3,0x38ecb8a1721⟩,
⟨3692,0x49623108003841b20a904381ac092005,65,0x136a207c4224239046e021639a07f70c03230a3ca87c80f2b2ec20854ba58c411b7437281e10e1d2f0a38b876a8f491e8c3d4466f0f60338e3d94ce30eec1e163be0cdb99b31ec82df0725804f004c644ccd203180b7866981bd18bd30d2602c4a48f62336a66e0cde99c53254385424c846419a8673005590a2⟩,
⟨3728,0xd7b04641ac0d403581a00ba05802b0124010006,7,0x310410a8da61e1666dccd98f64⟩,
⟨3733,0x6ea84ce2110a004382000f9078839c1820bc0580280130090035816007800c,13,0x9b02c360ed8afb19bb336e66cc7b20f62336a66e0cde99c5⟩,
⟨3733,0x1bd6125084438017e0a7050021c10007c83d01e20e8072038418c0bc05c02c014c0a004c02400d605802b812407800c,26,0xa830ff519162d786c10e441c823acc74a8b72295a3d1c7a88cde1ec067187760f0b1df0013cb4397ab336e66cc7b219cc⟩,
⟨3770,0x92836c0f907383641700b2053028412c041,6,0xb0d93ad2bec306ca661687⟩,
⟨3728,0x46210007883841b20a904381ac092005,89,0x697253a02b41f28e951d743a407e117532ec220dc7e20c03168e3fb8734010b2126423423711f621e445bc9cc94fc29e25eac8b29183230a55b07c58f461ea233787b019c71eca67187760f0b1df066e85be0e4b009e0098c8f98fb32262350cdd99b733663d90ce019a4063016f0cd3037a318661bcbfb980a317a61a4c059895301a6138c0709491ec466d4cdc19bd338a64a870a849908c83350ce600ab2144551cb438e6c⟩,
⟨1177,0x46210007c83841b20a904381ac092005,60,0xd2e12740568eb31d740a2c26c010b211a1ec823711f621e445bca7897ab22ca460c7da8fcc1e8c33787b00b7c323e644ccd203180b7866981bd186930166294c00180d12923d88cda99b8337a6714c950e150932119066a10a22a8e5a1c7360f781d2066e8cdb99b31ec83d24ce600ab⟩,
⟨1124,0x23108003841b20a904381ac092005,43,0x2654afb04721f5e59b075984cd1bec2f9c65a094b18283ca87c804991ef03a40b438e6c31666294c07180d1292119066a0f49338e3d94cdd19b733663d905be0e1532543d88cda99b8337a6714ce600ab⟩,
⟨1177,0xd2165d84620e806803241820a9050021c0d6010,10,0x85a1251212c1110237090512563d8085108d4⟩,
⟨1175,0x6ea849423108c84001c20d006482a414008704001e40e807103581680b0019,39,0x1ab4347049709c43acc4b704d808fa133424c8f2b15d0300cc59984e314a62f4c41180e301a602c7a30f511ec0671c7b28e4b009e66c8cd219a61ec466d4cdc19bd338a17d05be1687⟩,
⟨1175,0x6ea849423108003841a00c9054828013008704001e40e807103581680b0005,24,0x2f5655448bf0499268e13b80e70497336e66cc7b20b7c322666c8cd205bc334c3d88cda99b8337a6714aa39687⟩,
⟨1175,0x23108003c01c20d9054821c0d6005,41,0xa34299806f824b8c141ef066e85be0e1533486698b6f8e2c2d0e5e14ba40f62336a37106d30de71f205bc0ce38f651e92503cce019b733665b94b738c8508c83d90cdc19bd338a6730055804f⟩,
⟨171,0x11884001c20d9054821c0d6005,30,0xbd5916f22fc47dc40a04972a8e5a1cbc297482dca5b9c8490c8508c83d88cd919b5337066f4ce299cc01562350482892b336e66cc7b21913⟩,
⟨1124,0x33a019007883841a00c9058028013009104381600880410148050010005,9,0x180b034200ac85603e5238642988450180⟩,
⟨1175,0xcd108c41e20dc06d830416209804501600880410120050010005,17,0x143e25440f9434b802b008c602c934046e039c5624ad21355183c3060c7d99a4⟩,
⟨3692,0x6a744600f107403841a00c105801e40d6055,19,0x3acc68f0a341a1e29c8ada15c9332865f07b0004f2f3a3098b360c01338a66f4cdc0b7c⟩,
⟨3728,0xdd587001c20c105801e40d605d02a813401a005,12,0x1e9810f875980af0d5e3478cd38f61184c59b06008b7c⟩,
⟨3733,0x4960e106c83240f006b,9,0x17851dcc3f00b780ef81e1666dccd98f64⟩,
⟨3770,0x1b22ce8092c2300d906401ac0c0058,12,0x190a2f34cdc0e85337a66dccd98f6416f84a08a199785⟩,
⟨3771,0x19d012584601c20d903c01ac0b0005,10,0xe4942019123f1475d17851ec82df076a8e95⟩,
⟨3771,0x12584601c20d903c01ac0b0005,11,0x3288a100e62190c3b987b10ebb1d2a3be07858ed5⟩,
⟨4153,0x3757a9d12583e41e20e807083701b60d804c81ac092005,24,0x18043044b1c0ff61fde6614b1b145732c43aa4b8a011208dc39f0bce0f6016f83b54cdc17831ec25164a1993ff⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨4336,0x37579d112583e41c20dc06d836012006b02c0124088005,52,0x19da3aa4afb1636047e10a0cc30ff618c202f05ff8c091ff80a6826e008912ac1c983bf046e13363d447b00ed52504600cc3098a8004c5204a52978328b250cc9ff908e107606807be903903e666f4cdc19b51ec42df0c1b90221ec23288c0819cc⟩,
⟨3071,0x37579d112583e41c20dc06d83600e806b02c0124088005,34,0x5a38fef16845e7c5ff8e8d33106594813132b21e0423841d81a01efa40e49ff8ca220443d187a88f6116f83b549411433302060dcce601f3337a66e0cda8f62⟩,
⟨4153,0x375610107c83840e806b,8,0x168e3fbc5a1179f1ff83d187a88b7c⟩,
⟨4336,0x6601c20d806b8264122087,3,0x4154844132b⟩,
⟨3072,0x3757ac9cfe892c1f20e807083701b00d705d82640e806b,16,0x2ce25da8bb20ff6182230007f7891328005130a2515ab12562df0a199039⟩,
⟨3072,0x3757ac9cfe892c1f20e807083701b40d806b82640e806b,15,0x5284a1a0ea327244f8c9b78c0031ea58b0b1913ff1ec050cc76a9039⟩,
⟨4476,0x1bab07e01fc0e806b,7,0x2d086088b471fde3d187a88b7c⟩,
⟨4666,0x1fc0fd06682000fe07e83e41b80da05d027813607a,4,0x28e65998a1a0fd2⟩,
⟨4680,0x1babd3783e41d00e106f83701b40d806b826c0e806b,16,0x289648e8bf4917c331263d4cc199882ef45db47fb14a12eca5d907a89039⟩,
⟨5046,0x1babce887841f20e106e03681b00d703a01ac092005,26,0xb31117c1efa3fd80d017aa2ed420ecbb3176d2a905904cc819852c646584cb10b7c306e67300f999bd337066d47b11039⟩,
⟨1427,0x1bd7ce883841a20c005b028413007f0358160092005,26,0x60487230b263df452781401faa27d8afb0f51250450ccc2819bd337066d47b107b71622073499f8b7c30203d84b438b25⟩,
⟨5100,0x3f81fa0db06682000fe07e83e41ec0dc06d02e816e0a6050826c12c07a,7,0x57ac9d69666288448e8afc8fd2⟩,
⟨1427,0xdd5e7442000fe07e83e41c20de06e03681b00d706883001420980358160092005,32,0x2ef44fb08b993bb3312446ccc39983200e63d4c8f96122c3058502c98ff61ea23d80941143303e666f4cdc19b51ec4073499f8b7c302067307b09687⟩,
⟨5100,0x92c1c20a104c01ac092009,5,0x437062c0c601bd0f61⟩,
⟨1427,0x1babce884001fa0f907083781b80da06c035c1a20c6060028413006b02c0124028005,36,0x1a6e0448676943b086e57d8988029c22364f142be13bb200e641ccc399882ef45db4bb505932fd23d447b0928228666040ce601f3337a66e0cda8f620f6e4cfc9f61687⟩,
⟨1427,0x37579d1070832018007803581740aa005,47,0x3df4b8a0c081a1e2d0868f8b471fde164c630830527d836547518ea9276c492060010392e922ffc0f999bd33703218cda8ee61ec466b077c0f0b1e8c3d445be0e4b1b9414b86e20c4128663b54c308ebb30206730b438dbb⟩,
⟨3071,0xcbb092c29010007c83841bc0dc06c035c14009903d0160092044,20,0x9ba57d818516121e564edc237124a32c04220849833e1d4639d476a91172010668c9411433⟩,
⟨3071,0x37579d012583e41c20dc06c035c0e806b02c0124088005,16,0x22f83fd8bf4976428282ffc0e48f5130c2073cc0819cc16f86690cd31039⟩,
⟨5046,0x3757ac9d3767404960f9070837c1b00d703a01ac0b0005,41,0x106a0e7455ac41e883a0be83df40d081ce0b781e28604941416bc5fa4378117c0dac3fd8a5097641ca83d1c7a88f6016f86040c6499cc2f0a4020cd199a4334c4a08a19903916202c94b2c99bd⟩,
⟨5140,0xce8092c23009802c0104052005,4,0x2e41e28cd30890⟩,
⟨3071,0xdd5e7404960f907083601ae0c803581740aa005,39,0xc019f03d41cea1a5088b93ff2828060041e955c330a6588cb28ea3276c66e06430c8517fe3d90725852e188218dc76a81cf1b766040ce60b7c2010668ccd219a6250450cc81c8dc4⟩,
⟨3071,0x6eaf3a024b07c83841b00c803581740aa005,53,0x288067c21d423703d40c8c20f46aa91e5217a1a5084d93ff2e4a07247518ea0190a66d4c75196233705d1cba417422e885d245ff9039164a3d80cdb99b31ec8392c6e50dc40c6e3b54c0197852cb2073c6dd981033982df080419a3334866989411433⟩,
⟨4251,0xcd108c41b80d8050026411801c,6,0xb20929e0d2863ec9c90697⟩,
⟨5046,0x1babd3767403c00f107083701b00d706002e414009d04c82300d6029,29,0x71b10ea1e00bce8ffc21e03a80c760fd531f057d894f13fa2c822c947a88ed52010668ccd219a6250422405be13920ce218dca199687⟩,
⟨5046,0x3757b7cd3767401c20d806b83000d605d02a8124052005,46,0x75197641ff83fd85a1117c169c4a7c94f123e276c659484d93920d2e0f501f28f7c0060068018c818006f43d187a899ba336e66cc7b20e4b0a5c371062086371daa4a08a199837334c073c0e48dbb16f85a1cc0819cc⟩,
⟨5380,0x6eaf6f819905e82e815209d04502200e806b,18,0x7be11a81810494c7f78b4228e051cc5a70f461ea23d80cdd19b733663d905be18ea⟩,
⟨5382,0x6eac3c00fc07083701b00d705001d00d6060,13,0xea32ec83ff07fb0b41168e45f07f78f461ea22df0c6119cc⟩,
⟨5616,0x1ac812588a43c014e08003841b80d806b82a4140099046821c0d6006,19,0x10a0201023f1aaa57d8b678e542e4a36547e70ea31d403d1c7a88cde33663d9076a908e⟩,
⟨5380,0x1babdbe6b233a024b07083701b00d705482801320740358124038006,51,0x355481e86f508dc2d7826689cc0de025587fb0f7c2f425e747fe15f0253c54109c9067d0d2e3d1c7a899ba336e66cc7b20b7c30ea62a0c6499cc20a43d80c7698f731d64794847100833466690cd3128227f25418cb293e12cb25e14a198ed5⟩,
⟨1427,0x1bab070832018007803581740aa005,63,0x1334237096f1ef84d906ca979d1ff83a7875194a11a1c50d035786bc2a085418c7818ea32ca47949f093f9211c20f49db01c9190a66d4cdc1748337a3e387e28bff2010668ccd201cf2cb25e14cd305931e923d80cdd19b733663d905be0e4b1b94371076a9282286662a00130ebb30206730b438dbb⟩,
⟨3071,0x6c8b5379a212587803340e106d03601920ba05002700ba055,14,0xb6d8d0e1d3c1abca5086972868392ca198ed5337a5d206e519b7⟩,
⟨3071,0x6c8b3a024b0f005f81c20d8064828013208003f81ac0ba055,34,0x9d28faf1ca82d945af06f00cfa1af05ff98f031de63acc751055222e423c7a38f511ec02df0b2c919e2e903728bc299b733663d9080419a3334866989411433⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1119,0x1babce8092c3c0101070832410007803581740aa005,44,0x8be20e804905f4282807382de078a17fe3fd858817a1336a54188cf19b82e9066f47e29039164a0de8cdb99b31ec8392c6e50dc41daa632475d97852cb2073c6dd981033982df080419a3334866989411433⟩,
⟨1119,0x6eaf3a01e0070830010007803581740aa005,43,0x554c89418ea09aa273089f070b2bec28d02518b101fa811b80e719b52e705b6c9af01ff1d463a8022f8b251ea23d807258ed530a03aec2c99659039e36ecc0819cc16f84020cd199a4334c4a08a199687⟩,
⟨3071,0x6601b00d70648280132087,2,0x82a908f⟩,
⟨1119,0x37579d0070830010007803581740aa005,36,0x139840d82b3135e211413c02fa01ce0b781e285ff974231de6580cb2845f1ec0372829718501d76164cbc29659039e36ecc0819cc16f84020cd199a4334c4a08a199687⟩,
⟨5046,0x19d012584602000e106e035019209803c01ac0b0005,38,0x7e28f5e337a66e0cda91cd233c20f4c9b974208d86588cb019651d4039f49af108a012417d0a0a01ce0b781e281bd0f601daa3aecbc29659039e2df080419a3334866989411433⟩,
⟨5380,0x1bab12588741c20dc06d03601a80c905d028013208704081e00e806b,30,0x7ba0c0924745b847fb15061d405284ba71962332039d4c7618eb222e2ffcba1198931e03d247a88f60336e66cc7b20b7c28663b547fe108f⟩,
⟨1119,0x1babce8038418007803581740aa005,34,0x7ea17382db657d87518ea0227c6580c751504276c3ff022f9008334666900e796592f0a66987a88b7c1c9637286e20ed5250450cc75d981033985a1c6dd8593⟩,
⟨5046,0x3757ac9cfe892c1f20e807083701b00d405002640e806b,8,0x18005d24746924a1daa4a08a199039⟩,
⟨5380,0x1babd37892c1f20e807083701b40d806a02800e806b,24,0x1fa45daca25917c1fec5da8bb6964733206614cc4963232c26588cb00ea324905d247a894331daa40e4cdc19b5⟩,
⟨5046,0x37579d112583e41d00e106e03601a80a003a01ac0b0005,27,0x58e8aa40ff6330a20ec8be1962027a5dac746878928b816e4a8213b61ec22df076a928228666040ce619ac207266e0cda8f62⟩,
⟨5382,0xdd5ea744960f9070836c1b00c903581740aa005,29,0x16aa2f44343cbe08ff61a3e5db48cd917c1fde6614c9b945732c4658075481ff28b25e0c8110f611ec0392ca198ed5207237107af19b8⟩,
⟨5616,0x1babce8892c3c210007c83a01b80da06c035c1300740358160040005,21,0x176b1fa445f02db8ff6027a5da841d976d2a906614cc4963232c465807a88f61250450ccc0819cc⟩,
⟨1119,0xdd5838418007803581740aa005,42,0x4302ad0be80f042dd16db03fe365475495f018004920ba495060f6e4ed87af19b8207266d47730f623358117c2c98ebb1df03c2ccd38f6116f8392c6e50dbb0a5c371062094331daa5a1cc0819cc⟩,
⟨1427,0xdd5892c1f20e807083701b007403581600aa004,30,0x907b718005410c0819cc3358224041d955c207266e0cda8f532e8a40147b00dca20443d84cc3900600446698cd219a300464a08a198b7c⟩,
⟨1119,0x6eac1c20c003c01ac0ba055,53,0xd581b0628d0184030a06ba0c647be8c862f8a5bf079585931076557081c8ee6337a6698cdc19a42e8a661c73119b53346401c80290061ea64088011802208be6184c1b99cc1df00de87858f511ec23d805be0e4b1b9436ec6e20c411daa4a08a199687⟩,
⟨1427,0xdd503a40f006b02e815409201b,38,0x64703c901720f50c2f802b2fe660d4c1901a0063206007aa083d1ef43ed4795890506f43d80cdd19b733663d905be0dbb0a5c31047c819c71eca3d240110f53336a66e0cde99c5⟩,
⟨3072,0xd64092c1c20d806b81c40d605d02a8144092029,30,0x9db8aa52bec28d0c7511172e5246808580d83211043c00d28d551ab011b80d00c9109b83d44cd98f6416f800887a999a4334c3d88cda99b8⟩,
⟨5046,0x33a024b08003e41d00e106e03601a0099,6,0x750124a27e63b549411433⟩,
⟨3072,0x1baa12583e41d00e106c02a00d605d02a8144092008,49,0xb3509dc2d1c1e4868e07c00f50c27180000565fccc41180e301a602cc0501a5179a4ed8bce0f7b1800060041e890516f8392c6e08dbb0a5c310431b8ed5250450cc0110f532e905e147b119b5337066f46e519c5336e66cc7b20d95⟩,
⟨5380,0x4640f006b02c01580a204902200a0010006,7,0x20dc64b9895042a603477c0f0b⟩,
⟨3072,0x375424b07081e00d605d02a8144092008,45,0x4dc08dc3de0996979c248a4ed80e481cf2a0823506000f6033742df07258dba1b76310494114332cb23f08bc28f90338e3d947a499b733663d9001300221ea6668ccd219a61ec466d4cdc19bd338a164c31b8d95⟩,
⟨5380,0x34dc0e807083681b00ba04501ac092009,17,0x83a248a11c8237083d0b780c5818c831806f43d805880b2533466690cd30f62⟩,
⟨5382,0xdd5092c1f20e807083601ae09903a01ac092028,43,0x2d045a398bd1fdc628cc5409561ef05e7c7fe083f139858b092293e127e63d247a30f511ec067187760f0b1df066e8cdb99b31ec82df094114332f0a5964cd199a4334c3d88aa4083d336a66e0cde99c5⟩,
⟨4666,0xdd5092c1fa0f907403841b80d806a02e014006b,28,0x24745284ba7199033123a8ccc2198331ea58c8b16962c2f3e3d447b014331daa5964ba417851ec466d4cdc19bd338a66dccd98f64⟩,
⟨5616,0x17c03e81d00e206b,6,0x5a08c08168e3d187a88b7c⟩,
⟨5382,0x1baa12583840f006b02e8154092028,68,0xd1c017023f04cd08e44d0491d0fee2be020dcc271895300062f4c4117f70be80854c07180d30166028c0805bc179a1e28a831548107a67187760f0b1df02df07258dc11b7436ec6e20c411daa6690cd317481b9400980110f532a08164c31b8fc21f20671c7b28f49336e66cc7b216592f0a3d88cda99b8337a67149411433⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨5677,0x69b81800710358140092029,11,0x629cc1b0968034022844400f461e8e2df00110f53⟩,
⟨4666,0x1baa12584601fa0f907403841b80d806a01ac0b0049,12,0x27fe48e80e481cf16f83d880110f53336a66e0cde99c5⟩,
⟨4666,0x375424b07e83e41e20e807083600f806b02e8154092024,43,0x658cc710ea0214c237c9b5047208dc02bc34703d407ca00acc41180b24745e7c482892b1c9637286e08dbb0a5c310431b8ed500443d4ccd219a616202c94a8216592f0a3d88cda99b8337a67149411433⟩,
⟨3283,0x37afb2212584001f20e8070836015006b02e8154092024,33,0x109b2c580f501f293ff039e00c066998101ec02df07258dbb0a5c310431b99a600443d4cba40dca336e66cc7b215042cb25e147b119b5337066f49411433⟩,
⟨4666,0x37adbaa12583e41e20e807083600f806b02e8154092024,6,0x7f7123a338c3bb07858ef8⟩,
⟨1427,0x38418007803581740aa049,58,0x2770b3507926138c00002b2fe66038c06980b301406945e693b62e28343835a0d1f168e48e8669979c1ef658b40c008d42a0c3000a820593120a2df07258dbb0a5c310431b9282286659640110f531f845e147b119b5337066f4ce296871f20117cce38f651e9266dccd98f64⟩,
⟨2869,0x1a6e08003e41d00e106e03601ae0d006483000d605801e00a403e014,27,0x2cd4c27183405446038c06980a0b780220265810609dc4ed82318b251daa4a08a1999a62cb23d88b4380221ea623504480b7c⟩,
⟨3072,0x1bd6dd503e41c20dc06c035c1a00c906001f40e806b02c00a403e014,31,0x24f0c2786f0110063047fa8f7816825e80bce0ffc166a22407a48f461ea267187760f0b1df066e8cda99b8337a6714b7f19b733663d905a38b7c⟩,
⟨3283,0x375424b06c03400fa07803a01ac090028,35,0x25dc41998a5312862fcc5f0c082be03de041f89cc231020f477c0f0b1e8c3d1ccdd0b7c1ea65e147b119b52dfc3214cdc19bd338a3e40ce38f651e9266dccd98f64⟩,
⟨2869,0x38418007d03c01ac0ba055,40,0x168263087fe0c00166a334cb6d867d1a1c1ad068f8b471e8c3d445be0e4b1b7614b86e20fc22e905e147b119b52d0e3728b7f0c850b2666e0cde99c51f20117cce38f651e9266dccd98f64⟩,
⟨3072,0x19d012584601f20e807083601a00c904381ac0b0029,8,0x22824ffca0a01cf1ec02df0bc28022⟩,
⟨1123,0x67404960f907403841b00d7068032410e07c03581740aa029,26,0x57868e005a011804404632f3e62087f7180d3016604060019c61dd83c2c77c0dc11b7614b86208ed5250450cc0c00022⟩,
⟨235,0x1ac812583e41d00e106c035c19207c03581740aa029,27,0x5ffc01600eb015e02202518d0e130c11b8b6d935e08c6060046a0b2533663d905be052e188200887a999a4334c3d88cda99b8⟩,
⟨1123,0xdd5092c1c20d106481ac0ba055,37,0xbc30041024c36867d07741abc05784cd094635546870f7808dc5b74b6d96e126bc36547a48f4619bc66e8cdb99b31ec82df062080221ea66690cd30f62336a66e0cde99c5⟩,
⟨235,0x1c20c003c01ac0ba055,53,0x114315061407f7179f1ff85884cc38f78327211b041f89cc241641f48c404632a90424841e80eb166a4678b7f0c850b265d207e117851ea63d88cda99b8337a3e40ce2845f1e923d80ce38f65338c3bb07858ef8337466dccd98f641b944a08a199687⟩,
⟨1119,0xdd5674049617007c03c01c20d70358160060011,29,0x180c039c613075c811412ee3d187a384ee18282df041e80f31ef066e8cdb99b31ec83d2401199a3334866989411433336a66e0cde99c5⟩,
⟨1119,0xdd567404960f0070835c0f20740358160060011,30,0x75c8ae8039c62c4c0618a408be20f40798c141ef03d24cdd19b733663d907e60af716f8008ccd199a4334c4a08a1984ee336a66e0cde99c5⟩,
⟨1427,0x33a011807403841b40d806b834019209004381ac0b0005,9,0x18ef20fa2ffc84781ce039e3d805be19a6⟩,
⟨2869,0x67401e40e807083681b00d70680324132087,5,0x18ef20fa2ffc84793f3⟩,
⟨1119,0x6eab3a00e1068032418006b02e8154060011,63,0x173420907d9050400ac057868e0cfa017018a05bc166a3fd0c27180031045fdc1a1980e301a602cc0505932df6117c592837a1ec067187760f0b1df066e86e08dbb0a5c371062086371f982bdc07580232010668ccd219a6250450cc27704a316f866ecba40dca1d4c6714cdb99b31ec85e1476a9687⟩,
⟨1119,0x37559d007083401920c003581740aa011,56,0x2f5656d4bce916f068646148b385932df63dec9009092099a13544e6045f162066d48cf19b81d4c5d20cde99bb338a2c941bd0f60338c3bb07858ef8337466dccd98f641c9637286dd8ed51f982bdc07597852cb2008c80419a333486698941143309dc128cb438b7c⟩,
⟨1427,0x1e107903681b00d40648280132087,5,0xbff2e8463bccb01965⟩,
⟨703,0x19d007083401920c003581740aa011,43,0x412c36b18ea0de05d085af0ff61ea03950bd08ffc1d3c3a802c9908f057e07380e798c930203004ce6045f09dc3d1c7a88f601c9637286dd8ed515ee03ac5be178500464020cd199a4334c4a08a199687⟩,
⟨1119,0x33a024b06b03501a00a004401e40d6010,29,0xe3a107a3df4c54046c24762730ce619b5207c6714cdc17472e905d10ba48f60336e66cc7b217852cb24020cd19282286611b8cd219a6⟩,
⟨1427,0x1babce8092c1c20dc06a034019207903a01ac0b0010,35,0x66f4cdc0df8336a20f48e6941408d864dc2c9903632c4659474f18101ea067307b00b7c1daa5e14b2c802308dc5b9c8cf045f08d611c880419a3334866989411433⟩,
⟨2869,0xdd503c018007903a01ac0b0029,22,0xc5298b212ee2ba044008d118283de07a48f461e8e66e8cdb99b31ec83f3057b8b7c336a66e0cde99c5⟩,
⟨205,0x1b7cd9167404960f107083240d6010,20,0x19a237c482892b336e66cc7b2100833464a08a19846e3348669858819b5337066f45929659⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨205,0xce803841a00c906001ac0ba055,32,0xc420f441d0b35019a2c40cda99b8337a66ecce2859308dc0afc80419a333485964cd30b251ec066dccd98f641c9637286dd8dc4250450ccb4380eb⟩,
⟨703,0x3a01c20d706803241740b0054826c122087,7,0x63c89991189212e5b9cbb19282⟩,
⟨1427,0xce883f41d00e106803281920b005682a412208703581740aa01d,13,0xd01328a565095e85fa02da1abccda8f6200442c44ac70b25⟩,
⟨1530,0x1a6fcbb08c01fa0fa07403841b80d006683241600ad052022010e010,8,0x29965e2423490792b285644c9d1994⟩,
⟨3072,0x35921c80e203f41ea0f207403501a00cc06482c0152087,6,0xc87107620c85ee8b239092⟩,
⟨1530,0x34df97611803f41f40f207403841b80d406803241600ad054824410e010,16,0x321c43c883b17aa2b2e598c60005fa332864e8c9819b8336a4248ac894ea⟩,
⟨310,0xce8892c3500db06482c015a0a904381ac0b001f,20,0x26c27d83c485b920be453c7b08b7c30206730ce299bd337066d47b1002221242c44ac70b25⟩,
⟨310,0xce8892c1fa0e807083401920b005682a412208703581740aa010,21,0x5fa32265e0c09b063c0b265170a2a1749057e3d847b00e4b1b9436ec31b9433337066d47b1158e⟩,
⟨703,0x34df97712583d81d00e106a03401920b0054821c0f206b,18,0x9dd111a327046787a7916720fc5d24b75978333483d847b019c5337a66e0cda9092⟩,
⟨1427,0x34df9ff07b03a01c20da06a03401920b0054824410e08003c81ac0c0058,21,0x176414be4ee8485916d223464e08cf11791cdc41f8ba496eb12563c2c7b00b7c337a66e0cda9092⟩,
⟨310,0x7083401920c005802a410e08003581740aa010,65,0x119f2f5408e0b90057c28b613c0a6585b920f211c03db90252150638cc6a1912321e6438cca193a23ec4944857116d122819d8bc214810b2623c009b046e057e3ebc575890512563d846e50dbb0a5c371031b8ed5250450ccb438af71e9c30040758b7c302062d4ce619c5337a66e0cda8f62019a00980111092⟩,
⟨310,0x3841a00c906002c015208703581740aa010,25,0xab24b465f0ae48f7d1fec301c6078ffc026c3d8094114332d0e3d3860099c5337a66e0cda8f62019a03ac5be0022⟩,
⟨703,0x1a6f12583841b20c90358160052005,16,0x27a1e242d3940f2dd63d845be0ed5250450ccc0819cc338a66f4cdc19b5⟩,
⟨1427,0x12584601b60980358160052005,7,0x4f43c485b91ec22df09411433⟩,
⟨1427,0x12584601c20db06c03401600870358160052010,11,0x65948648e8c08e0164c23717831ec250cc76a8022⟩,
⟨1530,0x12583a01c20da06c035c1a00c904c821c0d6010,7,0x63bc83e8bff211e11c07b08f60⟩,
⟨3072,0x1b2308083f41c207903a0160070029,7,0x2334574179d1ff862d4ce619c5⟩,
⟨3283,0x49611806482601120870358160052010,11,0x4f42dd077c08d64228cd38f6116f84a08a198022⟩,
⟨310,0x1c20d0064830016008703581740aa010,36,0x2e43d3c3db8ea91d40658cc9c107e19a630002fd17490b260afc41d81361c9637286dd8dc41daa5a1c57b8f4e180203ac5be181033986714cde99b8336a3d880668022⟩,
⟨1427,0xd37892c1d00e106e03681a80d006482c410e0790358160052010,30,0x74f1963086e3d3cc9c013d02e441f83ba8cd30bf45d247b08ed5250450cc57b8b7c30200afc0110f7d1c742730c5419cc338a66f4cdc19b5⟩,
⟨1427,0x67444960e807083701a80d006482c410e0790358160052010,16,0x8dc3d60bc197840b263df471d0f6131506730ce299bd337066d47b109cc⟩,
⟨1909,0x67444960db05882a40d6010,7,0x3d749a1134308dc5e0cbc20f61⟩,
⟨3283,0x6c8c4620c005882a413009103c81ac0b0014,25,0x67c0ac4171427807230f0e16dc60392681efa4d089a193491ec218dc94114332d0e2bdc5be181030a06730ce289cc⟩,
⟨310,0xe1068032418008703581740aa010,51,0x3ebc9dd0aeb0af8301c2780f7d1e9e16e8a99877c039c11b80e68cd3327064d42fd119e20fa41f8ba496eb0eea424841d8593026c3d80cd38f611c9637286dd852e1b885a1c57b8b7c1e9c03acc0818b533986714cde99b8336a3d880668022⟩,
⟨1427,0x6a7449622807083601ae0c604381e40e80710358160060011,22,0x9dd172922363558afb0faf09c813a85758972180e3d1c7a88f6615ee2df0c5418b533986714cde99b8⟩,
⟨1427,0x6a7449622810e87f03300e106e03601ae0c905882a410e07903a01ac0b0011,20,0x22ae512c0e6979d2a663df42c989cc1ec250cc6008b7c30206730ce299bd33700088277119e⟩,
⟨1427,0xce8892c1d00e106e03681a80d006482a410e07903a01ac0b0011,38,0xbd08a721d5227d87a78b11039c07348a791790b26658ccc8191331de64e0c9b193520fa41f8ba496eb164a3d847b00ed518022df0c0819cc338a66f4cdc19b51ec400882771092⟩,
⟨1530,0xd3787201d00e106c034019208804381ac088011,9,0x3c109c002bc6ab0d0f20f641e8cda8022⟩,
⟨1427,0xce8892c1d00e106e03501a00c9054821c0f20740358160088011,29,0xa7213ec5e8482d8e71327417e82d385b509005170a2c9784294a52042c990921ec250cc76a8c0116f86040ce619c5337a66e0cda8f62⟩,
⟨1530,0x39210007f83c81c20dc06c03501a0060,5,0xea932c65d38c9c1936⟩,
⟨310,0x7083401920c004381ac0ba055,73,0x13bb2a1c5da07a797492f625ea80e705b92d54424c8468c78233641e82fd00c714e418e4117181130566204687868e015e0f50407003018000afc254808801fc060841d859309dc04d80130022164a24ac7858f611ec0392c6e50dc11b7614b86e20c410c6e3b54b438fcc15ee33507a71810306e67307fa0c01338a66f4cdc19b51ec403340758b7c⟩,
⟨205,0x3841a00c906001ac0ba055,46,0x2750a3412e413342368a721efa4d00bd0979d1ff83a787548f4f33486584cd197492dd6400c8041022026c62a060099cc338a66f4cdc19b51ec403347a38f511ecc6694cd38f6116f8392c6e50ed5250450ccb4380eb⟩,
⟨310,0x1b230bc05c01fe0f007083601a80c906002dc12007903a01ac0b0050,37,0x13bb22365d908cf19122e8e418c928953b22dc42484e1900808dc11b47d78f2b099a266c4e60aeb1af225c86038f7d1e8c3d1c7b00f66334a669c7b0928228665a1c57b8b7c⟩,
⟨205,0x1c20c906001ac0ba055,42,0x23700af33480088cd30f531ec40ee8cda8d0e337066f409b0a722bec28d0c5a98a830dc3f50ce6172408c65b74b6d96e12dbe4d786ca80cd1e8c3d4466f19b31ec82df06e50dbb1b883104b4380eb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨310,0x6900290099044821c0f206b02c0140092044,5,0x8a210780c28847033e⟩,
⟨703,0x3757a6e12583841b80d806b81e40e806b02c0140092044,33,0xc61060a4edca820faf1e562bac5740ffc31d439d482a8136222e073c0e498b530c260407a819cc1daa4a08a198af716f85e140110f53162059647b10b25⟩,
⟨1123,0xdebeeab5900e106881e40d6049,22,0x237010b26d45c507bd8bc8315061b87a30cde336e66cc7b20b7c1b2a00887a999a4334c3d88cda99b8⟩,
⟨1427,0x1e40e807103581600a0049,5,0x18a531642f202340b7c⟩,
⟨1530,0x1ac812583c41c20d103581740aa049,29,0x28330041024c36867d015e042c04484a30d5e11b86870d5526d45c50b938f4619bc66cc7b20b7c1b2a00887a999a4334c3d88cda99b8⟩,
⟨1909,0x6c881c20d106001ac0ba055,29,0xeba30200afcce60f780bf4164cba417851ec43214cda99b8337a3d24cdd19b733663d907258dca1b7637106208ed52d0e03ac0668d95⟩,
⟨1530,0x6a701c20d106001ac0ba055,30,0x15f97490b5217e83118f7d2f0a2f342c98f62190a66d47b20b7c1c9637286dd8dc418823b5494114332d0e03ac0668d9530206730ce28775⟩,
⟨3072,0x1b23d4e892c1c20d103c81d00d605802a8124088014,54,0x9de113408e0584c88b883b1e9631842dd05a82e92669837f03050548228879597833348402031e8086017211b82368a7202da0f0408915f614684da8b8a0fd500423df42c98f51334a669c7b08dca0c6e3b54941143315ee2df06ca981030c26730ce299b8⟩,
⟨3192,0xd4ee5d81e20e106881ac088005,7,0x2bc2370d0f07824da8b8a0d95⟩,
⟨1530,0x1c20d106001ac0ba055,52,0x248a50681ee83c126c811b879589c4099a27306bc8972180e3e0463c19a3039e669001116592f0a66987a98f62190c3000cdc05fa31506040ce60eeb338a1dd46ca8ef81e163d187a38f601ecc36ec2970dc418824a08a19968715ee03ac5be00cd⟩,
⟨1909,0x1b2307083701a80d006403000f207403881ac0b0050,45,0xa7211aa5e848fd8ea232203d4081b103108be40f8bc29089162011c823709a31ea63d8879589c4134213344e60c861af225c82340c07164a24144958f461e8e3d807b314331daa5a1c6008b7c315062d4ce619c5⟩,
⟨3072,0x3593a6e12583c41c20dc06a034012208703c81ac0b0010,27,0x1e2839d1088206c3a8846f8f5016205d2423916592f0a66987b10b25120a24aca198ed515ee6040ce6179d18026714cde8b7c⟩,
⟨3283,0x35939d012584001c20dc06a024410e0790358160092010,17,0xe751ea0422088b941a2e9211c85e6978516f83b54941143330206730ce299bd⟩,
⟨3694,0xd6486601c20da06b8264122087,2,0x878141a⟩,
⟨3769,0x3c20f106d03401740a004d8244110087,6,0x819923c25046580c721965⟩,
⟨3915,0x24b08c02ec13006b02c0124070014,7,0xab418c07870b6e0de87b08b7c⟩,
⟨3694,0x6b273a224b0f083c41c20da06b834014009104381ac0b004902200e0028005,21,0x3003040f94844833e214c3ae491e0f4b1cdc6390c779965164a24ac941143330206730ce299bd⟩,
⟨3694,0xd64e74449610007883841b80da06b834014009104381ac0b004902200e0028005,5,0x17601d403a887370ed5⟩,
⟨3769,0x49611807082840d605802480e0028010,6,0x15693ec086e11c03db8f61⟩,
⟨3694,0xd64e74449610007883841b80da06a034014009104381ac0b004902200e0028005,2,0x7371749⟩,
⟨3072,0xd64e5204960f107083701a80d006402440f206b02c0110028010,36,0x600c641f281821076429886398e432ca3a887ac14592f0832887370eb919a63218600100800462c94495837a1ec23b54941143315ee6040ce6179d18026714cde8b7c⟩,
⟨3072,0x6b244960f107083701a80d006402440f206b02c0110028010,25,0xe6e0044401ccb28ea2190c3d3c7b11749334c4d00bc199a4334630007b08ed5250450cc57b979d18026714cde8b7c⟩,
⟨3234,0x32ee24b08c026012006b02c0124070014,8,0x55a0c602dd077c06f4669c7b08b7c⟩,
⟨3283,0x6b244960f107083701a80d006401e40d60580280110028010,38,0x451083b0614423819f105528343288c7799651d443ae46430f4f1ec45d24cd310082f066690236846e18006694cd38f611daa4a08a198af730206184ce6179d18026714cde8b7c⟩,
⟨3918,0x6a772ee24b07883841b80d406801e40d605802480a0028011,33,0x171c2898044885080223320401ccb0996527f23aa47a7883b28345d24cd30ca22f0666907b08ed5250450cc57b981033985e7460099c5337a66e05be04ee⟩,
⟨4219,0x6eac3c010007083601ae0c004c81ac0ba055,19,0x33bc51a06af2e4829c834b97292ec83d3c9f30ea91d403d445be0e4b1daa5a1c07585fa⟩,
⟨4666,0x6b241e20e8070836819a0c004c81ac0ba055,32,0x2cc85644925926827c65694a2617312b8e5c70cbd199031ea658ccb0996520f65068ba48e4b1b944a08a1996870bf45e74b908c01338a66f40758b7c⟩,
⟨5380,0x1b2312584001e20e806e036c1a00cd03c81ac092028,11,0x3348adf883b28b85e10bc28f6128663004ce28b7c⟩,
⟨461,0xd4e838418006b02e81540a0049,48,0x230a49b87340cd2162220ec0e68bcd2474541008910080046668c7a708a21e560c2818b0b2506f43d847b0128228666040c3099cc2f3a3004ce28b7c09dc334c7be87751b8866f4cdc05fa019a03acb438c410a5c36ec6e50e4b⟩,
⟨461,0x6a741c20c003581740aa050,52,0x2474343c79580e801e0135441e108e1cea3d4088b941a039e2c40ba481ce0044128cb2c9785334c3d4c7b10c86039a13b8669979d1efa1dd4c1b981030063004ce619c5337a66e05928e4b1b9436ec2970dc418823b54b438af701d62df006685fa⟩,
⟨1909,0x1ac9d37092c1c20dc06a01e40e806b02c0140092044,13,0xbcd30205068ce602bf338a5d24cde8b7c250450ccbc28f62⟩,
⟨3283,0x1ac8ce805301fa0f107403841b80d906b83401600a904381ac0c0049,15,0x42cb9084722b8e3a88cbe196501565d807a30cde33663d90011179d⟩,
⟨3918,0x1b22d63e74049610007e83841b00d005802a410e010,5,0x1089027611b8cd219a6⟩,
⟨420,0x3591a6e12583c41c20dc06802600f206b02c0154092044,51,0x46149370e6802163d38669979d1fdc5d207958c03338a0854c3498bd33980c60c059810107a20fc2de0bcd03480de87a30f5119bc3d80ce38f65338c3bb07858ef8336e66cc7b20b7c1b9436e876a928228666698bc296591ec400980110f53⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨3283,0x1a6e12588c41c20d806b82640f206b02c0140092044,20,0x306c61800cc0136130c20f0878105527c263bc5be14332f0a00887a98b102cb22c949f98f62⟩,
⟨3918,0x1bd6dd503f81f808003c81ac0bc01f,20,0x6c262f03780c031fea3fb8592890512560de87a30f511ec0671c7b299c61dd83c2c77c0b7c⟩,
⟨3283,0xd9169b84960f107083701a80d004c81e40e806b02c0140092044,45,0xb5e1fd01048601840231926308c3a8f4e1aaa1b58b9494a11ca85e78bce8ffc1d3c3a80cb28cd3057e5064ba40f461e8e3d4466f0f60338e3d94ce30eec1e163be0cdb99b31ec82df031b8ed52f0a1dd49f98f62⟩,
⟨5382,0x3757a6e12583841b80d704c81e40e806b02c0140092044,2,0x15f9415⟩,
⟨310,0x34dc24b07883841b80d003c81d00d605802a8140092044,33,0x83c114402ac1850ea0062c658822f97472e88541809b179d30c23004ce619c519a64fcc0d2037a1ec02df076a978500443d4c58816591ec42c943ba8dca⟩,
⟨310,0x1c20c003581740aa050,29,0xeba057e6040ba419cc1efa3de009b17850b263d8864299b5039a3d24cdd19b733663d907258dca1b7637106208ed52d0e03ac06685fa⟩,
⟨420,0x1a6e12583841b80d004c01e40e806b02c0154092044,19,0x6907be19bd08d066ecce298b333986038c080bcd1ec466e8cdb99b31ec82df09411433⟩,
⟨461,0x69bc49610007883841bc0dc06d03641a80d005002600d60580248110070014,22,0xcc84b308dc20ec65100ab1cdc008880399651d443b545e6981033986714cde99b8336a2df09411433⟩,
⟨461,0x92c1c20dc06c835c1a00c803c81d00d605802a8124088014,39,0x49b84578cd2009a01cc089004e09dc00489f60eb90f6e0734bce8f7d162211a07a58bcd316a60dcc080c0133986714cde99b8336a0690bb01415164a3d806e5128228662bdc5be1763⟩,
⟨115,0x35939d112583c41c20dc06c035c1a00a104c01e40d605802a8144092014,27,0x4284a9d8ea92bec3d3c026807309ba019800913ec1d721edc7a88ed5250450ccc1b979d18023d2cc0819cc338a66f457b8b7c⟩,
⟨115,0x35939d112583c41c20dc06c035c1a009803c81ac0b00550288124088014,31,0x54ec85095f6009a137418b046e194439b8011100732ca3a800398f4b06f43d446e50ed5250450cc57b9763302060dcce6179d18026714cde8b7c⟩,
⟨703,0xdebe744496099044821c0f206b02e81540a2049,26,0x677880d1ab00f805738308006001a045101821076423819f0b2512563d446dd852e1b88310457b8b7c306e6184c5a8022⟩,
⟨115,0x1a9dce883841ae0c003581740aa049,39,0x48e8089004e062c11c082a82bf0044401cc77996520f601cc1bd0f61250450cc09b1763039a17e80669687188214b8725979d1efa11a0c5a99cc1b8836ec60099c5337a66e00758b7c⟩,
⟨115,0xd4e83841ae0c003581740aa049,49,0xf2b24742b9c0890faf08dc4edc84410931cea402001199600b66668c83d93f30c4666907a80bcd334c01ccbce8f7d08d062d4c080c0133986714cde99b81daa4a08a198af716f85d8c0e685fa019a03acb438c411b8814b86dd8e4b⟩,
⟨703,0xdd5e9b84960f107083701b00d704c81e40d6049,19,0x6604c3083d211c422073a979d306e3d4060099cc164a2df076a8022222e3d4c9f98f62⟩,
⟨1909,0xd37092c25009904481e40d6049,9,0x198130c20f48471088164a2df00110f53⟩,
⟨703,0x1bd7d37092c1e20e106e03601ae0d004c81e40d6049,35,0x2d7837806d61fd0528472a179e2f3a3ff074f0ea032c463b082a877518066324c6118371e8c3d1c7a88f60338e3d94ce30eec1e163be05be0ed51ea64fcc7b102bf⟩,
⟨2108,0x37adbaace807801e20e106e03601ae0d005001e40d6060,9,0x6d61e9c528472a179e2f3a3ff074f0ea0⟩,
⟨2223,0xd37092c4620e106c035c1320790358144092044,25,0x69427f40118afb183209ba06003ba833e08dc20f482a90f027c263bc7a894332ec659640110f5327e66690cd30f62⟩,
⟨115,0x3841ae0c003581740aa049,32,0x10780afc7bd8c911aaa66f4ce297291ea03a78cb288af27e606907b119b500e60734cdb99b31ec8392c6dd852e1b88310476a968701d603342fd0136⟩,
⟨461,0x34dc24b07083701ac0d406802640f207403581600a2049,31,0x5cb45390ea21aaa28d0bce84da09ba3df422f84680eea62d4c1b8c0133986714cb117482e885d249f997851ec43d447b019b733663d905be0ed5⟩,
⟨703,0x6b272ec24b07883841b80d406803200f206b02c0110028010,2,0x2370c00⟩,
⟨77,0x6a744960e106e03581a80d006401e40e806b02c0124088014,25,0x8d42a080134089004e062c0afcbce8f7d08d062d4c1b802218026730bc1978520446714ba499bd33700de87b08b7c⟩,
⟨77,0x1c20c003581740aa049,16,0x39a0690cda804d00e6392c6e50dbb0a5c3710620968701d603342fd0136⟩,
⟨115,0x1c20c004c81ac0ba055,44,0x21360f501f2803003000cf841e905527c263bccb28e9e282a392c2970c410c6e50cc76a85fa334c59640e780221ea636ecc0819cc16f83d40ba497852d0e66e06428f641b943d8864300eb191001340668f65⟩,
⟨77,0xe106001ac0ba055,47,0x26b02b30ae8180e3e0460004f0020c2fb42de078a00e63bacc5a985030200088cd319bd33983d4c7b119b819103218642804d026c17e80668af701d64a08a1996871df03c2c7b20f651ecc2df07258dca1b7614b86e20c41⟩,
⟨115,0xdd5e9b82300e106e034018209803c81ac0c0058,21,0xe7b294c42b088c1607037a29c8afb0a341d6630980e780221ea62fb47ab19a61ec45a5c6008b7c⟩,
⟨205,0x6f5f4dc0e1068032013007903581740aa048,37,0x18e33224429887a92bb107a3cac68786971a3205c85660d1e026439103cc0073337032206428f641eca392c02685f40b7862d40e780221ea62fb4c080b7c1eac66987b10dbb⟩,
⟨235,0x6f5f757a6e070834019209803c81ac0ba055,40,0x19c4435c20110b4216010a084b1547107a1a5c68c81721a3c04c86c10e400f3059b00398c011e8e33787b019b31ec8392c02685f40b7861d40e780221ea62fb4c080b7c1eac66987b10dbb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨310,0x37afac8d3703841a009803581840ba055,26,0x75c083d1a1c1a5c68c81721a3c04c83cc19b31ec8392c02685f40b78073c0110f5317da60405be0f56334c3d886dd99b8⟩,
⟨205,0x37afa6e070834013007903581740aa048,29,0x75d02a004f441e9096215806f4afb0a341d6604d8cde99c501d603347b00c26009a16f00e780221ea62fb4c080b7c1eac66987b10dbb⟩,
⟨235,0x1bd7d37099c1c20d0060826c1300740358160090021,32,0x16845a5c64410e0212c436841e883e286e05403c2875d0eec1d887a30f511ec03d942de01cf2bec42b00de8a3400443d4c5f6981016f83d58cd30f62⟩,
⟨235,0x6f5f4dc267070834013609803581740aa048,37,0xfef168e5a5c644017a21c042582b790da107a13c01a50d1902e403ac85601bd2bec28d01bd0f601eca14b86e2004d0be816f00e780221ea62fb4c080b7c1eac66987b10dbb⟩,
⟨235,0x37afa6e070834013609803581740aa048,37,0x144d332841a891c956f2d2c3fbc7e299c528e420f4cde86970e7434640b901361b8604c83cc0eb301d603347b00c26009a00887a985f40b782fb4c080b7c1eac66987b10dbb⟩,
⟨235,0x1bd7d3703841a009b04c01ac0ba055,40,0x322043b0c7087df22dc43680bd083d107c15bca1b81502bec28d03c287860eba1d887520eb3055a0278094031801d60de82970c26009a00887a985f40b782fb4c080b7c1eac66987b10dbb⟩,
⟨420,0x1a6e0c803841a00c104f82440d6028,7,0x4368409083d120a24accd90f53⟩,
⟨461,0x37afa6e13383841a00c104d02600d6058,23,0x1d740a8013d03486388c7f92db2158525488c01bd2bec28d02de01cf00443d4c5f6981016f83d58cd30f62⟩,
⟨205,0xdebe9b81c20d004c01ac0ba055,49,0x12a2257663dc1e0990f190a41908e5956f2d2c55207e29472107a66f434b8086019a1ce868c8172026c04c8181009e1b041e6075981cd01d62fb40e7981006f43d907b00e4b1b763104613004d1eac00887a985f40b7866987b10b7c⟩,
⟨235,0x1ac8cd104601a00c105802a414009103581840ba055,9,0xeb81a1c1a5c68f06b333663d9072599b8⟩,
⟨235,0x34dc118070834013009103581740aa028,32,0x2e8e437086d98fc31c8637c0d201bd2bec28d075980eb1ec037286dd8c2616f866987b100221ea666f4ce299cc019a4cf441e8812336401344958905⟩,
⟨310,0x1baad3705201c20d006082dc13e0910358154050019,31,0x3ca80af96952d2c318464290e0046e42580d210ac22303d80cdb99b31ec83d580130022337066f4ce2933d102466c84958905211245b841e8f53⟩,
⟨310,0x34dc0e1068026012206b03001740aa028,66,0xcb291ee1d4457f072a0f5a07d84af48570428214c470887016971fdc343835a06af0c80087c374855b0f0c1b5809b116e2bec28d07598b2533663d90ce30eec1e163be07258dc1184c2df001300220b7866987b119bd338a673006684ee267a2048cd9004d12562414844883d1ea66078bfb981130146178c0680eb⟩,
⟨235,0x1a6e070834013009103581740aa028,42,0x4b789aa1ef04aec86a16971a1c1a5c7f70d1e0d66370c6c10e44026c6294c0680eb10243d24482892b338c3bb07858ef8337466dccd98f641c9666c87a999a61ec466e0cde99c53398033499e804d⟩,
⟨310,0x674013006102e815407002c0120040010005,9,0x3c900565fccc058d1e0d660c082970c41⟩,
⟨461,0x12504001c20dc068030416009d048823010e060,22,0x31b14592bf8525433b8ea2295a4a88cb1992931ee63c0c7118e331c0637c853133d1d4857d87599472⟩,
⟨703,0xd37030416e0740358160088037014806402800c,16,0xa1615bc3b10096027a602c015802e1eac17d05be018000443d4c18b837a⟩,
⟨461,0x34dc100070834016009804881ac0ba055,57,0xb5b1fea27804ef18c32e9c39500b3980b30143a881ea06ad02e41a5c3c281cd1e8e3d447b019c61dd83c2c77c0e4b1b940334c70196331c442981f282bf2bec28d07598136062e0de80c004ee0be800884828c2616f803ac2de19a61ec431046e2052e1b764cf40268f53⟩,
⟨1119,0x1bd6d3704041c20c1035816006e029,28,0x314a62c84bb8983152423447bc0fc42d305a5cb4a96961ff82c947a48f461e8e67187760f0b1df066e8cdb99b31ec82df0ce608d4⟩,
⟨1530,0x1f40e206b02e815402000d,8,0x2fec63041e495f00d68347c4828dc4⟩,
⟨2108,0x4ce17104001fc0d603801800a4048008,12,0x101a0b4c5b2983331866290c510f471ea2293c51a0b7c⟩,
⟨2108,0x1baa12504001fa0f007083701a00a003f81ac0c003801800a4048008,25,0x16f01d3e3ca07c809771c7420f06048f461e8e671c7b28b7c337666e0cde99c511a83acc7bc19ba336e66cc7b20f49⟩,
⟨235,0xd3703841a009804881ac0ba055,59,0x39eca5311180eee1e182ea15ff2cb03fd441e0fee0bf43d687bc0c1e183e4d349a513551398073422f82bf2bec28d07598136062e0600075933d09dc3d24482837a338c3bb07858ef8337466dccd98f641c9636ec2970dc41882309802680221ea617d02de19a61ec42df0ce600cd⟩,
⟨310,0x69b8232100070833418209d03881ac040011,9,0xeb3093a13607c58c2616f86294c06946d⟩,
⟨461,0x12505700e806002e816809804101b809c04802000e0064028008,5,0x2a7168e57d83470eb3⟩,
⟨679,0x2090a002000e804101e00e006e0300138090040014,3,0x20003878508⟩,
⟨703,0xd3704001fe0fd07883a01b80d0066830416209804601ac0b004c0220090028008,23,0x5cc0b8297311a0465e8ca1993b092e6648cc799942e3859607ad15892b482df07ab19a61ec400887a99721⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨461,0xd3703841a009803581740aa029,91,0x5da0a8517432f7c467c680197832ee5e08bd595c72b7e56d415f8ff516bc2d1415397211fdc370c7200e44039a3dec09b0d0e28e4117c05783e50d2e3cac117080e00560118078018a096606004958f471ea23d80cd38f61338c3bb07858ef8336e66cc7b20e4b1b9437042970dc41882309802680260be866f4ce299cc019a1ec818a046e334816f01bd182b31866028c41180b30686034c27180e039c03ac6dd80221ea666987b10b7c⟩,
⟨679,0x1bd6d3705c02b812807081f00d605d02a813006e0280120070022008,35,0x39a017788141ef613604be16970d1c3fb8482892b338c3bb07858ef816f8392c6e099b21ea666eccdb99b8107a51c834b99a61ec4013468719bd338a6730cd98f64⟩,
⟨679,0x37ada6e10485c02500e103581740aa0370140090022008,53,0x14aa1fea45dc40a15f618223ff07c80f7b1d662d0060195f01b862d1c153946d28e402bc34b802b008c3d24482892b1e8c3d447b019c71eca67187760f0b1df066dccd98f640a5c37106208c2616f866c8cd30f6200443d4cce61882317a551c41e804d⟩,
⟨703,0x3755a6e070826012007d03581740aa025,38,0x1db146d28e40edc4d20ffc1ef61a5c7598b402be01ad06e18dc4184c0134cdd99b733663d90cde99c5301a5fdcc0518bd30166138c0701ce1b7666987b10b7c0fb202d80110f53⟩,
⟨951,0x36f9a6e07e83c41c20dc06683040d6028,14,0x734156c1028241449599ba336e66cc7b219b21ea620f4b361697⟩,
⟨1175,0xdd569b82ec1700ae050026c11008703f41c207c03581740aa04c01b80c8050026010006402200c,35,0x37302a00c09180e1ba42ad869a04221a3826684d81ef00edc6870f4912563c2ccdd0e4b1b8236e8026802600443d4c2fa0b7c337666dccd98f64337a671418a037a⟩,
⟨679,0xd3703841a009803581740aa037,73,0xf59102835547bd84e009c451b41dd06971d6634e43578d1e092e5a5cb360fee057e02d83eb82a7120a3d1866f19c61dd83be06208c26009a66c8cdd99b733663d90cde99c5339803343d9031408dc66902de037a307c5fdcc54988230d2602cc1a18a530006034c27180e107a08ac0e68f0b305660280e700eb1b7666987b10b7c004c00887a9892b⟩,
⟨205,0x69b81c20d004c01ac0ba055,38,0x1db8d0e1fdc3dec68f0dc309b03acc51a02a7039a6294c06846e039c03accde99bb338a673006699c61dd83c2c77c19b733663d907258dbb184c01345be00221ea66690cd30f62⟩,
⟨235,0x37ada6e07083400f807003581740aa028,47,0x57d89348eb3321e3478acd14ad20c6343871d992702940edcab61130102866f4b4b966c1ef666ecce28fee339824144958f60338c3bb07858ef8337466dccd98f641c9630985be19b21eac4ff89f8004d211c20f47a980cd⟩,
⟨461,0x334424a0cc030413208804381740aa04d,6,0x82495f60d2e3acc3578d1e⟩,
⟨330,0x6eab4dc17807883841a007c03581740aa028,63,0x2bac5508c0f13ee3fa093497be295a5eacb2815932e3e49b81db8d0e039a2bdc7e2114231dc6448c8795c72b90418ccc4156c337a0528cdd99c5338c3bb07858ef8337466dccd98f641c9636ec6e20c2616f83d58cd30f62211c5a54c939979226020f440a092b120a66c89ff13f0019a01347a98f60⟩,
⟨679,0x6eaf4dc2660fe067033417e07e83c41c20bf04c81ac0ba055,28,0x2b34516c7ad144126e45944a4c15ac27243fd834b8b5e0d6639107208eb31e8e3d447258c2616f866987b113f02d2a59b00268b72⟩,
⟨330,0x37afa6e07883841a007c03581740aa028,33,0x159a1eb45a48afe15a6209c57d815394ad2cd83fbc0a51991324e63e0c7911302d2a2050482892b1ec0392ccd913fe27e00134847083d1ea60334c5a98c9⟩,
⟨679,0x1ac8d3704001fa0c105b82c01520a004c81ac0ba055,21,0x15941a1c3d680e695fc2b4c5a48cc8904d224c413889619b31ec8392c6130b7c334c3d888470f53⟩,
⟨703,0x3757b7dd9167403c010007083701b40d406802e016e0a9050026410e06b,16,0x1f1c3d40aa214bb31de63acc7514192e9041447a48f60336e66cc7b2108e⟩,
⟨703,0x3757b7dd91674044811c07e83841b80d4068030417c0bb05b82a413209004381ac028011,21,0x677071650a034b87792cac4fa015f80b232c463e06130b7c334c00889ff13f02cd85a5c88b15e8⟩,
⟨88,0x1bd7dd5edf7645a6e07e83841a00b703581740aa028,48,0x2e405954bd219942f7a343802c114923b441440e69133323863b015f95e8183e111041f084e054e45b888b090512563d80cdb99b31ec8392c6e5052e184c2df0cd919a61ec400889ff13f0211c20f47a980cd303a66f4b4b804d⟩,
⟨461,0x6c8b3a019808803f41c20dc06683041760a904e826410e06b03080c0040011,26,0x6aa970301c050c8b2b143e0dac321476800ab28324454881910223a066dccd98f6400444ff89f8108e2d2e66e0cde9392⟩,
⟨88,0x1a6e07083400f807003581740aa028,71,0x320c8f8916f062c53f07bb828d28965974059130e32226640c7b98ef31d863b4c7581cd088820f8427059712f84e4868706971a3c1acc6c10e440f303acc4fb95f600b066e0b4b966c337a3fbc7be8f7c1ef00528c0180eb1e922414495837a337466dccd98f641c9630985be19b200446690cd30f620c464ff89f8004d211c20f47a980cd⟩,
⟨235,0xdd589282000fd07083641a00a904c821c0e206b02c0154090030,12,0x12e6301cba38c73015650547b20f6016f837280110ec0⟩,
⟨330,0x4001c20dc06c034016e0a90500264114060,3,0x65947501246⟩,
⟨235,0x6eaf3a00e106e03401820a904c822810e07c03881ac0b0055,25,0xff62efe3024751095632ca5d1c07580ab282a05284e4169731503fbcce60f601b9400889f815f61d663b006130b7c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨461,0x1a6e07e83841a007c03581740aa028,33,0x4bf0888503ca1002a702942720b4b890512563704cd913f01f1628d0afb0eb31d8030985be19b8337a67140758058107a03347ab0f531ec401346dd8e4b⟩,
⟨703,0x1baa0bc03841b209903a01c40d6058,13,0x468190a3f10a079420337466dccd98f6416f866e0cde99c5⟩,
⟨88,0xd3703841a007c03581740aa028,31,0x3080826814a23b40afcc5a8fee039a03ac88b15f61d663b0002c19c61dd83c2c77c0e4b1b7637106130b7c1ec43d589f8004d211c20f47a980cd⟩,
⟨88,0x69b81c20d003581740aa028,31,0x505c0a513e818404978c7b904d31d863acc75104928e457d834b8eb30d68370c02c108e107a3d807258c2616f83d4c7ab19a61ec44fc0066804d⟩,
⟨235,0x3591a6e08803841be0db06402400d6030,4,0x190a2560cdc0f64⟩,
⟨461,0xd9183f01f006b,4,0x18023f14ce28b7c⟩,
⟨703,0x1bd713381ac0ba05501e00a4022005,7,0x200c254817a306e22405be0180⟩,
⟨1175,0x69b84ce100070836413207d03581740aa029,35,0x62f4c190b4110e63054ce602bf337066f40e689b708dc430434b86b4168e3fd07a30f51337466dccd98f641b8830985be00221ea66690cd30f6227e00134afb1420⟩,
⟨1181,0xdd569b82000fd07083701b60d9060826412006b03001680b0029,29,0xe9b031e12fc4bc09b708dc00887a999a4334c3d889f80a342bec3acc6130b7c1f885080cdd19b733663d90644140f1eca66e0cde99c5⟩,
⟨1431,0x1baa08003f41f00e106e036c19a0b705001d00d606002c012407803701800a4028005,19,0x277c60a18b20a103a6cc1a1832031e0b884480b7c03003f10cdd19b733663d9018c837a⟩,
⟨1431,0x6eab4dc100070836413206b03001740aa029,62,0xcbe975f23ae4d6c74d972115783de04ca887b0b2e343835786ad0d2e4304844132e093a59b07f7050511445d20cde8c881f8867147a48f65338c3bb07858ef8337466dccd98f641c9637286e08dbb0a5c3710cd30f6227fc4fc00c0002214684458afb0f532840503ca0a84971d6630980268b7c⟩,
⟨1530,0x1babd9169b82000fd07083701820a003581800b0031,9,0xabc132a25f451a15f61d6630985be166c⟩,
⟨1683,0x6c8b591a6e08003841b20d003581800ba055,49,0xea212b0659486086930d2e1ab40bd080305a617e8ba419b73366392c6e50dbb334c3d889f808902bec5054c0198372cd83fbc24b8eb3184c2df002683e500600c6464299b81ec8503c1bd0c41030000887a9852e3398165c02c00cd⟩,
⟨1683,0x3591a6e08003841b20d003581800ba055,24,0xa0a22887e28693190a66e07b2052e1b8806000110f53146857d87598c26009a2df0a10140f3398165c02c00cd⟩,
⟨1175,0x1a6e08003841b20d003581800ba055,43,0xafc2370b48265c25cca58097d119a3cacb03850514e43f14a0d19bd0d2659b07f799cc0b2e125ca100f601c9636ec2970dc4334866987b113fe27e003340c0005800443d4c51a15f61d6630980268b7c⟩,
⟨1175,0xd3704001c20d003581800ba055,51,0x3f101a98e9f191060c87f719cc008c0afc4db846e21100cf835a06ad23b4491c34a18ef32ca3a8024b91162bec3acc1bd0f65338c3bb07858ef8337466dccd98f641c9631046130b7c1eac6690cd30f6227fc4fc0066804d030001600110f53⟩,
⟨1431,0x668849410007903841b80d806a0340182099045021c0a00440148080038014,32,0x2ffe00b0144808808dc4cb84e614ad28825284ba1145907ca63c0a5d9372254063a8cb2923e248616b834a19a40c464ff89f80180004451c89c90697⟩,
⟨1683,0xa004401800900400140088030010005,3,0x5ffc0160289⟩,
⟨1662,0x1bd6d3703841900c104c82400f806b03080c005201c,16,0xcfc32207bc0fee33983d247b299c61dd83c2c77c19ba336e66cc7b20ec0⟩,
⟨2108,0xdd504a01f00c803580c0052024,10,0x1a98c881f880de87b299ba336e66cc7b20b7c⟩,
⟨2126,0x23009404001fa0f806e03501a00c805e02300d604c02480c0052005,17,0x172119fa3438b5399bd2cc43f14246035306f466cc7b20b7c030064c0ca29994⟩,
⟨2126,0x23009404001fa0f806e03501a00c805e02300d604c01800a4022005,14,0x67e97212d4e03f8b2e99bd1a1e66e0642884e33286514c980f64⟩,
⟨1662,0xd3704001c20dc06a034018209904801f00d606102801300880300148080038014,27,0x63ec4270fef107860dc33f00b207ca1a4c044046e33484fc00c0002228e41a5ca10140f0b2e66987b10f561ea630985be0f60⟩,
⟨1683,0x69b41f00cc06402000e806102d0130070029,8,0x15de22887e28c85337a343c68719b3⟩,
⟨2126,0xdc06803341820a004e8264122087,3,0x42e09971392⟩,
⟨1175,0x69b82000e106801ac0ba055,35,0x19f843a884e0d26503ca1005970d2e34783598dc31b0439103cc0497164a3d907b00e4b1b9437042970dc4188230987a98f56334c3d889f800cd009a224002c0b7c⟩,
⟨1431,0x6b1c1f80f004c81840ba055,4,0x1fde3dec6e18ec0⟩,
⟨1662,0x4a01f00f004001ac0b405802480dc052005,3,0x6804448b7c⟩,
⟨88,0x34dc0e106801ac0ba055,39,0x29744688fef035463dcc75913e190a19f8c5a983708be57d851a0eb30b2e66e0cde81cd2d2e5a54b4b0ffc092e01609f800cd004466987a98f62336e66cc7b20dc11b7630980268b7c⟩,
⟨205,0x1b23080838418206b,3,0x734b4b9696⟩,
⟨426,0x26708003841b80d00648304132087,8,0x32c463b0750113e281e4fc0afb0ed6⟩,
⟨1119,0x33210007f83c81c20dc06a0340140060,5,0xea232c45d38c7618eb⟩,
⟨1175,0x35921e008003fc1c20dc0680324140060,4,0x2dd65dfc7500ea2⟩,
⟨1662,0x353a26707c03d81c20dc06a03401920c104381c40d6058,37,0xea714f825b8bc109cc2cea52a8ba7199532546584cb01965092e2a380d516072bf0297c76b15f614683c2c7b0181030a062a0ce619c5019a59b00e68c0716f83f14cde99b8⟩,
⟨2126,0x1a6f0f084001fa0e106e03341920bc0580280130087035816005001c,22,0x95d90a50d2e2fb4cd3083b24ba5ea8b2e999031c86584cb1196516f86040ce619c5337a66e0cda90a2⟩,
⟨2185,0xd3788843c010007f83f41ec0f207403841b80d406803341920c105d02c0140087,21,0x192a2a1e52b48b895b22b584990aca16472f125994bc1119f2dd45ea8a5d965d2e9c6640b3610a2⟩,
⟨2223,0x1ac907f83841be0d4,3,0x5d24bb2177f⟩,
⟨2392,0x69082300b605702a013c0980358160050005,6,0x48501bd10be20ec4958b7c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨1662,0x7c03841a008703881ac0ba055,72,0x212441904ac0c212b5a59d4bc8149a2f045baca5d88af29546658c93190f111221387fb0b5e1622264c4d089cc1a1e10f84b78d1e0d6613607600d821c823acc33f0022164a3d1c7a88f60334e3d847258dca184c6040c5418c9019a59b00e6804d1bf032182340faf15d623245740c0715ee2df06dd8dc4316a6730ce28fc5337a66e0cda8058⟩,
⟨1835,0x1ac90ff03fc1f00e106c832410c07103581740aa019,41,0x18aa13e4275c2b7072b131e25bc2780d820f303accafb16072cea5e08b758b251e1636e82970c26302062a0066804d039a3ebc5758c071b8836ecc5a99cc338a2bdc7e299bd16f83fdc4578dca⟩,
⟨1835,0xd6487f81fe0f8070832413008603881ac0ba055,23,0x11ec156844a06761cac2d5052e184c0134c08046811922ba06038af716f836ec6e218b5339867147e299bd⟩,
⟨2185,0x1ac9d2103fc1c20dc06803241820a004c82180f207703881ac090028,24,0x334c1a5040a848a32ca2dbc72c844a092e3acca078ec027fc24144958c2630a06730ce280cd337a2bdc6038b7c⟩,
⟨2419,0x3fe0fd07083781a00a004301ac0ba055,18,0x34b86b3334c3a887aa99642030401cccc999a1c960334cde99b8336a0160b36004d⟩,
⟨1835,0xff07c03841a00a003881ac0ba055,35,0x401c94819651622125c4448ec00e5625cc4578b251c963728066804d039a32182340aeb11922ba06038af716f836ec6e218b5339867147e299bd337066d402c067e⟩,
⟨2185,0xd9183f81c207903881ac0ba055,21,0x99312de2d786c10e411d6628d07fb0a5f1e163d1c7a88dbb184c0134c5418c9339867146038b7c⟩,
⟨1662,0x3e01c20d003881ac0ba055,33,0x44a2998025051a05aa00242a389f807b70e56222433f08c915d0301c234037a1b763710613004d30206140c5a99cc338a2bdc7e299bd337066d402c0b7c⟩,
⟨1835,0x8c038414207903581840ba055,15,0x24c2c5043e0d660de8cd38f6128da00483db93f0009a2bdc5be0dbb⟩,
⟨1266,0x1a9d07e83c41c20a103c81ac0ba055,40,0x1cd055a841d82bf0d5a168c2c505aa088213c851a0eb30e561b500e781ce002451b460c148f267a4fc03db8f60334e3d847258dbb0a5c3098c0819cc338a0334cde99b815ee2df0b36004d⟩,
⟨1835,0x1a6f13384001fe0fd07903c41c20de06e03401820a0,17,0x16732c385ec4bd5166233206654cb099601d44581c76b15f6337a66e0cda966c⟩,
⟨2185,0xd9187842000ff07e83c81e20ec07403701a00bc,7,0x5ec4b98966232f46640cb19961⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<103 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0x108020c0410081010001fc03f007d00f801ec03d007900f001dc03b007500e801c8038807000de01b8036806c00d601a8034806800ce0198032806400c60184030005f00bc017402e005b00b2015c14f805600aa0150029805200a20140232004e0098012c02500490090011c02300450088010c0210041 else 0x188030c06100c1018002fc05f00bd017802ec05d0e90017202e005b80b6016a02d005980b2016202c005780ae015a02b005500a90150029c05300a50148028c05100a10140027c04f009d0138026c04d00990130025c04b00950128024c04900910120023c047008d0118022c04500890110021c0430085)) else (if page<4 then 0x20c041408201030204040408000ff01fc03cc07e80fc01f603e815f80f901f003dc07b00f501e403c407800ef01dc03b407600ea01d203a007380e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d601aa035006980d201a2034006780ce0198032c06500c90190031c06300c5 else (if page<5 then 0x29605240a40147028c05140a20143028405040a0013f027c04f409e013a027204e009b8135026804cc0990131026004bc097012d025804ac09501290250049c09301250248048c09101210240047c08f011d0238046c08d01190230045c08b011302240444088010f021c0434086010b021404240840107 else 0x31406200c38186030a06100c18182030206000bf817e02fa05f00bd817a02f205e00bb817602ea05d00b9817202e205c00b7816e02da05b00b5816a02d205a00b3816602ca05900b1816202c205800af815e02ba05700ad815a02b205600ab8156116005540aa015302a4054402d0150029e05380a6814c))) else (if page<9 then (if page<7 then 0x39207200e381c6038a07100e181c2038207000df81be037a06f00dd81ba037206e00db81b6036a06d00d981b2036206c00d781ae035a06b00d581a90350069c0d301a503460688a0a01a10340067c0cf019d0338066c0cd0199033012300cb8196032a06500c98192032206400c7818e12b006340c6018b else (if page<8 then 0x406080810089b3040007fc0ff01fd078407f00fd81fa03f207e00fb81f603ea07d00f98e3703e407c40f801ef03dc07b40f60462129207ac0f501e9031207a00f381e603ca07900f181e203c207800ef81de03ba07700ed81da03b231e00ec01d703ac07540ea01d303a407440e801cf039c07300e581ca else 0x47e08f811e823c047608e811c8238046e08d811a8234046608c81188230045e08b8116822c045608a81148228044e08981128224044608881108220043e087810e821c0436086810c8218042e085810a8214042608481088210041e02ac107020d0418082c10502090410081c103011501e8081475d8204)) else (if page<10 then 0x4fe09f813e827c04f609e813c827804ee09d813a827404e609c8138827004de09b8136826c04d609a8134826804ce0998132826404c60988130826004be097812e825c04b6096812c825804ae095812a825404a609481288250049e0938126824c049609281248248048e09181228244048609081208240 else (if page<11 then 0x5840b0416002be057a0af015d82ba05720ae015b82b6056a0ad015982b205620ac015782ae055a0ab015582aa05520aa015302a505480a8c15102a105400a7814e829c05360a6814c8298052e0a5814a829405260a481488290051e0a38146828c05160a281448288050e0a18142828405060a081408280 else 0x6060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f405e60bc817882f005de0bb817682ec05d60ba817482e805ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b4416802cf059c0b3416602cb05940b2416402c7058c0b1416202c3)))) else (if page<18 then (if page<15 then (if page<13 then 0x6860d081a08340067e0cf819e833c06760ce819c8338066e0cd819a833406660cc81988330065e0cb8196832c06560ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06160c281848308060e0c181828304 else (if page<14 then 0x7060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b8837006de0db81b6836c06d60da81b4836806ce0d981b2836406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a28344 else 0x78a0f101e183c107800efc1df03bd07780eec1dd03b907700ed81da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398072e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388070e0e181c28384)) else (if page<16 then 0x80a10102018402080210001ff83fe07fa0ff01fd83fa07f20fe01fb83f607ea0fd01f983f207e20fc01f783ee07da0fb01f583ea07d20fa01f383e607ca0f901f183e207c20f801ef83de07ba0f701ed83da07b20f601eb83d607aa0f501e983d207a20f401e783ce079a0f301e583ca07920f201e383c6 else (if page<17 then 0x88a111022184420882110021f843e087a10f021d843a087210e021b8436086a10d02198432086210c0217842e085a10b0215842a085210a02138426084a109021184220842108020f841e083a107020d841a0832106020b8416082a1050209841208221040207840e081a1030205840a081210202038406 else 0x91412242440487090c121424184820902120023f847e08fa11f023d847a08f211e023b847608ea11d0239847208e211c0237846e08da11b0235846a08d2119809d846509321184230045e08ba117022d845a08b2116022b845608aa1150229845208a21140227844e089a1130225844a089211202238446))) else (if page<21 then (if page<19 then 0x994132426404c7098c131426204c30984045026084c0097e12f825e84bc097612e825c84b81ea83f4025b84b6096a12d025984b2096212c025784ae095a12b025584aa095212a025384a6094a129025184a20942128024f849e026c127024d849a0930125824a8494092612482488490091e1238246848b else (if page<20 then 0xa16142828485080a0e141828285040a061408280850009fe13f827e84fc09f613e827c84f809ee13d827a84f409e613c427804ef09dc13b427604eb09d413a427404e709cc139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135426a04d309a4134426804cf099c133426604cb else 0xa9615282a485480a8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c85380a6e14d829a85340a6614c829885300a5e14b8296852c0a5614a829485280a4e149829285240a46148829085200a3e147828e851c0a36146828c85180a2e145828a85140a26144828885100a1e1438286850c)) else (if page<23 then (if page<22 then 0xb1616282c485880b0e16182c285840b0616082c085800afe15f82be857c0af615e82bc85780aee15d82ba85740ae615c82b885700ade15b82b6856c0ad615a82b485680ace15982b285640ac615882b085600abe15782ae855c0ab615682ac85580aae15582aa85540aa615482a885500a9e15382a6854c else 0xb9a17302e585ca0b9217202e385c60b8a17102e185c20b8217002df85be0b7a16f02dd85ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a60b4a16902d185a20b4216802cf859e0b3a16702cd859a0b3216602cb05950b2816482c885900b1e16382c6858c) else (if page<24 then 0xc18182c30506090c10121030386060c0a181030186020c0218002ff85fe0bfa17f02fd85f90bf017dc2fb05f50be817cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dd0bb8176c2ed0d190bb217602eb85d60baa17502e985d20ba217402e785ce else 0xc98192c32506490c90191c32306450c88190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b06350c6818cc31906310c6018bc317062d0c5818ac31506290c50189c31306250c48188c31106210c40187c30f061d0c38186c30d06190c30185c30b06150c28184c30906110c20183c307060d))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then 0xd1a1a30345868a0d121a2034386860d0a1a1034186820d021a00427067d0cf819ec33d06790cf019dc33b06750ce819cc33906710ce019bc337066d0cd819ac33506690cd0199c33306650cc8198c33106610cc0197c32f065d0cb8196c32d06590cb0195c32b06550ca8194c32906510ca0193c327064d else (if page<27 then 0xd9c1b3436606cb0d941b2436406c70d8c1b1436206c30d841b0436006bf0d7c1af435e06bb0d741ae435c06b70d6c1ad435a06b30d641ac435806af0d5c1ab435606aa0d521aa035386a60d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d321a6034b86960d2a1a5084d86920d221a40347868e else 0xe1c1c34386070b0e141c2438407070e0c1c1438207030e041c0438006ff0dfc1bf437e06fb0df41be437c06f70dec1bd437a06f30de41bc437806ef0ddc1bb437606eb0dd41ba437406e70dcc1b9437206e30dc41b8437006df0dbc1b7436e06db0db41b6436c06d70dac1b5436a06d30da41b4436806cf)) else (if page<29 then 0xea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc39907310e601cbc397072d0e581ca839487280e4e1c9839287240e461c8839087200e3e1c7838e871c0e361c6838c87180e2c1c5438a07130e241c44388070f else (if page<30 then 0xf221e403c7878e0f1a1e303c5878a0f121e203c387860f0a1e103c187820f021e003bf877e0efa1df03bd877a0ef21de03bb87760ee81dcc3b907710ee01dbc3b7076d0ed81dac3b507690ed01d9c3b307650ec81d8c3b107610ec01d7c3af075d0eb81d6c3ad07590eb01d5c3ab07550ea81d4c3a90751 else 0xfa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c3e107c10f801efc41e07be0f7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d187a20f421e803cf879e0f3a1e703cd879a0f321e603cb87960f2a1e503c98792))) else (if page<34 then (if page<32 then 0x1020203c407080d1018202c40508091010201c40308051008200c401080110001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d1 else (if page<33 then 0x10a0213c426884c109621284248848108e21184228844108621084208840076e20fc41f083d107620e80d20839107020dc41b0835106820cc4190831106020bc417082d105820ac41508291050209c41308251048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c4090811 else 0x111c2234446088b111422204438886110a221044188821102220043f887e10fa21f043d887a10f221e043b887610ea21d04398e3a0cfe1aac439087110e021bc437086d10d821ac435086910d0219c433086510c8218c431086110c0217c42f085d10b8216c42d085910b0215c42b085510a8214c4290851)) else (if page<36 then (if page<35 then 0x1198232c46508c91190231c46308c51188230c46108c1118022fc45f08bd117822ec45d08b9117022dc45b08b5116822cc45908b1115c22b445608ab115422a459a88a8114e127445308a51148228c45108a11140227c44f089d1138226c44d08991130225cb168896112a22504498892112222404478693 else 0x1218242c48509091210241c48309051208240c4810901120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e511c8238c47108e111c0237c46f08dd11b8236c46d08d911b0235c46b08d511a8234c46908d111a0233c46708cd) else (if page<37 then 0x129a25304a5894a1290251c4a309451288250c4a10941128024fc49f093d127824ec49d0939127024dc49b0935126824cc4990931126024bc497092d125824ac49509291250249c49309251248248c49109211240247c48f091d1238246c48d09191230245c48b09151228244c48909111220243c487090d else 0x131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44bd897a12f203ac4bc097712ec119c4ba897412e425c44b8096f12dc25b44b6096b12d425a44b4096712cc25944b2096312c425844b0095f12bc25744ae095b12b425644ab895612aa25504a9895212a225404a7894e)))) else (if page<44 then (if page<41 then (if page<39 then 0x139e27384e689cc139627284e489c8138e27184e289c4138627084e089c0137e26f84de89bc137626e84dc89b8136e26d84da89b4136426c02fd09af135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f else (if page<40 then 0x141e28385068a0c141628285048a08140e28185028a04140628085008a0013fe27f84fe89fc13f627e84fc89f813ee27d84fa89f413e627c84f889f013de27b84f689ec13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d813ae27584ea89d413a627484e889d0 else 0x149e29385268a4c149629285248a48148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d851a8a34146628c85188a30145e28b85168a2c145628a85148a28144e28985128a24144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10)) else (if page<42 then 0x151e2a385468a8c15162a285448a88150e2a185428a8415062a085408a8014fe29f853e8a7c14f629e853c8a7814ee29d853a8a7414e629c85388a7014de29b85368a6c14d629a85348a6814ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a5414a629485288a50 else (if page<43 then 0x159e2b385668acc15962b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a985528aa415462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a90 else 0x161e2c385868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e8afc15f62be857c8af815ee2bd857a8af415e62bc85788af015de2bb85768aec15d62ba85748ae815ce2b985728ae415c62b885708ae015be2b7856e8adc15b62b6856c8ad815ae2b5856a8ad415a62b485688ad0))) else (if page<47 then (if page<45 then 0x16a02d3c5a70b4d16982d2c5a50b4916902d1c5a30b4516882d0c5a10b4116802cfc59f0b3d16782cec59d0b3916702cdc59b0b3416662cc85988b30165e2cb85968b2c16562ca85948b28164e2c985928b2416462c885908b20163e2c7858e8b1c16362c6858c8b18162e2c5858a8b1416262c485888b10 else (if page<46 then 0x17202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b51 else 0x179e2f385e68bcc08d02f2c5e50bc917902f1c5e30bc517882f0c5e10bc117802efc5df0bbd17782eec5dd0bb917702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b91)) else (if page<49 then (if page<48 then 0x182230406078c0e181a30306058c0a181230206038c06180a30106018c0218022ff85fe8bfc17f62fe85fc8bf817ee2fd85fa8bf417e62fc85f88bf017de2fb85f68bec17d62fa85f48be817ce2f985f28be417c62f885f08be017be2f785ee8bdc17b62f685ec8bd817ae2f585ea8bd417a62f485e88bd0 else 0x18a231406278c4e189a31306258c4a189231206238c46188a31106218c421882310061f8c3e187a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12) else (if page<50 then 0xb2632446480c8f191c32346460c8b191432246440c87190c32146420c83190432046400c7f18fc31f463e0c7b18f431e463b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c52 else 0x19a233406678cce199a33306658cca199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb2196232c06578cae195a32b06558caa195232a06538ca6194a32906518ca11940327c64f0c9d1938326c38b8c9a1932326064b8c96192a32506498c92)))))) else (if page<77 then (if page<64 then (if page<57 then (if page<54 then (if page<52 then 0x1a2234406878d0e1a1a34306858d0a1a1234206838d061a0a34106818d021a02340067f8cfe19fa33f067d8cfa19f233e067b8cf619ea33d06798cf219e233c06778cee19da33b06758cea19d233a06738ce619ca33906718ce219c2338066f8cde19ba337066d8cda19b2336066b8cd619aa33502318775 else (if page<53 then 0x1aa435446a80d4f1a9c35346a60d4b1a9435246a40d471a8c35146a20d431a8435046a00d3f1a7c34f469e0d3b1a7434e469c0d371a6c34d469a0d331a6434c46980d2f1a5c34b46960d2b1a5434a46940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b1a34346068b8d161a2a34506898d12 else 0x1b20363c6c70d8d1b18362c6c50e381b1236206c38d861b0a36106c18d821b0236006bf8d7e1afa35f06bd8d7a1af235e06bb82d21aec35d46ba0d731ae435c46b80d6f1adc35b46b60d6b1ad435a46b40d671acc35946b20d631ac435846b00d5f1abc35746ae0d5b1ab435646ac0d571aac35546aa0d53)) else (if page<55 then 0x1b9237206e38e6c1b8c37146e20058009a0a9c279067e0b2e370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db91b7036dc6db0db51b6836cc6d90db11b6036bc6d70dad1b5836ac6d50da91b50369c6d30da51b48368c6d10da11b40367c6cf0d9d1b38366c6cd0d991b30365c6cb0d951b28364c6c90d91 else (if page<56 then 0x1c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bee37d86fa8eba00e637d06f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca else 0x1c9639287248e481c8e39187228e441c8639087208e401c7e38f871e8e3c009e010071b0e351c6838cc7190e311c6038bc7170e2d1c5838ac7150e291c50389c7130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e09))) else (if page<60 then (if page<58 then 0x1d1a3a307458e8a1d123a207438e861d0a3a107418e821d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e76029439d473a0e731ce439c47380e6f1cda39ac7350e691cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288e501c9e39387268e4c else (if page<59 then 0x1da23b407678ece1d9a3b307658eca1d923b207638ec61d8a3b107618ec21d823b0075f8ebe1d7a3af075c0eb71d6c3ad475a0eb31d643ac47580eaf1d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7422f8e9c092e3a6874c8e981d2e3a5874a0e931d243a447478e8e else 0x1e223c407878f0e1e1a3c307858f0a1e123c207838f061e0a3c107818f021e023c0077f8efe1dfa3bf077d8efa1df23be077b8ef61dea3bd07798ef21de23bc07778eee1dda3bb07758eea1dd23ba07738ee61dca3b907718ee21dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed61daa3b507698ed2)) else (if page<62 then (if page<61 then 0x1e9a3d3074a8f4a207249208be0f491e9057c07a38f461e8a3d107a18f421e823d0079f8f3e1e7a3cf079d8f3a1e723ce079b8f361e6a3cd07998f321e623cc07978f2e1e5a3cb07958f2a1e523ca07938f261e4a3c907918f221e423c8078f8f1e1e3a3c7078d8f1a1e323c6078b8f161e2a3c507898f12 else 0x1f1a3e307c58f8a1f123e207c38f861f0a3e107c18f821f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db07b58f6a1ed23da07b38f661eca3d907b18f621ec207347b00f5f1ebc03347ae8f5c1eb63d6871c8f581eae3d587aa8f531ea43d447a80f4f) else (if page<63 then 0x1f9a3f307e58fca1f923f207e38fc61f8a3f107e18fc21f823f007df8fbe1f7a3ef07dd8fba1f723ee07db8fb61f6a3ed07d98fb21f623ec07d78fae1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f921f223e407c78f8e else 0x201c4034806100b201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f40fe71fcc3f947f20fe31fc43f847f00fdf1fbc3f747ee0fdb1fb43f647ec0fd71fac3f547ea0fd31fa43f447e78fce)))) else (if page<70 then (if page<67 then (if page<65 then 0x209e4138826904c209641288249048208e41188229044208641088209040207e40f881e903c207640e881c1037206c40d481a1033206440c4818102f205c40b4816102b205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1017202c405480a101320244044808100f else (if page<66 then 0x21224240847908e211a4230845908a211242208439086210a421084190822102420083f907e20fa41f083d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac834906820ce4198832906420c64188830906020be417882e905c20b6416882c905820ae415882a905420a641488289050 else 0x21a2434086790ce21e0433486610cb2194432486410c7218c431486210c32184430486010bf217c42f485e10bb217442e485c10b7216c42d485a10b3216442c485810af215c42b485610ab215442a485410a7214c429485210a321444284850109f213c427484e109a2132426084b9096212a42508499092)) else (if page<68 then 0x22224440887910e221a4430885910a221244208839106220a441088191022202440087f90fe21fa43f087d90fa21f243e087b90f621ea43d087990f200c443c487790ee21da43b087590ea21d243a087390e621ca439087190e221c2438086f90de21ba437086d90da21b2436086b90d621aa435086990d2 else (if page<69 then 0x1362453c8a7114d2298452c8a511492290451c8a3114522882ffc8a191422282450089f913e227a44f089d913a227244e089b9136226a44d08999132226244c0897912e225a44b0895912a225244a08939126224a449089191222242448088f911e223a447088d911a2232446088b9116222a44508899112 else 0x231e46388c6918c231646288c49188230c46147341184230646088c0918022fe45f88be917b22f445e48bc117722ec45d48ba117322e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f22bc45748ae115b22b445648ac115722ac45548aa115322a445440d51150))) else (if page<73 then (if page<71 then 0x239e47388e691cc239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0233e46788ce919c233646688cc9198232e46588ca9194232646488c89190 else (if page<72 then 0x241e4838906920c241648289049208240e4818902920424064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e023be47788ee91dc23b647688ec91d823ae47588ea91d423a647488e891d0 else 0x24a24940927924e249a4930925924a2492491c92312452488490c9211241248048fc91f123d247848ec91c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228244e48989129224244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210)) else (if page<75 then (if page<74 then 0x25224a40947928e251a4a30945928a25124a209439286250a4a10941928225024a0093f927e24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e24da49b0935926a24d249a0933926624ca4990931926224c2498092f925e24ba497092d925a24b2496092b925624aa49509299252 else 0x25a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae255a4ab095592aa25524aa095392a6254a4a9095192a225424a8094f929e253a4a7094d929a25324a6094b9296252a4a509499292) else (if page<76 then 0x26224c40987930e261a4c30985930a26124c209839306260a4c10981930226024c0097f92fe25fa4bf097d92fa25f24be097b92f625ea4bd097992f225e24bc097792ee25da4bb097592ea25d24ba097392e625ca4b9097192e225c24b8096f92de25ba4b7096d92da25b24b6096b92d625aa4b5096992d2 else 0x26a24d409a7934e269a4d309a5934a26924d209a39346268a4d109a1934226824d0099f933e267a4cf099d933a26724ce099b9336266a4cd0999933226624cc0997932e265a4cb0995932a26524ca09939326264a4c90991932226424c8098f931e263a4c7098d931a26324c6098b9316262a4c509899312))))) else (if page<90 then (if page<83 then (if page<80 then (if page<78 then 0x27224e409c7938e271a4e309c5938a27124e209c39386270a4e109c1938227024e009bf937e26fa4df09bd937a26f24de09bb937626ea4dd09b9937226e24dc09b7936e26da4db09b5936a26d24da09b3936626ca4d909b1936226c24d809af935e26ba4d709ad935a26b24d609ab935626aa4d509a99352 else (if page<79 then 0x27a44f449e813cf279c4f349e613cb27944f249e413c7278c4f149e213c327844f049e013bf277c4ef49de13bb27744ee49dc13b7276a4ed09d993b227624ec09d793ae275a4eb09d593aa27524ea09d393a6274a4e909d193a227424e809cf939e273a4e709cd939a27324e609cb9396272a4e509c99392 else 0x28244ed8a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693eb27d44fa49f413e727cc4f949f213e327c44f849f013df27bc4f749ee13db27b44f649ec13d727ac4f549ea13d3)) else (if page<81 then 0x28a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a9413 else (if page<82 then 0x29265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a9454 else 0x29a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb0e5652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a9494))) else (if page<86 then (if page<84 then 0x2a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8295032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d3 else (if page<85 then 0x2aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b1515 else 0x2b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab1555)) else (if page<88 then (if page<87 then 0x2ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb1595 else 0x2c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff15fd2bf857ecafd15f92bf057dcafb15f52be8461caf995f22be257bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d5) else (if page<89 then 0x2cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b9616 else 0x2d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e11125974b2e165b2cb45964b2c1657)))) else (if page<96 then (if page<93 then (if page<91 then 0x2daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b9696 else (if page<92 then 0x2e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d6 else 0x2eaa5d50ba997522ea25d40ba788af2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c1717)) else (if page<94 then 0x2f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab9756 else (if page<95 then 0x2faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb9796 else 0x302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d6))) else (if page<99 then (if page<97 then 0x30aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816 else (if page<98 then 0x312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b9856 else 0x31aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896)) else (if page<101 then (if page<100 then 0x322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d6 else 0x32aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916) else (if page<102 then 0x332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab9956 else 0x6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 55, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6583) : wantedMask i=outRhs i := by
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
  · by_cases hh77 : i<4928
    · by_cases hh64 : i<4096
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
          · by_cases hh62 : i<3968
            · by_cases hh61 : i<3904
              · have h := outPg3840 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · have h := outPg3904 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
            · by_cases hh63 : i<4032
              · have h := outPg3968 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · have h := outPg4032 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
      · by_cases hh70 : i<4480
        · by_cases hh67 : i<4288
          · by_cases hh65 : i<4160
            · have h := outPg4096 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
            · by_cases hh66 : i<4224
              · have h := outPg4160 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := outPg4224 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
          · by_cases hh68 : i<4352
            · have h := outPg4288 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · by_cases hh69 : i<4416
              · have h := outPg4352 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := outPg4416 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
        · by_cases hh73 : i<4672
          · by_cases hh71 : i<4544
            · have h := outPg4480 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
            · by_cases hh72 : i<4608
              · have h := outPg4544 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
              · have h := outPg4608 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
          · by_cases hh75 : i<4800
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
              · have h := outPg4864 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
    · by_cases hh90 : i<5760
      · by_cases hh83 : i<5312
        · by_cases hh80 : i<5120
          · by_cases hh78 : i<4992
            · have h := outPg4928 ⟨i-4928,by omega⟩
              rw [show 4928+(i-4928)=i by omega] at h
              exact h
            · by_cases hh79 : i<5056
              · have h := outPg4992 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := outPg5056 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
          · by_cases hh81 : i<5184
            · have h := outPg5120 ⟨i-5120,by omega⟩
              rw [show 5120+(i-5120)=i by omega] at h
              exact h
            · by_cases hh82 : i<5248
              · have h := outPg5184 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · have h := outPg5248 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
        · by_cases hh86 : i<5504
          · by_cases hh84 : i<5376
            · have h := outPg5312 ⟨i-5312,by omega⟩
              rw [show 5312+(i-5312)=i by omega] at h
              exact h
            · by_cases hh85 : i<5440
              · have h := outPg5376 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := outPg5440 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
          · by_cases hh88 : i<5632
            · by_cases hh87 : i<5568
              · have h := outPg5504 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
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
      · by_cases hh96 : i<6144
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
        · by_cases hh99 : i<6336
          · by_cases hh97 : i<6208
            · have h := outPg6144 ⟨i-6144,by omega⟩
              rw [show 6144+(i-6144)=i by omega] at h
              exact h
            · by_cases hh98 : i<6272
              · have h := outPg6208 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := outPg6272 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
          · by_cases hh101 : i<6464
            · by_cases hh100 : i<6400
              · have h := outPg6336 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := outPg6400 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
            · by_cases hh102 : i<6528
              · have h := outPg6464 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := outPg6528 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6605, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700) j)) : ∀ i<6583, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
