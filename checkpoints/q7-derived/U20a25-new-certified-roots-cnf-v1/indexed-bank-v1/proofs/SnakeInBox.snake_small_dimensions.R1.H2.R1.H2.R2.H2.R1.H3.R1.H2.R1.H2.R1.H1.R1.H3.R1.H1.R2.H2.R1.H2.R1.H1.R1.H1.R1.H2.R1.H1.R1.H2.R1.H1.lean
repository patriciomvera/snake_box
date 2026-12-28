import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
    let pair : Nat × Nat := if page<103 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x378a010703bc042510030906025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f090102110803110e050c140b0d070302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010133ac101066040230ff6a01e00f10050408032d270e0c02018f1058080667060102b250302d1651060130ff02d11078061a4d070101e0100807040201f008040341050131ba1f200908703c070136bb0408250f2533070104b43284380c022806016e0c020424050103ad010503a9010503a038040321050130a303b357201d050101802d13031d181c070133d001801a030102e9019e2e31e1180809372024190b01314f1803010c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a050202d0110f11450503255b02021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,511) else (if page<2 then (0x32d35720030732d367104039050532d3774029040601bd01cf020d0210010e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12040701990f09030735b90210010707060301e007090b040401bd01d70713040501d709110a0441060201d7190b04033e060203d92fcc018d305001840c1108052d329c018d3001cf050a12010e11300c0236d7032404282506023484671040392f060301cf2109020420060301c11e11010e050304872f8603b240280504049d2ebc03ee100f071a0719090433df01f808110721060201c030020501af30110f031e060230a102bb01801f10410603318a018040200404318a01800206018802ff31a4020460411f1809032d02a530e62f100839600804019c2f8502bb018004062eea1b02bb166a40201018090201a50a2608020208070c0903070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d03150702019f182028040301c020180304048732904808053b070907090302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090201e01807030e050204872f8503b3231d1430070303c4041c19040330c0019f101107191008070a2f140318150c100202d231e008700e5a060330e002cb20510f07290703018732ff38019f09110e082109042f8501eb04400c307f0901030420100d0402e933b40c022c300f0a07020e0b041c0f11030d0f060332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0903050900,632) else (0x1872d02a52d32a8045c35080333fc6122030503c0042510040331863b040801991c0c070301c01b210309050301c11f180705030c070130ff02ca031c0809281810070e3b200b0e012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0133eb01df2011370e0e0808400a0201e01008073c05023801022020020218010230010310100202080102308601c01b21070188060333e5091728030185060333e50642030e7706033c01031c01030c01032f8502b301e11e08050301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b08320807150305070901060101318a018008391f1816070202a101a916320107100313090201b7180828040332c4018040270721060333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c0390610040301c12e09070f050201c0200f10030c06025b019d329b7c11180603019f21380305019f1829030601c020180708070507013c0102039d300c03240502328c08670303202002021c0102300103101002020c0102380103180103080802020404020132a77c046007095003050900,494))) else (if page<4 then (0x2f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050233fb300801c7040332df02d301870642050301af08093f040301e333c620205009112e080301cf210b0420050331c61b213807180818080332f003fc0e081913060301c0270a0e040332c701af0f030534ab0186020635aa07083a040401af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d08030418060236ff010806190504019d5b30e672020c2f180f0a100b0333b62f091728034620080502bb01af14030602bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af11200110050301c10107630d0e01061910010e090232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c41030401c01b21030401c0201c03040301e11c020432d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f060330e2366901d71009080f030d11081f0e341e1003028f2d33c60c0401a10604378a09200304180d04081d0b060301c11621030401c11f1807040301e118060303338d03d8380319010408080231881f1c04455729070c050a00,564) else (if page<5 then (0x2d5a33d118630b0809073a0a0336ef1001070729060301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb0188210704019f22020501b70a200304018e1130030533b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709040301e32d01f72f850494120507080201c0011622040301c0011f18040436e3380505120106070204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0237820c2c0202050236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050232fc0180610a054b060230871b028301804e12100146090201e10a0c083c050233d16122030333fc610310040433fe07020e040501a708020707020f070334b30186020635b20712010e050301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f08300c050900,591) else (0x30fc0190085808070321080101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c0c09030536da1104031c2506020c038408020b02151e13090236da28020636fa081904060e060230e0038c01020c091b130a0c1f0b012d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f181906034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c240402038c0441060e07060236da2503350403601f03060b0c21070332a55940241b091803180901039538040612030315080104872eea1c03a90188050233d010285006160438080231b8019f18030431e740300e0a1806030189018734c80206061711080332d458680f04033001cf12120c30060201e0130c032d05022008781f0403338450204709172807022e2d33af01803e061427080258575006130708111f090201f92f8503ea0921050301c10e12030301e302a42f8502d80192200a070301c0010e11040433c6112f0a0707031e08100609081b0204011e1202060a18191705022f8502b301b7092f050336d7071110012e06032d33fb01b73018050333ac097603020211070301c0011f010e0503039d050a31040436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041014050700,592)))) else (if page<9 then (if page<7 then (0x2f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050101b501b5019d2f8502f2413828080232a4200180410f0f050c08022fac6401a8183f18110e321808330c0131b87a060859050201f92f8503b3372a050201b43293441b1205022f33e21a10191106025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f04042f853f02fc26090504030c0903041806032d33a4028408384f010207180a04030c0903150706032d33b12801c80f09100b04190a02319360206711050231f32070082b050101805b150c030917070236da301d0328050103ad30ce3017100801a0070230a502f16011013e060232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c2006021f01402830050332f003a64107142406032f8502b30180030531b87a064017050301b72808180402348512080711050331b80180400116090f07022e33e77606041706042d33f901af05080410010e090401ef010801bd2001b608120807120e090230a402f1017930050302a301af3003043008018522040401da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050401c01f0811040302850804032d050403860d01020712060711080a0301850e130f120707070231a93001873a07010624080132aa6208060a062d1330090230ff02ca03041107060b03130a1f110f062d162312012d33f901df120e050301c01f19070321050700,638) else (if page<8 then (0x2db1b3d41040201b632fc2040180f13070202f63d380952050101b42d5a2f338c08403d06510a0102ba33bd145324050202a7319510085e16060233a3045d0a0c5006015b30fc02d2110e423e07032e2d30fc03b33806064f0801038131c108491f061b070233d1610f0c4b050133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d0202d231d8107e040332e002b1191f3008112d2209022d34aa04018301072107022d34b2042054111f070235a60b010705050336da0c09031c050235a9083860040333a34c030c1018060232fc0180610a05130602028e33d1019c02110502309001a81857112d13070301b52d33d004019405042d31d101f807113057070401e12d33f25a1c090603309001a818571107260b08090333d1220278040f060236de1d020536e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060102a7318510106627060236e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c06035b34d60702077e0a20080231865b20083d1b060231865b200838061a070231b83740490403318a0180083817050232b20608380801020c080201f92f8502b301804f050331bc02ec202049010721083c050b00,595) else (0x2e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020a03040506071110050306013b1630140101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101bd4101180402019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060101b1020e020d053c070202860332060705040291022e020805051c080230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050102b11f0830221c060201f831d1030c10080c0c101103240e660e0133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c1304032ef1029544201807030c0d1c0a0235a90838510f0502368f381f060a5c060132fc6b1040260503104021050f050233a3045d0a0557060102b33708610d1353070102b3433d4152050600,560))) else (if page<10 then (0x1b5019d31e17e3802010e08032d33f901b7280811060434b37e08320107071f080201c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05021001e10707090712070130010220200202100102380103180802021e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be11290705190b06010181060d00,381) else (if page<11 then (0x2ee91d02b2776226060234a6019d1a3a0404019f111001200e10070232f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c0709060435b2413a122f0507018a45181e051306055a03d50807050407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060202d231e0087e3426060201b6231820071806025a318e01e01f140c2101210d060b0710290f03019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b01018008170e0a510807010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b02019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f02080900,609) else (0x3488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060232d301a70821080711070230fe03d20f3a040330df039b2908110503019d31a9724e2e0a060330fe03d20f3204042d31d602a301c0040530a402a301be0230050402a301c0012f0805032d3294038d0742050401c03001070721060101c0300807031e0601028e32c637087e3b060332934030080c05022d33a95001a80711100f20090333ae297738040433ae29018827040401b70a2618040335ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e09035b34ab0801c0040433df01dd020601a7080623040501af300811040401c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c142106022eea1b02bb166a1f4110080235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a8100a0e050332d301a70a0e0a073011080900,568))))) else (if page<18 then (if page<15 then (if page<13 then (0x35901d04387f070218080336ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010131e008413d040234b208512d040202e90940121b62060103ad02040847050232a91d42030210100202180103080840030120023e03013808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d07010838020262010320180202300103101002023001031008080301400103200206030120100f077d050240010320040202020204030131b108473f0402201f0202300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486739080700,409) else (if page<14 then (0x1c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049201010180010160010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020003860d010202033030080131f3120e3e3a260601039f290204032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c02222030050401a040100807030c07040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e0602039b2907090805020187339f380186210811070336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050401c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0101e0130507052b06025b32f5107e3b050333ef0f071208071917080230a403e102380710060201c0012e030432f004b7020536ef380709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060133ef0f07120f191f070201f00807030213070a0800,449) else (0x1002020d0400018060100c03033e070133d1610f18040233d1611b0c0402027e6010020d0603018060100c03050302bd60120306028e01801f020a020109080232d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070101b45a30875601d1320e0f30050c100808252f0c24120134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c0309050202fd31d37e03040809111d110203180d01542b030608030904140901348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c0102070206020c0c00,539))) else (if page<16 then (0x2d30b51b01fd0180540c10014f0a0130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032002020d0400,419) else (if page<17 then (0x20a02290a0906023381100183030401c03f03020418060134e7030840301f1107017a06082513211710080130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100103020e020f0400,408) else (0x1c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e05022f8502bb019f241d17060233af01034001032008020201bd120e0a180503020602020401030201914d030a1202040809012eac03b337400907060101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193106045b01f72f8502cb031c0908202801770c012eef03aa081376050101cc2ec502c91807081809191c5b0b0130e202e7031c050403050f09182708060b5010012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060132f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e030202e9094d20040402e909521b23200602019e329f09681805023381107613040201c0300f030301c0350a0918100600,561)))) else (if page<21 then (if page<19 then (0x33fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a96707092005012f8501db3001c00f063b070202e933921b0a1707280622090301f00f05051e190602028e33a408285d11022108034330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e0602028e33a310780404028e33d457064205025b30a302d2081603176038090230861b02d801823018060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e010915090101bd330f03021306012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030132d5191f140c242c064b090232bb7010124e1f09013709022f8501eb0180601f0903062f090233946d13601f031529080202bc308702e70403090f05041721013415020b0b1e12022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050402d7101f0302041a1e080702a13220071701153a20100a0233fe070920040433fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e03010180610a050f300c110800,509) else (if page<20 then (0x3a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b0133ef0140410311270702038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b09022f8502a26977110f10070201e32d34c7071148060360019b042216210603328f201030061d020517070a024028170505180605080101be1d021c010207070201c02018070302140700368f01010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03011b03cc021c10053b07015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030101ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f020333980104329118370303019d2f8603ad022b40060220200202339867020330100202038b061237310f060233ae06126e0920110700,498) else (0x18040380601051c0701754b0d280901050108090232f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060132d42501b221070502018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e0101100101380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a53804060e10140700,436))) else (if page<23 then (if page<22 then (0x30a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a040340090773040301c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901a042018036071809011f01210d014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600601051c161000,431) else (0x28b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101b90720190602060101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f043030230a3038a02022505022eef03902303022eef02ea20200905022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f070133d6126e0301121b53030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060133d130042d163d060101e0180703023c0601019d31a9681810301f31080101e0180711040201e01f020501f80703020c30060101d8081f060a2006022eea01ce7c4450012c1a29090133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a307700502019d329118106705022eac03a31027040303a310081f40050210081f3010050230a303a211081f310f1908012f85028b43250b370e083f0306080c0230fa5f202009050630b765202003183f0a07180a01018a31d502d238019910180700,528)) else (if page<24 then (0x8023e030101ff030e13040220010308043c030101f80106121e05023385403e0a180502348101042f33d4019a03032001030810020230a102d84318081f190f0802020e0202040c30030133d010413d232f060130a17201e8093f2246070201ff061220040234c2087803030851271f040234b3770f131628060132be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f0402400102082002012f8602b2018040010e111f080134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a64838060301b70a020401b709011618050210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f850104432eac048a03032eef03bb4f030320200202201808030132d65710461338060201c1010501c0010e08210502338c03f301160404318a018d330f080a17070202be2e32cb437a160602308702ef371020263b0703019d5a2eac028b01c03f06042f85028b01c0013e111007022f8602a3101c018b1d2b090709016001980703152a0603348801b7072318050201804f260a051306190800,494) else (0x403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c020434d43503091805012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d77908070907410801028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d4516e030333e767020432f5304f1f040335bf010434e8010433a567070140050120023e190400,400)))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then (0x1e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e100501028e339c0f09072005230d2102400d0d01318e01e1031c050f040d0c1008111c13300c10012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f030501806f10060338060230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c031b0600,462) else (if page<27 then (0x2f861902b1490710040b080331d0251a0a170708070330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f04012ef202d303130a031308165208120c0101c03f020501fe0105040810060134ae03100f04013087018601e1030c15100b2101070825450e0230b502e7030c10051b210107081a0b1233081001039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b040304390601200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db018003012ef102d92018077d06012ef102d50438070503308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e301c0700,536) else (0x28a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f050401c1023c030433cd450f0a1312380a080335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e090701308501f601f1182711070504200a000180010132e102cc01850e4c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d231f080135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d319101804048080603060e1309180710011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c324260a691e0700,520))) else (if page<29 then (0x1eb01e01f060b050203d92f8502b21b021c601f0909030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f09010707020180601f0309053007010180601f03060b06020180601f060b01022d080101b543319742021c1f1108032d33e9601f030e07290801018901b532ac4808304e31080232ac01804708302106010180400b34031e0601019d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f060202bf019c31d43c4f3009070232ac01804708350503432fe001dd4f0a271a150a073f050c030180403f0302040602019d31910180404503180701318a01800e290a20060234eb3f0808317f0603018041023c040334881b023c5f200a0702018040013e040433b301ff212136103007040180411e2005050301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a11090103f031bf3c4749050232e102c90801884105025a33a23c2522050330e60180063d0419060235af3c4738110502019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f300905037302018b062d050434b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040810200800,592) else (if page<30 then (0x180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c06020432880408030331ef061a0a170703064f090231d0251a0a1707080a080332b80908460402404002022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b30204329c06020402043703032eef03bb020432880105020c0204328c082f0303202020030102b1261909080503019d309101c03f07030770080234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070132e601800f0838111f0901370a010180601f03020c30200800,406) else (0x4002022504002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e0702358230305d3b050301af12020501b70a300707050235aa1237010605060101c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080102d0182a067805012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f060102f310020d0207086d08016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef03900204038b052b0303328a01042eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11806052d1111273f0c010180023e0301018001032004020202023c0301018001032008020202060202040438210400,457)))) else (if page<34 then (if page<32 then (0x32a96e0c030301c0300f0302042807000180010103f05002011001020801020240020106020601051c2107012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a0818080706020b01030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601373e02493e0504018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380802013c0102380802020404250300,348) else (if page<33 then (0x329007090917050231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717120602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e0301028e32f10c10050f0c56080230a302da40030333ad070946040233c6010332a93d02022e338f20030331de01af110f220e2607021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080130a302da4071040232911868030201b430a103950d0c045907022e70329f205118060131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030233b209710303370920510612060107051c170a1707080a500f0b0133ad0704057b050230c702b30130070a7a070233b80104329b0e7203023384101a2512510e070131fe01c828010e090315160a080b0132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050232ff0105713290020532d13010018304037132a97a03033381102063040333c66e0c0204280600,516) else (0x30ce018f100216093107022d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030334ab010433de4f070908050130e203e70708410502028e32f44708402e060301f708063b040233ac285d030533fd06030731050230a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a1040130a102da400302018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010230a302da30100905027132a3020430a3039d020433b4010532970c02040180050101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020333ad070920040231e03709091769280700,457))) else (if page<36 then (if page<35 then (0x2d35b0020331d90187020334dd01820203080802022e3584080186040333a75e020334d001045c018734ce030433f601045d34b1020533d701050377020401b633a54f0f040334b3010533cf087e030435aa0708030334d8010433fe010435b20187020435b1010534a901860107040301e334ce09030433a10291305602060140080110010308023e030110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207073107012d31d701d201f90621060235ba3047050913060234af020c640707020612090235a3070708040e060202bc32ee031c050102182809250b06022f0f01039a4812030235a3070f12012e060135e301032d35b8020310010308010301e334dd020434850104358c010533d70186020435b1010503970801200402021e0202041c020201b432ee1010771011070236d30c020233ae4f061b0720060101e334d7060103021c1f080130e203ee080729050233d41f18030302e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a06101820080232f52c04480c13070e140f290b00,439) else (0x338a010432c901044532c70878082e060031bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818020231d50478081205142008011b01d12c047c5010010f040a0109190e01400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001012e2d34b103035c018733d7030301e333cf080187040202be32f408285f050235b2721d030235d3010334b3771040290500,407)) else (if page<37 then (0x30e101a857060a20060201ff030607110f060201f7080622040302e833f60810180811070132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0101f730e1019f0838110f092e090231c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f05040180430c300404048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080202ba339c081720050507070d040726340e0235aa080801b0040335ad023c7f04034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c2e0600,521) else (0x4004020202020c03011001ec030a03340b070131fb186e030232933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030133ad0203050e09181d34090202bd32ee031c051b03020517350b290d0234a220204838050301f9328f030204010e03150908201f0a0631100031f3120e7804015a32de2f0204133807032c339c1f080d0b0a1e09253b0b0101f00f030204380601019c31900180471805020720203e0a050201ff06030731050132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04025b2d33f82b027c0f07042d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f090712060235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f030535ab027c020d09060435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070132c402e71f05010e0c210a0f0e0e0c0301f00f0622040231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f11300600,564))))) else (if page<44 then (if page<41 then (if page<39 then (0x452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010333ae01042eac038b183704022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c0301308702e73f210709253a080110080202020602020404380301019d2f8603bb1f162a060102d231da35050517480702018901b432ee031c051b21350b08270c0110200202021e0202041c0202081820030101ea01807f0603081f0701028e33ac0f20210f05210a151b0b01039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac350505174817100801038b18181f310f0601018001034001030e161a020e050132c402e71f050417051c01342d0d0c010180040c310400,482) else (if page<40 then (0x31b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703670e01af11300106080e130a03019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0133b8010371329b4b350401018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490b0a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b0132c304082f3e02090701712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d0309320700,517) else (0x3e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a0601370b0004b1010133b601023388010232cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c7007016701c03e01060b010a65090132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f51506010f060231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f06016b01f50a0e03010f0c54090102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b06022f5801a60f08200a07070901180c0201c03b03011c050301c03f1105020414070201a33f0707101251360800,542))) else (if page<42 then (0x32d67a062d04032837202009180f0613090234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d0701339d01021c03020202080f0901370f060b0f1a120101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e1514040334a5018518030401fe01110d0a1606023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083808370400,554) else (if page<43 then (0x18202048040533d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301ff03110d0f05022e348401800870100612010e110b0101ff03020c0720060201fb041111160906015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501019e31e02907070927530801029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030135ab0f09180f09010710270e340c0134b30f0840040434b3171030191633070132f102047818050235ad020183030335aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070135aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b072106022d35a406081921370700,518) else (0x2d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050101b432ca02022013060133ac01043381067a030232fb40710302019d309101c0490710055b080231e03709180851063a08000180010171329b0e2f040202f033101f4005013c010108100202020e30030108200202021e20030101fc030c1014140601329b0e67030202f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060101f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050235a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0404018831bd1b02ce2c083818080702100c0234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e0220080131b80180080633050201e332cf01807b04080713080235aa20204811050301f807050c040335802d0183030501fb04080911050201f9020421040334a240480f12011f380800,495)))) else (if page<47 then (if page<45 then (0x1fe01020f130c113e080031ae01c03e0101820501018001015a32910410400501380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0309092f050101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff040e0f040201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a0101fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338701803a0400,497) else (if page<46 then (0x33ae1810085005015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf019001cf290711090201e80306081007030e4809012f30a25d3004018c3f090817080a0c021f031d0a07100111070902019d31d1180e200a07091809031f05020a0f070a10010e090b0302cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012b01012ed44302b348282021070133d01107060317071a02033b0b0233c93f111003043907020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d050135aa0838470404018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff0504081005021301850e0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d070106080a09061a060101fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe010905130f113e0800,582) else (0x33ef070f1004032c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a050301ff0503190f050203d930d90180030531a831080199040301f90611110e050201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411101703020c07024302a40304053306042f852702b3102009060301020b0109180f0306090301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f851a02b13f09270602019d3091180e01b20e110807110a032e338f0818040230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f0603101850400a00,536))) else (if page<49 then (if page<48 then (0x2023c030132e1038b3e08040202060202040438030131d240330233050134a50477030333d0180605150a36070335b2050c101d030c110713100b02020e0202040c0202080802025b2d33e0450183030507022d35aa0302033006012f33ff0184067203030e08022f33ff018a7503010d2b080135b2047515040235af01830e2a040135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a06012e33fb08100659110610090234d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101ff05030911050201a00f02070a050235ad0184010b1007060234b3010601e332cf018602770f120116090132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c06012d32ab335301ff0513095710250b0c0133d851019304180502019e32a929061f050333cd7c0707181108410800,531) else (0x180103080802022d328402a7080642570703180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c0411050131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a9372907070927490801140d021518101246080101b534a50477040201e333cf086f4005015b34b60864023e060135b2185f043c410600,370)) else (if page<50 then (0x5030613080706012001031002020236890d50060d05090106090120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b322e0402338c080204339301402130050102db16014021062a07015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b072807091906013393014039090f06011c184815150e060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800103200103100404030110100202100e02470400,434) else (0x3d931e101870302019d31d9503f04025b01b333c6221d050235d301032d35a8020331e17710030235db01032d35b0020334dd0182020334bd02730303368237020308010301e33398360108050201e333d70186030333f60f020333cf06027e040435aa010533d50277030532fd284f0708050333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060101f801061111050201f80712060a050220010308020e03013680361c0d040120010308040c03012e32b008426d14150810070809011c0a0d0b11011b02cc02018c04031b02d1018903031b03cc020c200502081802021b02d1019903031b03cc021c040310100202100103080808490400,388))))))) else (if page<77 then (if page<64 then (if page<57 then (if page<54 then (if page<52 then (0x181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090c0303017d080102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201f1030c15080403050c300a022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330903090c0309020a0304051407180a0d023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d1030218038666030230b71b02ea10572e060130e21b02fa4026050230cb5d045901c90505050404030502010504030e381c140233c90f1002030c030c36120e1f0c0132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b0400018001012d01e233e71058050330a302a3018f10100e22490800,560) else (if page<53 then (0x1e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b09350340080101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030120010310010304400202083840030101e0100b04033e3b070101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d0901200103040808030131d501e0100f410116200802600103041c020210100202700103100103040c040301018060031c03060907022001031002024d0400181b02cc0201b14c0600,434) else (0x1008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030333cd025b030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d718100302035107005a338e070168061b070101f00f030204050201af50020401f00f060318050101e36607180818090f0a090433d010081c0d0e06010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101c801f90e01090601090807380b0101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141404e0900,361))) else (if page<55 then (0x80102042002011e010130ed02bf0907110f11370e160a011010020135aa1030560a0c0601180102338d11650303215502035a32ee033c0a070709072e0a0333a00c1040280e060317115f060e050233cb0c573804031c0408030135af01910f070401060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f30180030130ff02ca030b0108080908031d1712330e01038d04030c15050104030b0103120601039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a3103e060701359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0233f403041807020b1102030a1023240e0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b01040397010403930104180402621805030804020a040333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c510400,414) else (if page<56 then (0x1b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c9107821050131d902ca030c0808070a031d1003052d130f012d5b34a22068040b12080101f807030e10050101ff0305090709060102d22f8502b33f115d060302bd32d637050c0f291f0e0b080b01442eab01eb01804808100f1003060b012f2ec1047c040232f3710b071d0458070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d10410401070104411f02022eef02b33d43081722070106022003011c0101411f0f130401080103021010030118074137040235ad7e06030501fe0105010b0d0a07011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050134cc1c04075605000180550200,435) else (0x180010104021e0301040802020206180301181b02d1018d040204100202020e100301602002022d01f931e1280305090b0803041c0403011c03eb0202018001032001032eea1b03cc051902025d080035af7c06030301fc03030e1005011f7602021f205603022101041d7c15030235af018b060f040135af01042d01042101041d01910a055c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104012eef02ea40103605017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c020121050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d838421808590600,363)))) else (if page<60 then (if page<58 then (0x1e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070230f61f0502020f0f0a10050a0b0208090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a010f0907090308130a10160a021f050408190e09070f2a0a011f0302043807030e2809010711070903050711180903180705040807190709190a021f0908010e0a181808021a02b10612070302040f20100b035b33ca2304120c18071209021f0302041a1e0106030f0a0201a001901f090f19100f0a09021f050c010e0a170111070a025b319702c80e113806041f05020208160a10050a0901270d0134c20103135a020231ba1f0504083f070426090135ab0d12090803111c241c0a0130fc02d31868040233950161030201885b33ed01035e060235c109373118050134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060130ff02ca1f09082010270e0b0a0135a90f314908050333de09680602060a0701045a1c030435ca6e080402046007000180010102041c030104041803010210020208081003016020025f040001fe0105040810060135ad0188020301fe01090b0d5e0600,590) else (if page<59 then (0x2008020202060202040478030120100202020e0202040c02020808700301023e0202043c0202083802021030400301030b010907150b050c0703090409092610012d018834a5047720060102021c030135ab027b0804020206020204041803012801020712160302020e0202040c0202080810030133843c0c030c110709030c260b02048931e1043d15050232f3018b020330e101a84f08060a060108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f020602ca03041805050501ff030204040401e01f06030805030199010d110508060431e901e0011e09040430080231e901e0011e050c0729080203110b0903050c24080201e31c0903050f06031404060b0708210702030319090305141c080206070a070504081818090202cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d600a00,466) else (0x6021003010c010133d90180020234a90878080905010801020e020803010401010e010208080202060267030001e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c610400,350))) else (if page<62 then (if page<61 then (0x1f92fa002b00f100908030c061b0b0332c401a701df20050c10270e090102ea0810510d050135ca0240290b050135aa08186d040202bc32f6110702030202013c270b0235af7d0b09040108010135ea044408040201ff0903060401040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231e82020030331d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd0203018934b102032d358b0204018934af0204018833d502018004023591010435b110400303359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a07000180010101e32b33a408285f0601019d31d93003032e01e033ac28203f060101e32b339c0817200a07070c0c07031e0e0132fa2b4f0302019e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b57030201e32b33a4304f05030808080301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf0187030334ab0186020435aa070107016906006f2ee50202592ee3018068040001b733d4018c03010180670200,453) else (0x32cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030135ab027b030332ad18039a4b080502020602020404087104002d34e102025b01032d34df02025b010334b301025b34b1020201e333d70180030101e333ce1079040132eb0e122049080601018934b17e030233d70a0272040233ce09074037050231ff01d808100305074101150a0233cf0878030301b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04003694010135e301013481010133d30101019d32e6020132d0010134a704018d03010188010135aa200472040133d010205e040134a220205604017132a3020330a30104432eac039d030333b40c0241040102bc2e31d0784705037131e04020260501308702e71f0504171809020509250c0133e3010232c620020133e8010204b431f01b030110010103db31ef0205048831c202085e0e6b0700,424)) else (if page<63 then (0x1b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e333ce18070161060101e333e60701035e060130fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e0802319702b0260202021c070234a3030309190b110440090134a60a031817090c3408012d34ba0203018934af094031050133c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a06720500,438) else (0x2d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f05043813137a0a00,473))))) else (if page<70 then (if page<67 then (if page<65 then (0x1a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca0418070202021a1a090502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f0908100f070302ca4603071001030b0803308d02d70a2004060287010901ff010901e70109018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f38070504180805090902580801d8080305080304082c0d0c030a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e1221080606027901c02e0208071f070302c9102f09070f0603018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f008060141050102ca030c090711031d2a09012eef039d0226040101c0300807040201c038060121050102cb26190908101a070102b41c251f17050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c110807090f0b01860800,535) else (if page<66 then (0x1e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e70205020902040803550401d20a0410040403410a0231a701e0100b04033e07025f010a019907070a100f11300802010e09010f08071908035b34a1030903090c0c07050a0a280d0231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c00206018801b60a3004050199072120040531c40108019d30a901c02e020807070301f10703042105020804030d090204251c09020a3505050707090117090202c910111e040402c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac07180238050401c0013703042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c028070907110101870900,493) else (0x2d02e303180404038907030e0a030b070201b60d040f0a1006040e0a07050a0a0709050a0a0201b709013e0403510291100f30050301af121f030431d0281703070717070302ac210137040402d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f070307110604100f3803051220060106050301d70a1a030402ca3f0a170304060302d90804200c04060402ca460307110505019401c0042c010303070302b81f021e040602b423020b131a050208031a1f05010805021001d010080a0706032e070a020389020305170304030509020c030c11100309030a090138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041c140c0309040f070302d9083007080505070104010131e801e10f2116020f0703019f29110804042d31f202b8030e2a060107071f0b0202e7030b011005040b0c2101150c0202c9100f11080710070333c907210f1101170708030a0711070d01031803040f0b027901e702080e050401b60a2e02080718070307090f1907090f07080222070818090f0304080201f807070a0725041803040d02030d0102b30806015e05023e010220200201870400,532))) else (if page<68 then (0x1b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f01090602050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401b7180821040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090102be0117020f05030401ec0405030338070201e019060533050207050309010f020d191f0a0202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c0013703042f8502d911180405081c0c1907050301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030401913f0a0306070731030705060406070709050307121f0703060f070201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c040407190805030c150f04071507080c11100604018d01d603070907030c0a01870a00,525) else (if page<69 then (0x2c9070829040432a101df19030432a101c03008040401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030301c0010e29040302b4190f052405036001980711072906040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c938020502b3013903061001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b718260a04040711010f1a07051c0f01870a00,425) else (0x804030d0b04110f08024f01b0220e12050301b728080a040302b1070831040402b8081021090e060233c907110e11050402bd100206110e0208071906032001c018070514060301c02b0d0303030c0907050f110c080331a402a50106050c30070401c0032d030401a80705020a020e2008042d32fb01df0305338701d002052e2d32f901c01f050501c31c110304030c09030920040808032d32f901df030531c401b60a1f04050a0e020807120604070402a5030801c107073a04057501a9172a0601070708022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b7092a0402080106031f0e0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c050302af2d11010907060201ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c16080101c020020501d7091e010513060101a31d020502a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c14040302e71f050c07082807022d32fb01c03807101201870800,501)))) else (if page<73 then (if page<71 then (0x37040c04080703020c090101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e07080201980401980c03101904060207090f03040201881100018419d40201018419d3020101e0070903080442070110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060107110709010818070202a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b060302c81003050720060201b531d101ff110718060401f709190f0818060232ae01c30807110f2201870800,535) else (if page<72 then (0x2b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d070201e3028d432ec70830025e019f300a041b02d1120703021329080331d501b3019f4104042f8501a201b007182206042f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e0208071118090301bf1001b010200f06041001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b133070a070510090201c020180705050201c0201f030401e0180703020c01880700,561) else (0x2c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102cf031d031b0115070102bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c927180403080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b000201f72f8502d32f0502080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c0301083802022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f10040508040309040305070802328101e010080102044101880900,439))) else (if page<75 then (if page<74 then (0x105041802011d33080130010124010122010102021b030201030830150a01019f1e2a030301bd0327180402019f1e301204020214020132ad01bb0b15240502019f1c25030301bb0520030332ad01bb0b1a1f0502019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c719100f040234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e0202333007012701ff07031502190205032d0b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202b1070831090e060202bb37020402e3070908040202be1e02040705021a0f050407240c030402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c08071f080102e30e03021d050107062a1907031c018a0800,462) else (0x1001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101e103111020050401c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101bb0c1424040301c01b2103040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc020170040140010101020715061d33018b0800,391)) else (if page<76 then (0x1c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030102e23e020220200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e2003050183019f0d1e1321060401c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d0101c0031d030d0f0602141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e0301200838018d0400,408) else (0x31fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c0301400103019d31f62a0303100103019d329709080402071101061819060331c401c02e020807060202060202040418030131ef0103433196400302103002022f85038a02032020020220010310101003012f8502e31003050719100f090140010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f0702101802022f8502f3270810050201fb04030d040240010320010301c0201908040202060202040103019f302d03040301ae0201db120f0104070202ed060a030308060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060130873602c910100b05081007090b0101c0201f090801900600,443)))))) else (if page<90 then (if page<83 then (if page<80 then (if page<78 then (0x2c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad130903080435070102bc010602b9010602b4010602b1010602ad18040311300601030903190308040d28090102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d329007092001910600,407) else (if page<79 then (0x240020110300201380820030140010308041c030103c0010240010308101003012020020233b501032018080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301ef1107041e050401b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c010238080202040401950300,394) else (0x8043c03012f8502cb07110705040837090101f807030528050220010308010333ef010401b53393020402af180110040202b00304071a0f0602020e020204010302b00721030402bc0f0904030c060202af010602a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e020110010232812001c007110719070301a701c106110709171107100a0101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030131d708100702031b1f080201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d0401050e080a0201c0201f03020401980700200102084001970300,466))) else (if page<81 then (0x2af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c020111300601029e241a06041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120043c01990400,390) else (if page<82 then (0x400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020101f90309020c0c042908021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b05011030019b0300,436) else (0x1b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f03020408300701308802e701020b011003020c0f210c010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f05040811019f0800,435)))) else (if page<86 then (if page<84 then (0x38010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c0310701060501a40700,393) else (if page<85 then (0x2ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817020f20090102a8090309040402bc080403211b06012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e04030f04029d070718060431d101f807110e0220070202b007071107041e070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007090805015001a8070a07013707022e308d02c91f04032e32cc1804020b06030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e0201a70400,430) else (0x100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060102b007071107042d070134e301032d34b8020333e0010310010334b1010402be09202001a90500,405))) else (if page<88 then (if page<87 then (0x40020e030102020c03010201fc01020403053302010a0b01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020105040503060a0e0802060809010f0820070101f00f03061b0502030309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010309030903090c0c1409010503050410080f07020c09070c080503030c091305030c110801030c0903090c140702340c01f0030b01101103110c01b00c000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101f00f0306182301ad0700,458) else (0x31d101f80711040402b007070a0e02210701080103022002021010020201f80705130a20060102130a061d050101fb04030e27050201ff05011b1d050202041805011a060232ab01ff070a0709060301e404180504050302b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a060332822301fe01020b0110140c03070c0101c1030408090c200702210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca020310301001b10400,432)) else (if page<89 then (0x220020201fc03110b0620060102f520080e040131cd01ff04180605150608013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101f9060a1719050201ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c05022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d0502042501f8030601e1010601c10702055b31cf01f80106110e0703019907070a07070220080101f807050c11050202b007070a10011f070102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b110701328801c10106030513200601b80a00060240030101f80304030e310601080103021030030102a4021303022501f8030411042d070132ab01f807070a10060201f906051309050202b007110e022101b70700,507) else (0x101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101ff04081014050201fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c19060102a1030b010b050b0218090132c201e101020b0105040c0c140b0101fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f8503900201020240030104202001bb0400,473))))) else (if page<96 then (if page<93 then (if page<91 then (0x1e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208182001c10400,318) else (if page<92 then (0x2a10318090403080701041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020234a7010433d001045b33ce1f030302b70718030333e8010402ab11070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c01c80700,341) else (0x601011c010218080202040402010201d5020002b0010502a504031110050133ca1e020302a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e030133e8040709040120010304080801cd0400,319))) else (if page<94 then (0x2100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f806010e13050101f806011110050133cc1c04070401040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040801d50400,374) else (if page<95 then (0x20802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020202b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030103901001df0300,312) else (0x1fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c01ef0400,296)))) else (if page<99 then (if page<97 then (0x1be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe029b0200,280) else (if page<98 then (0x1a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c102c70200,278) else (0x197010101940101018f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab02e90200,280))) else (if page<101 then (if page<100 then (0x6f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c038d0200,268) else (0x5701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017303b10200,217)) else (if page<102 then (0x1e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd0200,216) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702003504ca02002f01012701012301011b048102003101012d01012901012501012103ff0200,246)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6583 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6583, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨142,0x1a6f0ff03fc1fa0f607883bc1d00e106f03701b20d006082000f206b03081780a0020,45,0x40a24f00238a03125101725db0b20800031d6597c12e0c3932f265f8aba1520181a4d0c4de03fd1a865930ad0159e2e325e6c77303761e6a33307a98f5118285fe8c2f99b6335e3d38cd399a2333e2b9c5b59656⟩,
⟨142,0x1a6f0ff03fc1fa0f607883a01c20dc06c83501a00c104001e40d606102f0140098020,24,0x19b2645cad0100e32c4658ccb08c0d2ed85c68b2e977a011c662460a0b6b1e9c669cb2b173833445c2867e999f⟩,
⟨142,0x3fc1f00e106801ac0ba055,52,0x2f365c68b26196432f46608cc0008e2950591cb850fa11e3233f456d8adf1a1635c03c30fbd1c6a3a90a5397381ea238fc6e00db01b5436e460a189f336c66bc7a70ae716d659586db8db51ee636d07ac0ed91dcc3be47a90fb7334e6688ccf8db8⟩,
⟨3289,0x3380fb06e02f016c0ae056028012807f03580fc06c01c,11,0x1a24cc8136011c650e047f09da123c2dac47208f8⟩,
⟨5703,0x1a9d11487f03981ca0e2067031810007e83ec1d80e407083701a80d006702f01760ac050025012004c,9,0xcef2d224a88b770cf926c058f8a1c0cfd⟩,
⟨6583,0x2210cf03f81f60f107083041740b705882b80d601e,13,0x6c724f25da846a92521f862c0458a88f8123c3d08cba1574⟩,
⟨5703,0xd4e88841fc0fd07b03c41c80e106e03501a00ce06082c415c0a605002400d604c01f80d803c01c,28,0x2c8e641ccdb98ea3210286466c95742cac3f9ccd78b61317c6384c8b192632565c14aec9630271c59f0cbd170a19fa3d38cd399a2⟩,
⟨3516,0x353a22107f03f41ec0f107403901c20dc06803381820ae05302800f206b02a813007e01c,21,0x19141b785264b2393492c6059f0cbd0dc01e9c595853106ee18282daccd799a733442d84b850cfd⟩,
⟨3903,0x35921fc0db03f41ec0f107203841b80d4068033819a0c105c02b81580a605001fc0f206b02600fc06c01c,29,0x1691322e5b4c79f8cf931ca638cc7118e011c658f866c88fe13b428649c715d92cf85c1448f0f5116d63d38cd3965616c25c2847208f8⟩,
⟨6583,0x43a1b60ce03d81ea0dc05e02e015c0ac05302800fe06b01f80d803c01c,17,0x14230d121b1ccc808e32824336447f09da14324e38aec891e16d62d8447208f8⟩,
⟨6584,0x1bd705d82cc15c0ac05401ac0ba05501e00e006c005,8,0x101005d847f01702ba6276047c091e⟩,
⟨6585,0x37ae21d0db03e81ec0be05e02ec1700ae05602a014c06b02e815407803801b0078038005,11,0x508c34486c73320238c47f1412143266e047c091e⟩,
⟨6586,0x6b2446219e07883841b80d006683041740b105701fc0f206b02600fc06c01e,15,0x1b1c93c8cd811aa276892b0b01162a24785b58f4e334e2390aba08f8⟩,
⟨3516,0x7c03bc1c80e106801ac0ba055,88,0x22941b1c7a088e32e6423f8b1f943814323fe0cdc99b824fc66e8cbc997e1e7e55d0a900c0b2b646588c8298e71b78000012e0c3907fa350cb8b959c2a125e5047c091e06ec333071f8dc030be3d38b2b0db50ddc3e8456d8f1915b02b9c6d50db9313e35c03520b6116682d3471a8bfd1e843cd47f398b3336c5c2867e8d0b1d482890531008e335e3edc60a0db716d63d487b98db41eb03b64cd399a2333e36e07730ef9⟩,
⟨6584,0x3e01ca0e106801ac0ba055,80,0x2592358c8818bdd0d8e6640a1c08e3337223f8a7d8a04337000887fc127e337463dcc8498eb32f265f8aba158f2a40302c9a1964c2b405e7047c091e1c7e5fe87a716561b6a3dcc6da0f581db23b9877c8f520ddc3e8456d8f1915b02b9c6d50db9313e35c03520cfd1a163a905b08b34169a38d45120a6218282ff47db8f421e6a3f9c04718b3336c66bccd399a2333e36e05b58db7⟩,
⟨142,0x1f00e106801ac0ba055,69,0xff8140849f866c99ba2ae8563ca4c938e2c605764b3e170532f46450c72990931d66588cb3171a1b7866e0b850b6119fa2d3468586a41e323e8471a8ea415b02b6c5120bfd0ddc29887f3808e1b6a3dcc6da165615ce3d487db8f351e843d6071f8daa1b7230505b58ed91dcc3be4c4f98b3336c66bc7a719a73344667c6dc0db7⟩,
⟨3289,0x7883b81c20d003581840ba055,19,0x6590cbe171a2ce85c2867e8d0b17942dac6d48f4e1b6e5ecc7ac008e334e6688ccf8db8⟩,
⟨3508,0x69bc3fa0f907403841b80d0060828012006b03001600aa030,35,0x1b1406d01c308761da46a18c73003c523cb8a16d92818395874995f5329c65bccbe997b1ea63d44bf697fa336c66bc7a719a73344667c7df0a242bc23a9060a0b6b⟩,
⟨3509,0x4602000f907403841b80d0050027812006b030016003c005,9,0x12381d2250300e18f450d8a1b1c7a98b6b⟩,
⟨3516,0x375624a08003e41d00e106e03601a00b805001d00d6060,5,0xfe71e723a187480f51⟩,
⟨3509,0xd3783e41e20e106e036c1a00c806082c413006b030016003c005,28,0xd682a5c7a2994f33203a4c0e1948f1b6a5fe8cdb19af1e9c5ecc7ac19a73344667c5168a241d4830504de1343180c30345b59520⟩,
⟨2711,0x7883841a00b103581800ba055,50,0x7f00b362c7803c421d8a9710123d1436606ef332036d40e1801e2e965b64a060e561b7836d0484158f180c4d0c4de08f8123c66447a98e3f1b5436e4bfd19b6335e3d387df162b2f663d6004719a73344667c6dc0a241d4830506db8b6b⟩,
⟨3508,0x6eac3f01c008003e41d00e106082f016e0b005001d00d6037,6,0x79c97d31fce2a84a4b162b⟩,
⟨3289,0x7883b81c20d005e01ac0ba055,50,0x7f006a52ce815f8085808d08765164a3d932b0f4a36d0639801e2db25030afa997a32de6450cb1196332cc56cc54b8a2d2bc228907520cd906ec3d44cc88f531b5436e460a0b6b2ff466d8cd78f4e1b6e5ecc7ac008e334e6688ccf8db8⟩,
⟨1429,0x6a744ce0f107403841780b005081ac0ba055,33,0x117510563f8007886a50d3c15f82ca859c011a06e021d801228b251ec99593dc0f4a0dd8cc88f531c7e36a8bfd19b6335e3d38cd399a21b6e28b45120b6b⟩,
⟨3508,0x23010007e83e41e20ef07403701820bc05b82c0140098035816006e005,17,0x15852cfa3d34cbd01b3160265b8a4095982bce2a84a4c95ea2fa62c545b5962b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1429,0x7883841a00bc03581800ba055,37,0x1609292c57c4b0417381fce3ce46da001e2db250306de05952bc2289054b8ea41c7e37006d50db918282dacbfd19b6335e3d38b158db72f663d6004719a73344667c6dc0cd9⟩,
⟨1429,0x3c41c20d005e01ac0ba055,71,0x1ad006c8c051a862ba8232108f33205c64afb05ac0b38070c72080992a4030349a189bc1f4231cc00f15b22c503af8a5c97592db25030cb2196f1f5a65f0cbd997e2ce85c2867e8bf01a162f286b80e341c701e18762059519b20dd8cc88f531c7e36a46d50c1416d65fe8c1099b6335e3d387df162b1b6e5ecc7ac008e334e6688ccf8db8⟩,
⟨1429,0x1e20e106801ac0ba055,43,0xc501558c730afc5b64a0606a515d01d906de0fe017942cc4a2f0c082cac2cf42ca97b306ec3cd07a10f5833223d4c71f8da91b5414886dc8c1416d65fe8cdb19af1e9c669ccd1199f1b7058ac0470db7⟩,
⟨1716,0xd3783e41d00e106e03401820a003a01c40d6060,34,0xcb7994c2c0e3a4c7d08e4816a22d3451f8fe717f257d8ba58e561b783cd47a118b31e9c3ef8b158fe01e6c62b0cdb19af334e6688ccf8a242bc23a9060a0b6b⟩,
⟨241,0x3a01c20d003581800ba055,53,0x18fd22ce65b4cb9082b1ff23f9c37b198d01e23d145fb8995166e05b021d81b314fc00486048c0628f64cac9ee07a50d6828b4af08a241d483d4c71f8daa18282dacbfd183a2c5636dcbe98fe01e6c3dbc2ca98ac336c36e4cd799a73344667c6dc008e⟩,
⟨1716,0x34de0ff07e83e41d00e106e030416e0b005001c40d6050,6,0xa510d682be257d8cd1199f⟩,
⟨386,0x6b2449410007e83e41d00e106c834019a0ba05802000e206b03080f8050005,7,0x60810297592db266d8cd799a7⟩,
⟨241,0x1d00e106801ac0ba055,53,0x14a82c3e0608b9c0fe7169a00484c2099210da25c44de0cfd0870258068586a4099a3ab86b80e341c701e180788f351e843d44cc88f531c7e37006d50c1416d65fe8c4918b31e9c58ac0470db71fc03cd87b78595315866d86dc99af334e6688ccf8db8⟩,
⟨142,0xe106801ac0ba055,36,0x28183a402d701c43320056c0f6801d1ae031cc6b316e61e3203c47f00f361ede16540470f4e31586248bfd19b6335e669ccd1199f1b703d4471f8daa1b7230506db8b6b⟩,
⟨241,0x1b7ed9183e41d2070,2,0x7b797b3⟩,
⟨347,0x353814807c83841b20d103581a00aa044,11,0x16b81a68c722d9250301bb0f561b0866407aa199f⟩,
⟨386,0x6a70290118070834413006b03401600aa044,13,0xc7226980d345ee85ae06ec3d585b58d841e8c66407aa199f⟩,
⟨1429,0xf907903a41b00b7054828013208a,2,0xaac9235⟩,
⟨1429,0xdeb899c1f20e907083441820a003581600aa044,34,0x18a830618e44d3023200f0105816540c1198e0044056ccc80f461e883d50ccf99a2334e03c46b3189230966084bfd03761eac3d447ac0b6b1b083c6451215e1⟩,
⟨2711,0x6ea81f20e906081ac0a0037,23,0xd64416181d333e6238cd10c751acc669cb738fa71ed866bc1bb0f511eae6690cd0999d1eac2dac7df0f19⟩,
⟨1429,0x4ce0f907483841a20c103581600aa044,16,0x3344669c0c100f127b835982ca989230965fe8cdb0a9714483d606c20f19⟩,
⟨3289,0x36460f907483040d6050,7,0x62486b319b601e266bc7ac0f19⟩,
⟨1429,0x1f20e907081ac0ba055,37,0x30430960c48cdb0464038e6638011199018e43d107aa13522dfa5b14ccf8cfc19a46688cd38cd91a163a902ca8f1906ec3d447ab999d1eac36a86178c141b6e2dac6c2008e⟩,
⟨3508,0x6eaf3440f9070836014009903581840ba055,11,0x65c8b10868617e01a9071c0b6b2c565a006db8595⟩,
⟨3509,0xd4e099c29012807c83a01c20d8068830414009903581a00b0044,20,0x62a0c18639134c08c803c041611202bc228901bb0f5616d636100110f44331c66407aa199f⟩,
⟨3512,0xdebeb201f20e103581a00ba055,34,0xb7e8f6a19f836d06858ea41b6a35980ad818203886248c2598212ff43ce0cd219a1333a3d586d50c2f182836dc5b58d84011c1654cc80f5400443d10ccf99a2⟩,
⟨1167,0xdeb6b201f20e103581840ba055,41,0x2ce0624123c34304641eda31c8cb913522dfa5b14b3c8cfc0d123f7c75a8d0b0d4836c875c878606ec66c076d0ef91dcc6684cce8f5616d60238b1596801b6e1654cc719901ea8667ccd119b6⟩,
⟨3516,0xdd56a702300e1068830413006b03401600aa044,16,0x1acc62407b6984926b006085ee99a1333a3d585b58d841e8c66407aa199f⟩,
⟨3516,0x6eab5380e1068830413006b03401600aa044,20,0x2d9631c87b5034d1acc6120c4797f71b7816b879c037633486684cce8f561b0866407aa199f⟩,
⟨5639,0x1a9c13385201f20e8070834419c0c104c81ac0d005e02c015809e044,22,0x1830315046a30e4c1f9859303636d41bb0ef91e6a33306c20026004420b08900f4428184f70af0999f⟩,
⟨3512,0x6b201f20e103581a00ba055,50,0x9ac0f6a08c83598078189030406124c2516071a845c38724082c1d28448091c140c27b836f0af08a241d48123ccdb0db8331c0088cc80f461e883d50ccf99a21e706690cd0999d1eac38fc6d48daa185e30505b58d84011c5a006db8595⟩,
⟨347,0x6a701f20e103581a00ba055,23,0x36d075219901b6a4f707aa015b0304667c6d50c2f182836dc5b5808e0b2a5fe8c10984b336c66bccd38db8⟩,
⟨347,0x1f20e103581a00ba055,24,0x1ea831cccc800b3331c0ef00e7002102b65bf4b658f6f1acc6248c2599b6335e669c6dc0daa185e36dc6c2008e⟩,
⟨386,0xd4ee9bc1f20f107081ac0ba055,39,0x5c02b18751053a0aac2d60a2d27ac57845120fe01d4802c00408d0c0d0e07e40b183bc19fa073801096fd2d9666447a98daa0a4430bc60a0db716d6361004717fa336c66bccd399a2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨505,0x6a773a397707c83841980c803581740aa005,42,0xb805630ea20a7409b0a2d0b58578451213d61d481a1c058008103f2058c1de19911ea636c06d50522185e30506db8b6b1b080238bfd0f451fc03cd87b78182315866d86dc99af334e66886398f54⟩,
⟨3509,0x7c83c81c20c105b82a413208a,5,0x152b246a50309ee1680⟩,
⟨505,0x353b9d1cbb83e41c20c803581740aa005,37,0x9460e981d9009b05ac1b6a57845120ea4040a4d480fc882b112831cc79c0f341ea266447a98db0182836dc5b58d84011c056cbfd1892336c66bc7a28f6f03043d50cd399a2⟩,
⟨355,0x1a9dce8e5dc1f20e103581740aa005,49,0x17321e745da89480e942cfc10e0ca7197a0d0e02a41ef8d0b31ca65c4cb70163077833f4b0616792d8a5b640fc8f5133223d4c71f8dc0185e3610047162b2d001654b2b0db72fa63f8079b0f6f03043d50c5619b61b7266bccd399a2⟩,
⟨505,0x4601fa0f907403841a20c104501ac0aa004,9,0x1e2d925030b3c99711fee008860a0b6b⟩,
⟨3512,0x1ac9ce883f41f20e106c834418208703881ac050005,27,0x20108aa8b01155858f0af08a242ab865f8752020e1d7235a0ba594b2162a23e048f0f5118282dac6c216801ea85958be9882b⟩,
⟨355,0x6a773a20f907081ac0ba055,69,0x12522c8256747f394f817ee5810bca115f189e2584abf96462bc20a68261010b06243a90b3f167d08c80814cbd122932e065b8cb699722cf236e0415889418e63fe40fd198d02c607e4b2b0fe01e6c3dbc0c10f451ea80dd879a0f351c7e36a86dc8c2f18282dac6c2008e2d0036dc2ca815b2ff4612cc4918ac336c66bccd399a2⟩,
⟨386,0xd6489283c010007083701b00d405001c40d6060,16,0x169a28fc5fb8fe72e7039205120e941d483cd47a10b6b316666d8cd799a7⟩,
⟨505,0x1a9d07083200e206b03081740aa005,9,0x135219fa0814685808e336c66bccd399a2⟩,
⟨3512,0xd6483f41f20e106e03601a80c105001c40d6060,7,0x57d00c116802bc23a9060a0b6b⟩,
⟨502,0x6a741f20e103581740aa005,43,0x1883a6008112c00ef05fc93522eb207d8ba5940c1b7028b4af08a241d4807e47f00f361ede07e80e701c41c7e37006d50db9185e30506db8b6b1b080238bfd1892315866d8cd799a733446638cc80163⟩,
⟨505,0x24a08c03e41c20d906881ac0aa004,3,0x78b64940c⟩,
⟨355,0x353a0f907081ac0ba055,35,0xd0c9ee0db80d481a2480499722cf207e4b2b0fe01e6c3dbc010802203ec66400b198ac2ff466d8cd799a733440dd871f8dc01b5414886dc8c141b6e2dac0470595⟩,
⟨502,0x34dc10007c830417c0b705002440d6028,8,0x219a200441608f8123c3d44cce0f44⟩,
⟨505,0x6a702300f9070834418209803581a40b0014,37,0xf6a336c22500a201f629021d3036395e1144801881590ea40628026463913582698179c5ee85ae1e700dd8cd219a1333a3d5860a16801e8c66400e200221e883d50ccf8b6b⟩,
⟨3512,0xdd56df35380e106882a0122069,3,0x3c589ac134c⟩,
⟨3516,0x4001f20f207403601920b805b8280132087,3,0x418883e912d⟩,
⟨3898,0xdeb04601f20e106c01ac0ba055,40,0x2dfa02f878b0c721b7811906dc017610584480af08ea4091e669ccd299af336c3d44cd0999d1eac3050b1596800b2a6638cc801c400443d107aa199f16d607e40b1815b011c36dc2910daa⟩,
⟨4301,0x66881b80d806082e0140099045004401a005,5,0x1380245a1a2405600a7⟩,
⟨3898,0x8c03e41c20d805b81ac0ba055,45,0xcfc0d40669c3448f6f215c4d489ac0464219a00c044a031502ec31c84160dbc22400dd87a8999d1eac38fc6178c142c565a002ca8f46331c66400e200221e883d50ccf8b6b03f2058c0ad808e1b6e14886d50f3a⟩,
⟨3508,0x4601f20e106c01ac0ba055,31,0x33f0b7e99a71ed466bc7570db41a163a90af08f3a03f2071079c19a4334266747ab0daa0a4430506db8b6b011c056ccc80f5400443d10ccf8163⟩,
⟨3898,0x1baad4e03e41d00e106c03441820b704c81ac0d2014,26,0x5f16fd08c805d878b0c721b7020b06de112027b83d44b15968000443d10cc719901ea8667ccd299a1333a3d58cd399af⟩,
⟨4384,0x197608c83c41c20d103c01ac0d2005,20,0x8c8041062e13582dfa3df47730ef91e683330cce8f5630a65fd4c3f97f7334e66bccdb17fa⟩,
⟨5639,0x1bd611085f81c20df06a01c40d6037,14,0x5a68a3f17ee3f9872417371e6a3d087a899b01db43be47730b6b⟩,
⟨1167,0x1f20e106c01ac0ba055,62,0x14480a709840c40344846828b21e9474a160732dc57d0b3c8fdf1e6c3db489005ae1e7457845120ea4091e669ccd797ea314e62b4cdb17f72fea5fd0bfd0db406ec66c076d0ef91dcc6684cce8f561c7e37002910db918282dac6c2008e1f7c5a006db859502b600887a2198e33203d50ccf8163⟩,
⟨347,0xf907081ac0ba055,53,0x1972154245a0be99656041c07b07ef8cb51e6c3db4c5399b62bc2289089017f52ff43a9063901f91d7252c8b64940c091e663801119901e883d50ccf816302b61654b40162b1f7c3d44cd80eda1df23b98cd0999d1eac36a82910db9182836dc5b5808e⟩,
⟨355,0xdd503e01e00c803a01ac0b0050,9,0xc7f1eda31d47db0f5733486684cce8f56⟩,
⟨1167,0x375610007083701900c105001e40e807103581800b0050,17,0x96e2be231cc5310c7f12be2890af08ea418282dacc4916561fc03cd8c5619b6⟩,
⟨1167,0x6eac1c20d903881ac0ba055,52,0x87c12d46db05ae026a1d904160961004422504d08f461e886670639199f33446640cd38ed41f6e123c7f00f361acc23e048f0ee61df23cd079a8f561c7e36a86dc8d8402b65b24b8e94b2144857847520eb9011c30506db8b6b2ff46248c5619b6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1429,0x3c01c20d904c81ac0ba055,47,0x41021f09491b6c4410a0288f8123c3cd066615e11d483050c2c199c105806380110f44304266d84d08eb92e3a52c85f78f661e706684cce8b6b1b6e38fc6390f56333e6688cd38f6f091e058cb64815b1b0802386dc8daa⟩,
⟨1167,0x1e00e106c81ac0ba055,56,0x470643cb5c1099276a078c5ee93c703661654c9f820e22be2f70416018e004c0088cc809a11e8c3d107aa0c72333e6688cd38bef1ede3d9824798212ff466d80b18f38334266747ab0e3f1b8036a86dc8d8402b65b24b8e94b2144857847520eb9011c30506db8b6b⟩,
⟨1429,0x6f5f4dc100078830417c0b705002400f206b02c0140092044,20,0x2228200c4160895060c0c482320bdd331c66407a30f441ea8667047c091e06ec2dacbfd184b⟩,
⟨3508,0xdeb84001fe0f107083441820bc05c02dc1400790358160092044,33,0x18fa22ce6444c8794961ff254807a2882b33203c64035198e08c602cc04081ce02160ef067e8d430042667c2ca998f33223d4c6c217102dfa4d60c2595f1⟩,
⟨3898,0x3c41c20d106401ac090044,8,0x331c0738cc800211ea831c86398f56⟩,
⟨4384,0x6eac2000f107083441820b805b82800f206b02c0124088037,6,0x6da165614c42fbc5b599b6⟩,
⟨5639,0x6eac2000f807883841a20c105c02dc14006b02c0124088037,22,0x1101041e881190ccf998e33446640cd38ed41f6e4480c2c19b61dcc3be479a0ccc333a3d58b7e9358⟩,
⟨1167,0xe106c81ac0ba055,59,0x36d85ee880310585fd80bb1854017c0410232198e004466407ef8f461e883d50cce0d0c333e33f0cd10cc1334e3ed8cd796071e744d60b7e848f2bc2289074a8ea41d7252c8b8e96c911f0247879a0ccc33603b6877c8ee633486684cce8f561b5414886178c141b6e2dac047015b⟩,
⟨3510,0xdeb04001e20cc06082dc14009003581740aa049,38,0x6db0bdd100620b0bfb017630a802f80820464331c0088cc80fdf1e8c3d107aa199c1a18667c67e19a2334e66bccdb08f8123c3cd0666199d1eac66c076d0ef91dcc2dac6d50522⟩,
⟨5639,0x6f5f7540e106881e40d6049,3,0x669c66099af⟩,
⟨1429,0x78838416e0a003c81ac0ba055,33,0x59516c2667c5a68cfd1fce342c6da0fbd1c6a3a90b2b0a2417de4480b0398b31b6c578c79a8f421b5430506db8b6b1b085c8cb7e93581e745b2c0470c2f⟩,
⟨2176,0x9981e20e103c81ac0ba055,48,0x1d6845805ee97932ff41a248b699b633205958cd795202aaa54c87a30f441ea82f00cd3882c333e33f04400cfd1a161a907de8ea41e703d44cce8f561c7e36c06d50db9182836dc0ad97232dfa4d6079d16cb011c30bc5738b6b⟩,
⟨30,0x24a08c03c41c20d104f02600d605802a811006e020,7,0x738ccf816c14fe00787a996cb⟩,
⟨30,0x1e20e103c81ac0ba055,35,0x2a40078438076a1a8067e19a7335e614ccdb17f52ff40078a2c947b27b81e942ca95e11448220079a0ccc333a3d58cc88f531b5430bc60a0db716d63610b7e808e⟩,
⟨30,0xf107081ac0ba055,31,0x880820f4408c8667ccc719a230b06640cd399b61da83edc7c1001e1e744d60b7e96cb1e703b9877c8f34199866747ab19b11eae30bc047015b⟩,
⟨31,0x5c01f00f007083440d6004,8,0x3e3edc7b799a73344667c7a20022⟩,
⟨462,0xdd5e9bc1c20b004501e40d605d02a8120050005,20,0x24883a5441580b41a1666401de0cfd331c5b140fd0c73333e3d446178c141b6e2dac6c2008e⟩,
⟨180,0x6f5f5920e103c81ac0ba055,45,0xb4077833f4639191226a44d30c7d846420a866385ee1532332025d07aa01ce0888111426109bc1e3222f063f895f1acc3dbccd799a7162a3d586d50db9185e30506db8b6b1b08123cbfd001f312400780ad808e⟩,
⟨462,0x1a9c0b803841a207903a01c40d6058,13,0x134c08c831c82610c7f12be3d585b58d84331c66407aa199f⟩,
⟨1429,0x6f5c1c207903581740aa010,63,0x1af08670bdc056420b021f10ae031c578404083df0d12268475203b50d40342c67e0c7226a44d3023208f8123c3cd06660e3f0a4430bc60a0d8430426160573999c1e880710bfd001f02b66638cc80f54333e3dbcb408bef1ed40738cd100b4312402386dc8daa33486684cce8f561e7000785b58db7⟩,
⟨2176,0x1bd7d6409282000f007083701b00d105e02e00f2070035816009204400a0044018005,49,0x40305061b1c249903b31b063f08f091601ed25918cbf101717b820b03e708951e32334801803061a4c0c4808203761e6833306c217ed309661607a20f4603882fbc7b519a4334266747ab0f380386138ccc80f54333e6688bfd0b6b⟩,
⟨180,0x37ae0e103c81ac0ba055,46,0x1da8cfc2d8a31c844010cd27d4070c27185952d0259585f78f6a039c0710cc80f461ea8667ccd100b41e703cd066619a4334266747ab0e3f1b5414886dc8c2f182836dc5b58d84091e5fe8c2c001f312400780ad808e⟩,
⟨1429,0x6f5f5919a207083701b00d106082800e206b02c0110022005,26,0x1da8cfc2d8a31c825a95e1219a3a5475201c3098413342718f34199866747ab0c1416d63610bfd185831243d18ccf99a2⟩,
⟨31,0x1bd707081ac0ba055,61,0x620ec842b851689612bc22890040868913423a901da86a01a1633f09a904640b2a3d10b40999f1fc06638cd10f3603886640cd38f661da83edc7c100b4003e62b0c4918582ff43ce07730ef91e683cd466619b11eae6684cce8f561c7e36a86dc8c2f182836dc5b58d84011c056c247801e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨30,0x7081ac0ba055,48,0x219a11901da81c403866638bfb18530044664074a988e311a3d187a20f541a160738ccf8cfc33445b149a619a702c63db47db19af336c007c00f048f02b636100470c141b6e30bc6dc8daa1e683330cd219a1333a3d585b58e3f⟩,
⟨31,0xd64053019806b0280110022005,7,0xed40548cfc1e683330cce8f56⟩,
⟨142,0xdd56a7029814807c03c01c20d10358160088011,15,0x40c6390f182d8a007c6c200221e88667c7b699a1333a3d58cd399af⟩,
⟨142,0x3755a9c07803841a207903581740b0011,60,0x46a30e40e80e161ba2358433f86810438662423d0481092a0a1014480b20118023875701c317e25facc2397f630a6629cc36183f2fc26164c48188e311a62304af84c21eda247877c8f341e6a3d086660f5133623d5ccd0999d1eac2dac00f0d841f7c66407aa002600443d10ccf84e3⟩,
⟨180,0x2e007903881ac0a0011,3,0x257c2610b6b⟩,
⟨347,0x1ac8d3703841a20c905802a414009904401ac02200f,17,0x105331f654f8c6c98d731a8444436384031a845b1c7a8999d1eac3d507a213e5⟩,
⟨355,0x1babd9169b83320fd070836019c0c4050027c13206b02e816c0a004f,28,0x22a83e84b988e41225c4b489f50c4f084459c461c83fc1c4a38587118f3519986684cce8f561ea8617ccdb11031e886364c7318d4⟩,
⟨355,0x1babd9169b83320fd070836019c0c4050027c13206b02e814009e049,21,0x178b1fce3a506a68e48187230ec63c0d8e02c63cd466619a1333a3d5871f801e30be66d8ca618d6⟩,
⟨462,0x3757b22d3703841b80d9068833413209603c81ac0b0049,20,0x1292268475216711bd8501475c971d334266747ab0bef03885fe8cdb00221e883d505b58cc2⟩,
⟨355,0x1babd9169b81c20d104f81e40d605d02c012408a011,37,0x977051a41f0249903b02c6073866916f803a0041058a8f34199866747ab0e3f1b0866385f797ed30b00710cd38c38011802c888181c32ff466d8cc80f5400443d102718b6b⟩,
⟨347,0xd6469b82200e106883241400990358114062011,14,0xad828312ee12404de0b1516d63610271808c0164008883e8f44⟩,
⟨355,0xdd5ec8b5380e1068827c0f206b02e816008a011,39,0x4ae89520f3e251c517875216710eda124824a828902b6644cc7098be31b0635488896c518e4058c7ab0e3f1b085fb40e1999009c60710bfd19b61ea82daccd3808c016400887a2199f⟩,
⟨355,0x6eaf645a9c07083440f206b02e816008a011,29,0x1d018e433480ad840305060a34363876e02c602c8046199d1eac3610cc717ed0386664027181c42ff466d80110f441ea8667c5b599a7⟩,
⟨142,0x1a9c07803841a207903581740b0011,64,0x22c03da480d16460d8e65f8b4096560806108880b967107f850147128e161c462f706c7082c1876313c44a8f1906020c181890d4218e45be0b62801f02c6669c7b780b40388070cc49185f30b0612cbfd0bef336c023879c03761e6a3330cd0999d1eac2dac71f801e1b083d18cc80f5400443d10ccf84e3⟩,
⟨355,0x6eac1c20dc06c030417c0a004f826412c08703c81ac0c0037,6,0x73014922d0229885f78b6b⟩,
⟨462,0xdd56c8b5380f807803841b40b704c81ac0d0050024811002200c,35,0x8e02110c4f31a80a1018110412fd6611c8af907c312062384160d67098412a87b68c021e683cd4cd0999d1eac2dac013002227be3d50661031206ec44107a2199f⟩,
⟨355,0x6eaf4dc26707083701b00c104c81e40d60600280044018008,18,0x3b7028902c6269caf896812fda29885f799b616d6138c9ef8f5414484410af08f44⟩,
⟨462,0x6c8b5380f007083441320790358174092011,48,0x18725be0c2c8cd2017c62300e80c1b02f204706b381ce1eda30080b190cd2bc23a546fd96711c4a38587118c9d192e0c481bb0f341e6a3330cd0999d1eac2dac71f8d841f7c3d18cc800221e8838306fd008e27be3d50ccf99a7⟩,
⟨1167,0x2e20ce03581800b2054028013c090018,10,0x61c8dce18901640c339859311c623079a8ccc⟩,
⟨355,0x3645a9c07803841a209903c81ac0ba011,40,0x2c637ecb3884950512056c046001f30b05fb4cdb0f6a0168123c0548d4219f85b1cb628c72039c669c79c19a4334266747ab0b6b1c7e00786c200221e8838306fd008e0c2c4f7c7aa199f⟩,
⟨462,0x36460f003c81ac0a0011,5,0x1892016866d87b799af⟩,
⟨1167,0x6b234dc0e106883240f20710358080022008,15,0x5fb0c48805f01681308cce8f5616d636100110f44331c66407aa04e3⟩,
⟨142,0xd4e03c01c20d103c81ac0ba011,51,0x25b814695f12d025fb45310bef336c3da8247945928bc1a24af08a240d4202a46fd967119f83894b628d8e18e418002fb83100b5c1dac0b199a7039c37e804704e31e700dd8cd219a1333a3d585b58e3f003c36100110f44331c66407aa199f⟩,
⟨106,0xdd5e9b81c20cc04c01e40d60500278134092010,41,0x6bc17b84338af0968107be20b021f0ea42ce20ed403502b202b42ef4c2c184b2ff42fbccdb08f8123c3cd06660ae716d666707a30464331c11a008d05f7062816b8cc80f5406ec07400110f44⟩,
⟨106,0xd646a701e00e1067033019009803c81ac0a0010,25,0x1847311c0c185db8f181eda01a80e80d4219f86684cce8b6b1f7c00887a205f7062816b8cc80f54333e0dd86390f56⟩,
⟨355,0x36460f003c81ac0a0049,6,0xc490bb7336c3dbccd78b6b⟩,
⟨1167,0x69b81c20cc05002640f2071035814009a049,41,0x128d245a4e009f286891c1820b005780b307be3f7c0cb83b517e2611cc0e9853314e66d8c47188d312432d05db8f341e8433307a899b11eae66c076d0ef91dcc2dac7a319901ea807400110f44⟩,
⟨106,0x6a701e00e106881e40d605d,52,0xb403ae49f50ea42ce23f14af0903231ac638894693800d1202bc1ef83b530b02fbccdb0f6a091e41d830b01d000d433f0cd381632e1a31c89aa1352269811a0232008e331c0088cc80f441ea8667c79c0f341e843330cd219a1333a3d585b58d84⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨142,0x1a9dd3703841a207903881ac0ba010,39,0x3cf875219121a1c63ec67e90e326a41190cc70468332025d07a20f54162a26f04b18f582cac59c431506601b3a00787a90fbe1e32359cc4919b6335e669ccd10bf516d63cd479a0d84⟩,
⟨106,0x1e00e106881e40d605d,47,0x491079f082b08703a5475219900d423438cc70cfd08c85b149a6044518e635a0047165610da26f0b388963312418a85fa99b60cc0388c0b181ce1ea43dbccd78d9d334e66880350fbe1e6a3d447ac19911ea62dac00f0d84⟩,
⟨142,0x334823107083601820b80480070030010,7,0x48cc2bd05ac0d0e10e023218e5⟩,
⟨142,0x1a9d070834419207803881ac0ba048,65,0x2110106100c054808e0ec805104b0886d18ae2088c3298802fcc57ccc1f984330885784512023500003a9012e06a11a1c0ff061c8d4319fa5b1cb62934c123c3b981bb0ef91e683cd46660f5133223d4c5b58de71c2c5d6471197ed30be3598c4919b6335e58ac66c96710c5419806ce801e1b083edccd399a2⟩,
⟨1167,0x1ac9d3709283c019807c83841b80d803881ac0a0011,28,0x37052488a10e9403043f9c07e8a2417ee2ba07520961099a13082718f341e6a2dacbfd1892336c66bc7a71671334e3d500110f44⟩,
⟨1429,0xd4ee9b81f20e106881c40d605d,46,0x9885a00ec81a2475209610d4234384ba082c19fa438c9a9046808c8123ccc7002233203d107aa0b151e683cd45b58e3f312466d8cd796262c303d44b0d8cd91b083d38cd397591c4658acb38862a0cc03674cd1001e⟩,
⟨2176,0x1a9d07c83841a209103881ac0ba049,52,0x245220ac7a299900d124a4cc7295f307be5958af083b51fc006087520c1c0d42343c6870c391a8633f49aa135226563cd079a8ccc1ea238fc70b185830be586c66c8f4e2eb2388cb1588941acc59c431506601b3a00786c21892336c66bccd399a2⟩,
⟨386,0xd4e89283c00f907803841b80d806883201400900358178092010,45,0x7721d0401589850c7c1a865c38ba18e9403045fe85168a2416d665c418a05ac1b6a3d14cc88f5306ec64dccb8152a10566640cc70464112835986c218922bc23a90102800a1ede66d8cd78f511e9c59c4cd399a2⟩,
⟨386,0x6a744941e007c83c01c20dc06c03441900900358178092010,36,0xace0a6ca3d87a503040c5008d05ac145a36d4af08a2410563d147521990040a6638005046406ec3d44cc88f5316d65fe844a0d662ce23610c4919b6335e3dbccd399a2⟩,
⟨2465,0x6a741c20d106082840e206b02f0124022005,29,0x8d18f8350c2bf16f8014e042ccc88f532ff42ba0145876412c2130879a0f3531243610189037616d65fb4cdb19af334e66889ee1459⟩,
⟨2465,0x1a9d07083441420710358174092011,35,0xa6c1e582580b38003c0000022134251649ee0e162ff42ba0145828f0ec8258479a0f35312459c431506601b3a00786c2031206ec13085b597ed336c66bccd399a2⟩,
⟨386,0x6a741e00e106883200d605d,66,0x20186c71a862010a49170e0d683a504d08b012c825940cbd165632dc3f9c7f0071d051e57845120bf717ec2cdc3b20ea412c20c4826684c20304220044a0c73162a23e048f03761e683cd45b58e3f1c2c5fb46b31892336c66bcb0d8cd91b083d38bac8e232c5659c431506601b3a00782ca8fb700d43dbccd399a2⟩,
⟨142,0x353a0f007083440d605d,7,0x23866101821ede669ccd1006a⟩,
⟨386,0xd64e9b83c019807c83841b007103581740a0011,6,0x712848f1b3a38fc00f0f54⟩,
⟨1167,0x1b23d3703841a20c903c01c40d605d,43,0x23000f805f0304124cc6c960c2c3e5790af08e962fa63f9c7f00bf717ec3fb44b084cd31246160bf699b62dcc3edccd78f341e6a3d44cce8f561b0800887a216c92d8a13085b5846426986638cc80f54⟩,
⟨1429,0xd3708c41d00e106c01ac022009,12,0x202e4f7c2d7082c06200c4419d03761e883d18cc80f54⟩,
⟨2176,0x3591a6e11884001fe0f907403841a20c905c01e00e206b,49,0xdbc27be16b815315e11d2c3f7c4410bf6104405e408e096112b2133400f989030fc614cbf597e92fd05fb402f85950926636479a0f351ea266747ab19b01db43be47730d8400443d1066116c92d8a13085b5846426986638cc80f54⟩,
⟨2176,0x1ac8d3704001fe0f907403841a20c905c01e00e206b,8,0x2f225eacb0e961132e422007a896c9⟩,
⟨2465,0x27e07c833017207a,5,0xfc52bc259c4af2162b⟩,
⟨3196,0xd3709f84cc0cc04801c40d605d,16,0x2ff262440e184cd1d5c3a906fd8fc51e842dac0110f4408c86638cc80f54⟩,
⟨3199,0x2220fe03881ac0a0030,13,0x96117ee62407f317eb2fda3cd079a99b01db43be47730b6b⟩,
⟨3510,0x6b232ec0fe07083441920c104081c40d6005,20,0x3e0230c2c005f1fcc1d905fb999d1eac66c076d0ef91dcc5b1463f84c216d611909a60d84⟩,
⟨3511,0x6c881fc08003881ac0ba054028013c06e030,20,0x1b1c385851c8b4d147e62b47f3188c3124258079a8f4233603b6877c8ee6334266747ab0b6b⟩,
⟨3510,0x6c8b3a00fe0708344192071035817406e005,29,0x8c00be007c24a98582ce23f986db0bf71b6e31fccd80eda1df23b9800f0d842d8a13085b5846426986638cc80d42334e5b1ccce8f56⟩,
⟨2176,0x3591a6e07f83e41c20d106481e00e206b,25,0x1892336c2564b738f1911005e284d08f341e6a3d08cd0999d1eac3610b62970d2d8e13085b5846426986638cc80f54⟩,
⟨1167,0xd3703841a20c903c01c40d605d,38,0xb388764092a017c0460961003e6248c2c17ed336c3e084400db6144831f0cd3848f09843ce079a0f35333a3d58cd88f5716d636100110f442d8a11909a6198e33203d50b8696c7⟩,
⟨2176,0x33a010007f83841b80d8048021c082021,13,0xe602924521088196710edc1e8024904950f4a1190cc71990⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨3196,0xda86b234dc11007f83e41c20dc06883240d6008,27,0x3b54bd19059249442004bb89bc00be2200bc50b151dcc3be47a899a4334266747ab0b6b1e8c00887a2198e33203d509a616c9⟩,
⟨3510,0x1bab07c83d40fe06b,3,0x3ce4be98f9f⟩,
⟨347,0x69b81f20f407803841a20c903801ac0a8031,40,0x3f038947f4815b2ce25e24a5a96801fda49287b4097713782c547a88f5716d63d18b6497ed003e6160cdb0f6a33486684cce8f561e705b14232134c331c66407aa19a71ede00887a20d84⟩,
⟨95,0x1e00e106883240d605d,51,0x5830b4006862ce211e83d004950f4a017c0ad8db61fce31f0046001f30b05fb4cd399b613423dcc7b78f6a1ecc123cb8684642d8e5b14b64934c1e703d087a88f5833486684cce8f5616d638fc00f0d8400d400887a2198e33203d50ccf808e⟩,
⟨347,0x1babce804001c20dc06c02400d6021,18,0x74a0b52329e1d4c3b206861d2a59c43b7047a0f40124824a87a516d61190cc71990⟩,
⟨1167,0xdd5ec8b3a010007f03e41c20d8068824011406b02e8124060005,44,0x1c2c39046c7056f1bf6031014d85e717ba16b8866962b2ce2514c3380689014e02b4363828d01b4056c6a116f802080c4823203761e683330cd0999d1eac2dac71f801e1b086638cc819a72fda5fe8c2c19b6⟩,
⟨3196,0x37afb22d3704001f20ce060828013009103581740a805002480c0028008,34,0x6208c3900d0025070b01f61b1c52040a786c72bc228901598ea40132179c2d703761e6a3330cd099901ea800887a217fa3042617c6a119a7333a3d5860a0b6b⟩,
⟨3196,0x1bd7d9169b82000f906c03381820b8050027412208c03581740a805002480c0028008,6,0x916928e270031f071f8f46⟩,
⟨1167,0x1babd9169b82000fe07c83841b00d10358174092030,41,0x6d80db428906c706701f8a3894b388c7c0d1202bc056808107be0ed44d081d02e1a33f09aa1352265a123c79a0f351e843330cd0999d1eac2dac00f0d841e8c66407aa00221e88669cc2c19b6⟩,
⟨3516,0x3757b22ce809f84960fe06601ac0a801c,13,0x6d80db428906c706701f8a389479a8f42334266747ab0b6b⟩,
⟨3516,0xdd5ec8b3a00e106882440fe06b02e8124062005,31,0x36386a68e16169a26104ca96711b7802bc1da81d01a845c3467e135426a43cd079a8f4219986684cce8f5616d600786c219a730b062cccdb0fe8⟩,
⟨1167,0x4001f20f407803841b00d103f81c00d605d,55,0x15bc6fd8e411c4a38586c7029b0bce17d02d70bdc0a4841f08f3116022e448f0c7e99722c4254cc7b4031212ee056c2320dbc1378123c7f40b1506ec3d445b58e3f003c3d180110f44331c66407aa199f18e4017c0470f6f2ff466d87b519a4334266747ab0f38⟩,
⟨3564,0x34dc10007c83c01c20da06c030417c0a004801c00d6031,16,0x293245d8b0d16261ed025dc4de0b151e703d44cd0999d1eac2dac7a2162b⟩,
⟨3564,0x24a08003fc1f20f007083601a209003801ac0ba05b,52,0x17ba37ec8668488051a37b0a42147b29241b1c20183fc1c2c388c79a8b6b1b083d18bf697fa30be056c71f831206ec3508b7c010408c86638cc80f5430b066d87b519a433423ce06660f3400443d10ccf8c7200be0238cd38f6f333a3d58b159671⟩,
⟨3564,0x12504001fe0f907803841b00d104801c00d605d,48,0x512269c86693df1d4816b863c00c41b1c37b0b1596711e6a2dac00f0d841e8c5fb4bfd185f02b638fc18903762df00410232198e33203d50c2c19b61ed46690cd08f3819983cd0cce80221e88667c639005f1eac0238cd38f6f⟩,
⟨3564,0x4001fe0f907803841b00d104801c00d605d,47,0x6530c6b0e941c9044cc9ef8c392e6807dc61d8de61c283638bb78e251d8637b06a116f80208119079a0f35199838fc00f0d8400443d10cc719901ea8667c639005f011c669c7b7985830be66d87b519a4334266747ab0f38⟩,
⟨3764,0x36459d0125853819c06b02a014009201c,13,0xc3918761b8c6c706701c4a3cd466619a11a84669ccce8f56⟩,
⟨3898,0x37ae0e106882440d60570278124010005,12,0x1872373861d807e1e6a3330cce8f561b08612cc2f9354⟩,
⟨3196,0x2000ff07c83c01c20d806881c00d605d,54,0xaf8896e2bc228907f00ea41a1e34386c70f3a28bc31f0b388eb40d1202bc056808107be0ed44d081d01a845c3467e135426a44cb46f60f341e84333071f801e1b0866407aa00221e88667c639005f011c669c7b7985830be66d87b519a4334266747ab0f38⟩,
⟨1167,0x10007c83c01c20d806881c00d605d,10,0x2478db61fce31f07b50f3833486684cce8f56⟩,
⟨3196,0x3757a6e08003f81f20d803881ac0a0049,30,0xcb818fb2c42421823215331e32264826109bc1058359c4b001971b6c2fdcc4918211fce66d879a0f351ea22dac7a300221e886638cc80f54⟩,
⟨3510,0xdd569b82000f907a036017009103c01c40d6031,17,0x18fd32e44218b108fa712e826484de0b151ea26690cd0999d1eac2dac7a20f46⟩,
⟨505,0x6a702000fe07c83d01c20d8068824410007803881ac0ba049,39,0x7e40568eae016659c41da8ea41bf63f14c2397f630a62890c47188d1b6e25846db09a103a03508b868cfc26a84d4879a0f351e843330cce8f56003c00887a219a7335e31f0ccf8d84⟩,
⟨505,0x353810007f03e41e80e106c034419008003c01c40d605d,53,0xeae03863a906fd8670014e289006d028b1b6e124c6a118d92df065c808216212fec614ca998fa7311c62344160c7f12c212a8261031208c807e41bb0f341e6a33307a899a4334266745b5801e00443d10cc719901ea8669ccd78c7c18e43d58ccf8d84⟩,
⟨3510,0x17107e01d00e206b,9,0xf36314e3f7cc46989233603b6877c8ee6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨3511,0x1a9c08003f81f20e106c034419007f03c01c40d605d,64,0x315e15282a98a39187628fc71a8dfb1f4216b86a1176f1b2a279caf09757238441489aa16262c2c54accb9107708c811a08ab123c1e3225d026109bc1ace25806db17432fa64e38a748f9f2c6007e45fb8b151e683cd47a899a1333a2dac00f0f441e8c6638cc80f543354669ccd78c7c18e43d58ccf8d84⟩,
⟨3564,0x1fc0f907a81f80e206b,10,0x7ec8f362fa63e7cc560fe633603b6877c8ee6⟩,
⟨4073,0xd6467404621e00a704602000e807083701b00d1054824411408703581a40c0049,17,0xc411872078c72410171a843a5083b9354265a3cd4666199d1eac36100111914⟩,
⟨505,0xd4e04001fc0f907083601a20c803c01c40d605d,69,0x29717ba59c491994530d8e3ad03448403014e3508147828b2df0124c082031208c83fa4ca718d912b265c4cb9098917d458840fc8dec2a663e9c41601973124617cc2c18212ff45fb47f30db7334e66bc63e03761e683cd46660f5133603b6877c8ee633486684cce8b6b1c7e00786c20f4600443d10cc719901ea8667c6390f56⟩,
⟨217,0x19d007f83841be0ce035814009e0490180080022005,4,0xd8e0364a490e48⟩,
⟨663,0xce8038414209f03881ac0ac0540248080022005,14,0xbf3828b1b10029c71286892ce2514ca3d8f3816d666401890376⟩,
⟨3196,0x3380d6050027812408c030010007c022005,7,0x61641fb97e70806036879a8ccc⟩,
⟨663,0xce8038419c0a103881ac0d205902a014009e0490180080022005,8,0xbe80a5c3638c7c188216b89ef9990⟩,
⟨3196,0x32ec119048022810207102e81500920410180080010005,11,0x19fc053871605165fa8c3617f72fea2fa85fb0464⟩,
⟨3511,0x34dc11808003fc1f20e807083701b00a904801ac0c0058,17,0x161822465da480b8e9417b807100e18b6b1e8c66407aa00221e88587ca998f51⟩,
⟨3564,0xd3704001fe0f9070837c1b00ce04801c40d606902e8140092030,22,0xc10d422c300364bb4999d1eac0088b0f9533105822507a88f1908c86638cc808801e883d5071f8b6b⟩,
⟨386,0x3593a6e08003fc1f20e8070836017007103581740a0011,6,0xc6c99720304588cb0f8f51⟩,
⟨386,0x69b82000ff07c83841b00d104802040e206b0348174092030,32,0x52e3a506a10dec2df01c5c0c10db718f80c48440046406ec66747ab0e3f003c36107a300221e886638cc80f5417d42dacb0f9533105822507a88f19⟩,
⟨663,0x33a00ce04c01ac0d206002f01640a8050027812403e014,18,0x1598e252fec3624c2d985a187217d06208f381e6a33302f38b6b062816b8cc80376⟩,
⟨126,0x674038010007f83841a20a904c02440f806b03001780ba058024808003e005,33,0x5290a9e1b683300a241b1c01f874c99af309060207ef99b62fee5fd0bfd01df33603b6877c8ee6334266747ab0b6b003c4d48b869354062816b8cc80376⟩,
⟨126,0x34dc10007f83e41c20d806882040e206b0348174092030,42,0xb388e25245236746a1029700fc04683ba05ae202e1b1ca96961a29245d38bb48e481d2841dc9aa132d0304587ca99882c11283c647a8999d1eac38fc00f0d841e8c66407aa00221e882fa85fb0b6b⟩,
⟨386,0x67404621e008c04001fe0fd07403841b80d806882a412208a04381ac0c0049,19,0xac418a011a14481b1c2d70e992924405cb868e9420ee4d509a9132d06ec2daccc80022⟩,
⟨126,0x34dc10007f83e41c20d806882040f00710358174092030,52,0x14e19fc14583120e2c2200232018232e4587cb1095331f4e20b00cb97d32fd65fd8c0e986c1fbe66d8c48188e311a62484ac807e17ec2fa81bb0f341e6a3d44cd80eda1df23b98cd219a1333a3d585b58e3f003c36107a300221e886638cc80f54⟩,
⟨386,0x3645a6e0f0053823011008003fc1c20d806882e01200710358174092030,35,0x37e85ee8e94219a514cb3886c71d681a2406c8403014e5be0669028f05160c4838b8716110011901bb199d1eac2dac71f801e1b083d180110f44331c66407aa19a7⟩,
⟨126,0x1a6e08003fc1f20e106c03440f00710358174092030,53,0x18fd32e445ccb0e979520b22004b388eb4015e0ed40e80cfc20ee4d509a901822c3e54cc7d3882c334e065ccd797eb2fec6074c299859336c6240c47188d311862484b0007e11f0247879a0ccc1ea26690cd0999d1eac2dac00f0d8433383d500110f44⟩,
⟨386,0x8003fc1f20f207403601740b00548244114087,6,0xcb8162231f663e08431533⟩,
⟨126,0x8003e41e00e106c03440d605d,35,0x6248cdb0d671f4e3c640c1046412e826484c484c2137801f80fc848f162a3cd079a8f5133486684cce8b6b1b0801a87a20f46331c66407aa199f18e4017c7ab008e⟩,
⟨386,0x8003e41d20e106c82a410e06b,4,0x2ab208387a88022⟩,
⟨386,0x34dc10007c83a41c20d903881ac0a0049,26,0x54b99b604282564444835602ec25d041601821e322c5479a0f35004c00887a20e0c0bce2dac18a05ae281866407aa0376⟩,
⟨479,0x34dc0a803881ac0a0049,13,0x1891304025640cb889412e820b058a8f341e6a2dac0110f44⟩,
⟨386,0x1a6e08003e41c20d905c028012207103581800a0049,37,0xfdf1e6c629cbe98f9f2fea5fe855081e3219845a0af08a2410023a90b38976f2a5a65c810708c703be060847c091e1ea266c076d0ef91dcc66707aa00221e883830a06174b⟩,
⟨443,0xce803c01b20d606a02600e006b0300150092005,18,0x2f30d9503765fe8cd519b61ede3da879c19a4334266747ab0e0c0bce16b8cc80b6b⟩,
⟨126,0x4001f20f007083440d605d,36,0x12c0623c63e17f709842f743b58464030454cc0ef81bb062816b8b9e8eb92e9652c8a060e0c00fc0dd85b5801e1b083d180110f44331c66407aa199f18e4017c7ab008e⟩,
⟨505,0x33a024b07f024011408003881ac0c005d02a0140092005,17,0xa70cfa61b01458716311a31fc4b0049509840c48232037616d66638cc80e25⟩,
⟨532,0xdd565204960f906d03601740b0054828011407803581680a8005,9,0x123403f03e9ccd78f5133486684cce8f56⟩,
⟨505,0xd3703f81f80f907083601a20c005002000f007103581800ba049,44,0xc8419c05a687200d4628fcc59983a1fc03f9ccdb021414483f14b868cfc10544d509a901f91112077c79a8f42333a3d585b58d841e8c00887a2198d331c6640315176f1b3a389400f0b002c8459c47aa0b15⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨126,0x1f20f007083440d605d,59,0x5c34b7c16a2017c3f1c23219731fc44dc8c6c98d414484e088998a4c1b4c07dc2918d8e1c281f307f00fe717e03cec7b78f6a03f23674bb78e252ce23af0bc4978a2eba52d4b400fed00fc3ce07a119a4334266745b58e3f003c01a80110f44331c66407aa199f18e4017c7ab008e⟩,
⟨190,0x6eaf6459d008083841a20710358174092005,30,0x75a00af2ce20ed4b4101d01fce33f06de135426a4119026109611fda3cd079a8ccc333a3d585b5801e1b086638cc819a730b0617cc4919b6⟩,
⟨505,0x1bd7d91690b3a0100070834415209104381ac0ba049,39,0x43388cf15e108443a901fe08011a1c3858b388d8e1d683ce8057808107be0ed40e80d4219f841dc9aa1352265a23e048f0f341e6a3330cd0999d1eac00786c20022334e6160c2f88c7⟩,
⟨217,0x6f5f4dc24a08003fc1c20dc06702400e206b030014009e049,28,0x1c1812205ee86c72be212d40d880d901b457845120ae80ec83a90b388f4600443d10bf697fa12c01308232198e33203d505b59892⟩,
⟨95,0xf007083440d605d,52,0x516029c24a8eb401b23f9c6a10bf72df0258008204c20624081423201f9017c6248c2f98582fda077ccd399b61ecc3edc7c1007e18e4017ccc7002233203d107aa199c333e02380350d841e700dd879a0ccc33623d5ccd0999d1eac2dac71f801e⟩,
⟨106,0x1b22d37092c1d00e105481ac0c0054,21,0x1234280a4f7c6f281f71b1c3850b21176f1c4a3d44cd0999d1eac3d180110f44331a6638cc80f54⟩,
⟨126,0x3757a6e08003e01c209003881ac0ba049,45,0x488292438300dc0bdd2be212d40d895e114482ba03b20ea42ce201a87f38f1917ee25644b00fb7098402d0268820508c83cd079a8e3f003c5fb4bfd18921e8c6638cc80f54198420b00cb8b6b304266d80110f44⟩,
⟨142,0x1b22d37064029c0e106803041220710358174092028,27,0x36383718e1607f831f82110d420d8e46c881688291e6a3330cd0999d1eac00789978f5420ee3d1041608013338247847c19a7⟩,
⟨190,0x1a6e125064423010005802a414009103881ac0ba049,12,0x1d5c078c7520dfb2bc2644c86718cd1ea800887a21671⟩,
⟨190,0xdebe9b849410007c03841a009103881ac0ba049,34,0x9558f4a19a0264863f0c7b127a2edc7db909b011c46c881691a3017c2004b3888f8123c66747ab17fa30be6248cce132f1ea841dc416019716d660840110f44⟩,
⟨126,0x3757a6e08003e01c20d003881ac0ba049,32,0x27fe5cc05de974a1c183a4c72e1027205c20a858016422ede3b0ca0f80be20ee4cbc03f082c032e2c547a88b6b1c7e5fe8c1099b61ea83d180110f44⟩,
⟨217,0x69b84960e106482a412206b,10,0x86f88d111f024787a88f44160059087aa0b15⟩,
⟨483,0xd37092c2e010007c03841a009103881ac0ba048,28,0x1bca39706c70f3d1f6e21904ba082c01b241e063919a21b3a5908bb78e251d86507c58a99a1333a3d585b58e3f003c3d109978f54⟩,
⟨505,0x1babd3709282000e106e03401920a00358180060029,20,0x1cda2d4888314810ea61d903b28774026216b88a095e11d482daccdb19901ea800887a21671⟩,
⟨663,0x6eaf4dc10007c03841a00a804881c40d605d,27,0x5a075707861bf407e463919a2334e3edc432088212e820b058a8f5616d638fcbfd199000443d109978f5403c601f8c4919b6⟩,
⟨1160,0x6eaf4dc0e1068030415209103881ac0c205d,39,0x279c53f949610526448c668fe731f663f05a690861308264878c89601ace3aa07570d701c6838e06fd0f341e6a3d087a88b6b2ff46248c5999b61e883d18cc8132f1ea8231ca991335⟩,
⟨1167,0xd3704001820b705702a414009103881ac06e031,13,0x18fa32224374a4c8f4a12de26485b590772a6443307a21335⟩,
⟨1205,0xdd5e6881c20c105b82b41520a0048823410e07102080dc06001f,13,0xfe717ee525834619120d1263ec95410dd307466d88661335⟩,
⟨663,0x3757a6e08003e01c20d004881c40d605d,37,0xe911c18653c53f91de2228579c7a504b5091e426c36391b2234620a4867115f2bc228907520488266a41dc46382972ce2078c9978b6b1c7e5fe8c4919b61e8866407aa007e⟩,
⟨1205,0x334411808003841b80d006082ec1700b705802a4140090045021c0c0041,9,0xe91329c3830c898bdd29324450af39639⟩,
⟨1996,0xdebe68849410007083701a00be05802a4140090045021c0d6060,24,0x32285264ca7945e1d221a2470600c101be2f742d71114162a3ce05b597fa00441190cc716711d2a2890af08ea4⟩,
⟨2185,0x1babd37099c2000e106e030417e0a905002400d6048,15,0x31847a381b814c45204af88f5616d65fe8cdb0f5400443d1051215e1⟩,
⟨2415,0x4ce10007083401820a9050026411408703581800ba048,16,0x1b3a388ccd11730041c31c8a0093ff1cce45047ab0f511c7e007801115e1⟩,
⟨2185,0xdd5e9b8494100070834015209003581800ba048,44,0x272a63ac79e194f0ade508c748829b0d12441870603100182046806f81b817ba1dac2d7096f105a1f3044488c7162a3ce01bb0e3f2ff43d18232198e332059c4af081b100443d105168a241d482daccdb0f54⟩,
⟨2415,0x1babd3709282000f8078038412006b0300174090030,23,0x668863919a703f203dc4160889036228b45120ea41eac2dac71f805f304266d80110f4408c86638cc80f54⟩,
⟨126,0x1babd3704001f00f007081c40d605d,54,0xa2b92a4251a5080888937332f46308c7298df31b2652cca78e9127045d109ef8da603ee3cf470a0c721f6e66885fd0bf51b3a12d8b21176f1c4a507c4b784cd0984119014b807e331c0088cc80f441ea86690cd0999d1eac2dac71f801e00be60e8c4919b6⟩,
⟨663,0xd4e89282e010007f83f41c20dc06d03401920a003c81c40d6060,21,0x4d91a861168b8b173714d8257c4de194b1c9a3a2cb6a0f5133442fd45b596711d2a2890af08ea4⟩,
⟨663,0x3757a6f12504001fa0e106e03681a00a003c81c40d6060,21,0x194e1d26644cb8b0f3e1a8626f063f093d176e31cc14b8a6214483a905b59892336c667c79b9671⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1114,0x33440f207403681b00d006683241600a0045021c038010,8,0x20d66338230909325521a24232198e⟩,
⟨663,0x6eaf4de10007e83c01c20a003c81c40d605d,59,0x116c3439924229620ac8c9974433205ce022d0fe729502d345808671088811144c209921378230078c8cfd18e635a04b00d660d4e34382668eae194435c06fd0297162a3cd47a10f5133223d4c71f805f312462cccdb19a71c4638585fa8b6b1e6e59c431506601b3a6688ccf801e⟩,
⟨1092,0xb8038414207103581840ba05b,9,0x4380d4e1334cc88f5316d659c43150660⟩,
⟨1093,0x238118070830414206b02d80e006e010,15,0x20402803900ace16b008d800a08c810e0cc88f530f4a4caca3d93dc⟩,
⟨126,0xdd584001f00f007081c40d605d,38,0xb8b0d4314d8136405a04451c18298853f15e114483a9022213dc180e0a5cb38862a17ea2b9c3300e231ea43edc6ce99a73344667c03f18923074601cbfd19b616d638fc00f005f⟩,
⟨663,0x19d0070828410007102e816c082005,11,0x1a9c7520689144851640da16711c4a6638cc813df⟩,
⟨663,0xdd5038414208003c81c40d605d,35,0x135c66980b4099a2fc4c4798a730d85fdcbfa80c41b1c0a5c2d7046827be1e9479a0f421ea266c47ab99a1333a3d585b5801e33203d500110f44333e6688cd399af⟩,
⟨180,0x6ea833009803c81c40d606002e81680a8011,31,0x135c66980b417e2623cc53986c2fee5fd406204931e683d087a899b11eae2dac0110f440b5c66407aa199f3344669c6ee8d8e334266747ab19af⟩,
⟨483,0x1baa0c805c02000f8070834014009103881ac0c005d0288134040019,18,0x2e309bc21ac3a90b388d4203c631d46810c7b1eae66747ab0f44333e6688cd399af⟩,
⟨483,0x1baa08c84001f00e1068026010007103581800ba05a,51,0x399078c8974137831d46b38960176e078c2da8cd30d022fc4c4798a730d85fdcbfa8b151e683cd47a10f5133623d5c5b58f440b5c633823200b431b2653c7488e3f052e37746c70fb633486684cce8f56003c6638cc80f54333e6688cd399af⟩,
⟨180,0xdd504001f00e1068026010007103581800ba05a,39,0x1188b3890c8105220b0363819502ca078c23200b4319c6364ca78e911c7e2b9c5b58f4600443d10cc702971bba18002d719901ea8667ccd119a71f6c66906c719a1333a3d58cd7801e⟩,
⟨483,0x6ea81f00f003881ac0c2029,11,0x218843688c4334266747ab0b6b333e6688cd399af⟩,
⟨1114,0x6d401c20d806482c01520a0048822810e06b,10,0x76a953b2a7842147730ef933486684cce8f56⟩,
⟨116,0x37540f807803200e206b030815c0a0019,21,0x740628056878c0c7206ec30085b58f5400443d10ccf99a2334e66bc3000fb633486684cce8f56⟩,
⟨1115,0x1b50d2103841b00c906082a4140091045021c0d6028,4,0x8b4200447c091e⟩,
⟨116,0x10007c03c01c209803881ac0ba05a,40,0x311e5fdc2668ac708c8116c03a082c03c659c46b80ec3016837742d7005f33646694573999c1e883d18cc719901ea8667ccd119a7052e30085b58fb633483638cd0999d1eac66bc03f001e⟩,
⟨180,0xce804001c20dc06c03401520a004c822810e060,9,0xea423aa578483e0e6727ca6364ca78e91⟩,
⟨246,0x6ea82000f807083701a009903881ac052011,12,0x22823a90b3884aa01ec00887a2199f3344669ccd78eae⟩,
⟨246,0x1baa08003e01e00e106e034014009903881ac0b4011,23,0x289075204b32ede4feca028e0c016820b007b04c2334266747ab0b6b1ea83d107a3199f3344669ccd78eae⟩,
⟨190,0x1b2208003e01c20d0054828013209103c81c40d605d,40,0xd901d983638fe61a84578451209b8291e5da4b8a00be1d4859c47498c722ede653c9fd9405041c383005a19b01db43be477319a1333a3d585b58e3f1ea83d180110f44333e6688cd38eae⟩,
⟨116,0x8003e01e00e103881ac0ba05a,62,0x81d98d90d8e653c346022e1d221a043d4886517e260e4c0e98a730d86054c48988e311a623043208c402ec25d041600be20ec119007b0eae00e82c5448f0ef91e683d087a899b11eae38fc00f005f15ce6638cc80f54004c00887a2199f3344669ccd7829718042dac7db19a4334266747ab007e⟩,
⟨190,0x6ea849410007083701b40d005002640e206b,30,0x85d8464272212a8c6c91041058653c8a095e101683a4475213ea280a3ab87a899a1333a3d587a20f46331c66407aa199f3344669ccd79671⟩,
⟨246,0x6ea81f00f005401c40d6019,21,0x18203122025043208c412e820b058a837616d63ed8cd219a1333a3d580110f44333e6688cd399af⟩,
⟨142,0x6f5b64414e0a304001f00e106803041780b805b82a414009804881c40d605e02e815806e030,27,0xfd4681023519f810886a1008e218a46c88168928219c4cd483b8ef91e6a3330cce8f56004c0088463915f1e88667ccd119a7⟩,
⟨142,0x6ea84ce17108003e01c20d006082e015209804001c40d606002f01740ac030,59,0x2a433f82110d5a030818801c90ed6119004716561fbe2fc4c1c97eb2fec629cc36183f2fc26164c489890311c6234c461892123c0dd879a0f421ea266c47ab99b01db43be47730b6b003c663801300221e880a5c7db19a4334266747ab05ae33203d50ccf99a2334e66bc51215e1⟩,
⟨142,0x6ea84ce10007c03841b40d006082e015209804001c40d606002f01740ac030,40,0x20ce350867e192109b2135cca6043e1d2245a88400e971e3231d44b4093d12c0023847c091e1e683cd47a88f5716d638fccce0f44333e6688cd399af052e3ed8cd219a1333a3d5846395e1⟩,
⟨142,0x6ea849410007c03841b40d005482000e206b03001780ba056,31,0x426c8d9048f219c41dc23204c213780238af08a241d483a545b58f44331c66407aa199f3344669ccd79671017c0a5c7db19a4334266747ab0e3f⟩,
⟨483,0x6ea81e00e1060828013a0710358184098031,15,0x4aa44cd846409842daccc719901ea8667ccd10cfc334e66bccce8f56⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨116,0x4001f00f007081c40d605d,42,0x75485cc17ba5fd8c47095f03c61a2467e06a71a1c35c03c30dfa011c03d82d700be2ce2389470b0dd11c4601d014b99901e8c3d50ccf99a2334e30087db19af00fc6690cd0999d1eac2dac71f805f⟩,
⟨126,0x1baa07c838415207103581840ba030,36,0x8b45b642e60bdd038831d4bfb014b311c16b84b096711d5c35c071c07861bf43b0c79a0f351eae2daccd919a5334266747ab0f4633203d500110f44333e6688cd399af⟩,
⟨142,0x34dc10007c83c01d00e1068030416e0a905002440d6037,22,0xac614f42f466570852155c31fa63e08d90aac2b2257c48f310ce03ec432c99a90771ea2231c8af8f44⟩,
⟨190,0x1ac80d484001f20e807083701a00b70548280130090035818006e030,17,0x17f62fd229fc4b5148f2db23830749952b329c5898c7e98fc1ea2667ccd11533⟩,
⟨483,0x69b835010007c83a01820b705802a414006b,10,0x7a515912bce535c8aa915622ec3d447a21533⟩,
⟨502,0xdd504001f20e106e034016e0a905282800d6060,24,0x329c3a44cb8820e2c505570b02979529b253a40110f44333e6688cd399af2a663e9c7df0f5133486684cce8f56⟩,
⟨190,0x6ea82000f907803841520a003581800ba030,52,0x1d20122c2b48e0c03700a6c5ee814f03d831c884011e103ec078c05f03100ed6119004703761c7e017ccc71533145a28905b5915f023416b86da95e11d483d18b38806a1f4e3ef8cd219a1333a3d5800f0f5133203d500110f44333e6688cd399af⟩,
⟨126,0x1baa08003c01c20a903881ac0ba030,54,0x91f95282fa631d47f30fdf18f82fdc5fb00fd062006c460301b408d04cbc3d280be0b5c457c6da8a2d2bc22890752167100d401f81bb0f5733603b6877c8ee616d600787a300221e886638cc80f54333e6688cd399af1f4e3ef803a0f5133486684cce8f56⟩,
⟨126,0xdd504001e00e105481c40d605d,63,0x34081fe0cfc30b84aacc058f4a07ca26102a806e30b5c350884d84220ee81b1cb388d8e226040b48d9109321905dbc711997031b06334b1318fb31f841dc843046408d0264826109bc00fc3e9ca998f3519983d44cd219a1333a3d585b5801e00be3ef803a0f441e8c6638cc80f54333e6688cd399af⟩,
⟨190,0x6ea823210007c83c01d00e106082c01500a004881c40d6008,31,0x3cd87ef8f9f2cf2588491316d91e2c629c17397f52ff466c076d0ef91dcc2daccd299a1333a3d587a30176105800887a2199f3344669ccd7962b⟩,
⟨492,0x364411808003e41d00e106802e014006b02e80a4040019,21,0x161b1d22388c6fd0e0c1b1c04c81a10376334266747ab0e3f003c3d1808d00221e88667ccd119a7⟩,
⟨190,0x1baa08003c01d00e106082c014009804881c40d605d,35,0x5854a46948f322839b4a4c910629025784a2f0ea40ee61d943ba05ce03d802f871f805f1e8830505b5962b00e80c4c2d719901ea820b003f199f3344669ccd78376⟩,
⟨502,0x375424a08003e41c20dc06802f815c0ac05002600d6021,26,0x7da0e91291e653c736879c220c578475207730eca1dd02e719a1333a3d585b58fbe1e8816b8cc80f54333e6688cd399af⟩,
⟨1114,0x5c01c207103581840ba030,3,0x25806b80e38⟩,
⟨1163,0xdd504001e00e807083041400710358174040019,49,0xb511ef23f983fe01301d0c3a40752045a2db20b3c78b188f303c62b417397f72fe85fe80f60f5133603b6877c8ee61c7e017ccd299a1333a3d584ba0b15110405d80110f4418282dacb158074062620b003f199f3344669ccd78376⟩,
⟨190,0x6ea82000f007403841820a004c01c40d605d,19,0x7d899d9338181a02f83d0048b1c7e017c03a0c1416d616b8cc80f54333e6688cd399af⟩,
⟨190,0x375410007803841820a004c01c40d605d,44,0x1cbc350884c8c7e0d8e57840ef846405663a9063902e70956071cb738f19017c0c4c08d05ae06ec3d447ab99a1333a3d5871f805f00e86638cc80f54110405d8416007e00443d10ccf99a2334e66bc60a0b6b⟩,
⟨190,0x1baa08003c01c20c105001c40d605d,35,0x4c705500464271412accb7922f24726450af08a2424706530ca78ea41d223ab8a0600be2c5630505b58e3f00be01d07a3198e33203d50416007e333e6688cd399af⟩,
⟨190,0xdd504001e00e105001c40d605d,28,0x31b2653c8998e911b4c07dc7da0e142ede38947619671017c6684cce8f561c7e007802f8fbe00e83d500110f44333e6688cd399af⟩,
⟨502,0x1b22d63e7404960f907402600a8005,3,0x7e0bb78e25⟩,
⟨504,0x8c81c40c805402400c004802000e8044010005,9,0x4d705123074bf5004530785fdcbfa80a7⟩,
⟨126,0x6ea82000f007081c40d605d,44,0x1bf40acc0e201f80d8e1a24a3d94592ce207d8661011a095612a82d7008a08d04f7c99787a5017c05d84410974105801f801119901e883d50ccf99a2334e66bc58a8ee633223d4ccd0999d1eac2dac00f0074⟩,
⟨190,0xdebe7404940e10508180070005,3,0x28900d88ea4⟩,
⟨502,0x1bd7ce8038414209803881ac0ba005,25,0xcd330d62fd86c404b608e8389405f009b1e700dd800f17ed2ff460e83d2932f0984133423418920bce16b8cc80b6b⟩,
⟨502,0xdebe7401c20a104c01c40d605d,31,0xf8415f865f0590098412a8ea433441b1ca0f999f24ee49c07a20023000000880fb198d099a0c402d7198e08d066401bb0b6b2ff46038c4907a5⟩,
⟨504,0x12808c04001f20d805b826011406b01b80c0040004,12,0x2e54ac134059c1ff000000110b1511f024781bb0f51⟩,
⟨1163,0x1bd7125027813806b01b8064022005,8,0xd12030436280c2162a3ce07a997fa⟩,
⟨502,0x1bd708003e41c20a104c01c40d605d,35,0xe1c053857e091604780fc04c2088a28b4af08a2428f6516475216710c545d6422206601c463674cd1199f1e8a3d500fb19911ea62dac00f17fa300e6084c4907a5⟩,
⟨502,0xdeb84001f20e105081c40d605d,13,0xd9d33443884ccf96711ea84f4c9ec13dc27be07d87a9801e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨504,0x125878425010007c836014009903881ac0ba054,27,0xce816e8176110447544160f5412e8667caac0f193344008891c0d9d201049c0330141f0c542c547a88b6b27d66528c6c994f⟩,
⟨504,0x1bab08003e41c20d004c81c40d605d,31,0x2d5051f8fe71f425804b128f9f17ec3cd8af08a241fc03a9074801f832de65307488eae28184fac79a8f4216d638fc00f1821315862cc0fb19b6⟩,
⟨1092,0xdd589282000f907083701b00d005001c40d6060,25,0xb54147e3f9c7d096012c4a3e7c5fb0f3632de57845120fe032983a907480e911e6a3d085b598ac316666d8b159671⟩,
⟨1167,0x23108c03a01a00ba05c02c014009e04c01ac0b00370140080020005,10,0x8430ff8105649980d9843b1ea22dacc6718fd⟩,
⟨1194,0x690b3a20ff07c83a01c20dc06082c014007103581840a0036,4,0xd683a9c4f30f54⟩,
⟨387,0x375624a08003e41c20d806801c40d605d,58,0xc1959720304998a4b1499066e0ce80e18ea800c46640255048f16a452a0005991431fa6338b0f996e32e43f9cb108b4d16023c644c20971132421b44de0d6717e0133422d0d701c6838e03c30dfa08882c5479a0f351e843d445b58e3f2ff46248c5981f6336c07e0b159671⟩,
⟨823,0x3757a6e070834018209103881ac0c205d,7,0x1220416086d08b46248cdb0b6b⟩,
⟨1092,0x1babcd103841ac0d4068032018209803881ac0c205d,16,0x1b2c172ccd10c73333e0cdc23205ae331c0078bfd0786099a6248cdb0b6b⟩,
⟨1160,0xd6483581a8054,2,0x6cb0de7⟩,
⟨337,0x1bab12504001f20e106801c40d605d,30,0xc101510bce11102d70bdd004466407a30f441ea831c8ccf99a209105cf4ba596d91c18060cb1596711eac2dac00f17fa312407d8cdb01f8⟩,
⟨386,0x92c2300e106c81e00d6005,2,0x1008e0c⟩,
⟨387,0x6a7049611808003841b80d805002600d6058,21,0xe6f18e420a85ee8bbd03323d585b58ec324e0507cbb780221e886638cc80b002c843d5058a999f⟩,
⟨513,0x92c2000e106c028012207803581740b2048,20,0x1cde37946390c561e703d5871f941f1d865dbcb21198e33203d50ccf99a21b3a1980315001e⟩,
⟨513,0x92c35012808c04001f20e105002440e206b02e8164040019,30,0x843155a2a6620a8416013d032e33081008f561ea22dac938141f33205dbc58016421ea82c540c100221e88667ccd10d9d0cc018a800f0fbe⟩,
⟨116,0x2000f007081c40d605d,47,0x334c5fb186b096c11d02610d8808c8026c100818331fa653c74881820bce16b8cc700220ef066407a20f54333e66886ce86601d8618a80a881f803ec6248c1d18212ff45fb4cdb007e1f7c01d079c037616d638fc00f005f⟩,
⟨126,0x6f5f3a024b04001c40d6011,5,0x4b609842dacc1d1892⟩,
⟨337,0x1babd4e04041f20e106801c40d6030,26,0x89793eb18e43c642d7094812d017807aa8f341e6a3d587a8975d1e886640bb7989208d001f8cdb16712d003fb47aa199f⟩,
⟨337,0xdd5ea702020f907083400e206b,27,0x4218c7d1559204440b883b9533136826f00a8846408d001f8cdb0f511fda49c0a0f8f442ede5908b389680331c66407aa199f⟩,
⟨387,0x2000e206b02480c0052005,5,0x1891304025200cb8b6b⟩,
⟨337,0x4041f20e106801c40d605d,45,0x112f2dce31d40c1882c132008509ef93eb03ee379470a0d8e335e0544cc68b00331c0088b21176f33203d107aa199f3344367493806601d86507c31516712eba5a007df0b151ea23d5ccd0999d1eac2dac00f0fed⟩,
⟨502,0x1baa08083e01e00e103881ac060029,44,0x147e2d445488fe62f1608c07ef87a917e26074c5398ad302a6238c46988c3124219046201761e683d087a899b11eae66c076d0ef91dcc3fb45738fb633486684cce8f5616d600980110f44333e6688cd399af⟩,
⟨504,0xdd505c42020e105481e40d6054,41,0xe401b9c376c6e68f191b1c01a87128ec32ce23f98b40978b1fbe2fc4c4d98a7315a6238c46988c31243cd07a10f5133623d5ccd80eda1df23b98cd0999d1eac2dac7f68f54333e6688cd399af⟩,
⟨513,0xdeb6ea81fc0fc07c02000d6037,24,0x315a62985aa0bf2147e2a447ef8fe61e683cd47a10f5133623d5ccd80eda1df23b985b58fb633486684cce8f56⟩,
⟨502,0x6ea81e00e103881ac0ba030,45,0xb51147e2a447ec8bf1316662b01008a242d025a08752167100d43c6422d096803f020b00fb0f341e6a3d087a899b11eae66c076d0ef91dcc2dac00f0fed1f6c054403a005f33486684cce8f56333e6688cd399af⟩,
⟨504,0x1b220bf02000fe07903581740a803e,9,0xe161b1c2d345a20f351e846684cce8f56⟩,
⟨532,0x364417e06802e81520a004882000fe07903581740a8031,23,0x281c811110622be5498bb7941f0d8e279cb3886e1147e26105b081f816d63d504de10771e88667ccd119a7⟩,
⟨1092,0x6c884960e106802e81600a905002440d6054,22,0x891940531ac07dc8110e14205c5dbc7128ec3283e3d44cd0999d1eac3d5001110771e88667ccd119a7⟩,
⟨1167,0x6f5f7540fe07e03401740a9050024410007903581740a8031,16,0x1fb208505f898b331583cd07a10f5133623d5ccd80eda1df23b985b599af⟩,
⟨502,0x37540f007081c40d605d,47,0x629cc570bf203f03f7c7f3048f13085a04b411671088811904ba0992098426f00fb198e33203d50ccf99a2052e669c7db19af162a3cd07a10f5133623d5ccd80eda1df23b98cd219a1333a3d585b5801e1fda054403a005f⟩,
⟨532,0x3c01c207903881ac0ba031,44,0x1f86321ccbc0163205c31c883b821421be25d04de0b151e843d587a8805f31663f9c5120a622f163d10bb7964208d0119003f19b61fda6638cc80f54333e66886ce86600c5459c4b408bef03ec2dac03a001e⟩,
⟨532,0x1e00e103c81c40d605d,33,0x10df105420b06390864127a08502320b00331c01f8b2119901e883d50ccf99a21b3a198031516712d022fbc58a8f561ea22dac00f0fed00e86248cdb01f6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨663,0xdd5ec8849410107081ac0c005d,20,0x1c2c2d346c70a3f14983f9c51216821d4859c479a8f42334266747ab0b6b003c3fb4c5999b6⟩,
⟨1114,0x1bab08083841a007803881ac0ba030,40,0x265036986f2846408d038506c7007e2ede38940c1029718e43c6422d094812d03cd079a99a1333a3d5800f0fed2ff46248cdb0023331a6638cc80ed41dcc3be47a3199f3344669c7db8151⟩,
⟨116,0xf007081c40d605d,28,0x66e0a5cb38844408c811a04ba0992098426f022d199f331c6688cc819a71da83edc10a01f602a201d058a8ee61df22dac00f005f⟩,
⟨337,0x6a702300f907083640d6061,13,0x9918e416b8b6c940c06ec3d585b599901ea800887a2199f⟩,
⟨502,0x8003fc1f20f407803601700b005482200e006b,16,0x31fa65c88b9162120b23da079c0f51334266747ab0f44333e6688cd38f6f⟩,
⟨532,0x1fe0f907a03c01c20dc06c03401820bc05802801220700358160070020,32,0x2932410cb3197692c4a52a0cb9194f216c05a041601f60e523d44bfd19b61ed46690cd0999d1eac3ce0cc80f5400443d10ccf99a2334e3dbcb159680⟩,
⟨502,0x12503e41e00e103581840ba031,47,0x7d883e097717ba08500a88fe7169a083c7540e341bf43b1058a8f351e8438fc02f97fa316666d87a319901ea800887a2199f3344669c7b789bc2c565a004c2074c12e22fc04ca967116d63da803a19a4334266747ab0f38⟩,
⟨532,0x6f5f4dc24a08003841b80d004801ac0c0031,20,0x29021f300dc0977134e2c54bfd0f46332026f005f09712ce22dac0110f441ea82890af08ea4⟩,
⟨142,0x7c83c01c20d006082dc1520a004881c00d6037,11,0x2387b40f38334266747ab199f3344669c7b79680⟩,
⟨492,0x8003e41e00e807082e014006b0300174052020,23,0x3a4491c140c0b5c07b071f805f2ff466d87b519a4334266747ab0f381e8c66407aa199f3344669c7b78074⟩,
⟨142,0x9281f20f007081ac0ba031,44,0x329e3a4485b140c0b5c025878c81ec1058023810a15e1144802f875201f612e21d30b40162b2ce20dd85b58e3f00be5fe8c1099b61ed46690cd0999d1eac3ce0cc80f5400443d10ccf99a2334e3dbc03a09bc⟩,
⟨142,0x1e00e103c01ac0ba031,62,0x8d9097713e227cc4fd0b611f42279c5a68e4114983f9c724178a1fda3a3c748994c31986410c6b18d731a844cc9ef8da603ee38506c7176f1c4a0608761808e13782c5479a8f4216d638fc00f005f2ff462cccdb0f6a1ea800887a2199f3344669c7b78f801ea23db803a19a4334266747ab0f38⟩,
⟨492,0x2020f007081e00d605d,31,0x19c031c864112581c083150af0167659c479d96801fda2dacc1d19b61ed43d50ccf99a2334e3dbc7c00f511edc01d0cd219a1333a3d5879c008e⟩,
⟨502,0x4960f007081e00d605d,35,0x6530c6b0e9122664f7c6d301f71c285dbc71281821d8638fc00f005f2ff466d87b50f5400443d10ccf99a2334e3dbc7c00f511edc01d0cd219a1333a3d5879c01ec⟩,
⟨663,0x4ce10007c83c01c20dc068030414009903801ac0c0030,18,0x78c9238031220b07489141016850307ab0b6b1ea83d180110f44333e6688cd38f6f⟩,
⟨823,0x37579d00cf03841820b704c021c0d6021,7,0x42605a907650ee81d4c3b20b6b⟩,
⟨823,0x12504001f20f007083701b00d003801ac0c0030,40,0x1d0c3da07f3882c0df40d2019b98eb329e3f807488e9006ec3d44c1d162b2bc216b814b81b100443d105168a2416d666d87b519a4334266747ab0f381d4859c4cc80f54333e6688cd38f6f⟩,
⟨443,0x1e00e103c01ac0c005d,37,0x1bb18e45cf4ba596d9066e0a5c0d88a2d14483a905b58e3f003c017ccdb0f6a1ea800887a2199f3344669c7b78f801ea23db803a19a4334266747ab0f38011c07b0b3881f6⟩,
⟨663,0xd4e04602000f907a036018206b0308160040019,14,0x925082c18e41730099009906ec3d587a88b6b1e8c00887a2199f⟩,
⟨823,0x34dc14008003e41e80e106c03241700a004c82000d6030,14,0x34606c713ce444491b068631b258307a88b6b1e883d18cc80f54⟩,
⟨1092,0x334423108803601a00c105c028013208a0438184092030,5,0x131c216c06b09198022⟩,
⟨142,0xf007081e00d605d,49,0x82c10c63da078c962132e4111063903370b5c0a5c5f8020f02a238e03c30dfa1d8806ecb15967103ec07b00470f801ea22dac02f8f6e2fda5fe8c1d19b61ed46690cd0999d1eac3ce07a319901ea800887a2199f3344669c7b78074⟩,
⟨443,0x1b2208803f41e80e106e03601ac0d006403041400990358184060028,42,0x849843e035803f094792c02d205a9c916912e27044108b98976a2c9e59f047c091e1ea26684cce999c00445958c8d197e20f820b0a54194f08884fa86390f5633203d507a30f44333e6688cd39681⟩,
⟨443,0x3c01c20d8064030414009903581840ba030,45,0xbcd2ed23654b98174403763d04a54194f0888063879a8f421ea238fc00f005f33545fb4c1099b61e8c66407aa00221e88667c7df168117de02387b519a43342667479c0b6b1c684fa86390f563344669c7b78074⟩,
⟨492,0x2000ff07e83d41e40e106e03601a00b80500264114087,8,0x2e6e52a0c6a994f21e048e4ba2138e⟩,
⟨502,0xdd5ec881fe0e106f83500f206b,10,0xb9897691e826684cce8f561ea8667ccd119a7⟩,
⟨663,0xd3708c41b00d005002640d6031,10,0x820107c12ee42d8c7e98d9162a2dac7a209bc⟩,
⟨492,0x1e00e106c030414009904001ac0ba031,40,0x245c52649c1166403ec593ca54197e329e0a5c0f60fe703f026104de0f511c7e007802f98b3336c3d107a3199f3344669c7b796812cac2fbc0470f6a00e86690cd0999d1eac3ce05b593ea⟩,
⟨823,0x39010007803601aa0d006483041600a004c82000f20700358160060020,30,0x3800b3b16c22b60a4c8f1920863d9cb9f8f513074627ccdb0ae72cac2fbc7b519a4334266747ab0f3816d64fa883e8f44333e6688cd38f6f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨502,0x3757b22070837c1a808003c81ac0c2054,14,0x6ea8d9503ec3cd47a119a1333a3d58cd50f411ea8667ccd119a7⟩,
⟨502,0x4600f007083601820a004c81ac0c205d,39,0x55a4abc16932cf80cdc89713f32e8807d8a54197e32b6653cc920e3f003c017c7a2199f3344669c7b7968117de02387b5007433486684cce8f561e702dac6fd078627d406ec0f60e38⟩,
⟨443,0xf007083601820a004c81ac0c205d,30,0x34606c713ce444491b068631b207d80dd81ec16d660e8cdb0f6a33486684cce8f561e703d107a319901ea8667ccd119a71ede01d071c13ea⟩,
⟨492,0x46010007f83e81e00de06e033c18208003c81c00d6058,22,0xbbd0fa12e302b6c7b48f9f2cf6593ccc2197e313e66d8573965617de3da8cd219a1333a3d5879c0b6b⟩,
⟨443,0x7803841820a004c81ac0c205d,51,0x42e44bb89bc031c20b010718ce03d85db063c0bcd18e4365475f140127f64ffca0281bb162a3cd47a10ccc1c7e0078cd5182130be66d80110f44333e6688cd38f6f1f7c5a045f7808e1ed401d0cd219a1333a3d5879c0b6b1bf438e071a0d70⟩,
⟨443,0x4940f007081ac0c205d,46,0x6a103fc213a10888420c72105802640b40bdd0b5c06ec1078d701c681e186fd0ec406ec3cd46660f5100be5fe8c2f99b61ed46690cd0999d1eac3ce07a319901ea800887a2199f3344669c7b7807415ce02385b59671⟩,
⟨492,0x1babd91099c1e00e106e03401820a004c81e40d6060,34,0x38b876712924cd4a0291141cce20b00c70c7222084504cd0999d1eac6084cdb0f541e8c00887a20fbe12dc57c45311681333e6688cd38a242cac2fbc5b595e1⟩,
⟨443,0x24a07803840d605d,49,0x82c08b607e44b78c720bee38306f585ae03d825b8af88a622bc2289005f0ea403765958b4096711c7e017c7b98f582ff466d8cce0f4633203d500110f44333e6688cd38f6f1f7c2b9c5f7808e1ed401d0cd219a1333a3d5879c0b6b⟩,
⟨492,0x12583c01c20dc06a834013207903801ac0b2057,44,0x1e3203a87b3882c09c2130c05a045d2f1641f45e68c721b9c325c79a8f42304266d87a3199000443d105f78f6a33483ce05b58ec31c4a2c00b210b151bca4f7ca0299a1333a3d58bb78f54333e6688cd38f6f⟩,
⟨502,0x12584001fa0f007083701b00d506803241600a004401c00d6029,29,0xf191ece03a8270886708ba397058a8b6b304266d87b519a4334266747ab0f38332000887a2141f1d865dbcb210f54333e6688cd38f6f⟩,
⟨502,0x24b07803841b80d5068032413207903801ac0ae029,35,0x44a46a10f191a9a279c6e58bcd1fce2988bc58fed03ec41f479a8f421e883ef85f78f6a33483ce05b58de527be5014cd0999d1eac5dbc7aa199f3344669c7b781ec⟩,
⟨502,0x12583c01c20dc06a834015009903c81c00d6057,37,0x178b1fce39705dc0977112a33000c78c7203ec20b058a9821313e66d80110f4417de3da8cd20f3816d6507c76196421bca4f7ca0299a1333a3d58bb78f54333e6688cd38f6f⟩,
⟨95,0x7803840d605d,40,0x1b965e2c7f68f19016801a80fb01ec280a4f7c6d301f71c283638bb78e251d8606ec5f78fbe011c00887a30f441ea8667ccd119a71ede3da803a005f1e706690cd0999d1eac2dac71f801e⟩,
⟨106,0x67401e20e106d02e81600a904d826410e06b,15,0x44fcb98155528024ffca0293cd27be3d44cd0999d1eac6634cc71990⟩,
⟨116,0xd4e092c2300e105482600d6058,13,0xd918e42f740df8f5616d649c0a0f99901ea800887a2199f⟩,
⟨142,0x1b22d63892c1b409803001680a8005,2,0xfb8e14⟩,
⟨217,0x1bab07403841600a905001ac0c005d02d01640ac048,17,0x17871cc82fbcb658c5618e43ce07ab0b6b1c7e017c7a2199f3344367400f0e0c⟩,
⟨443,0x12583e41c20a905001ac0c005d,40,0x1f8c5784748924e2c365520a9997861e8438fc60a0b6b24e055547a88e0c00e85fe8cdb19af011c0088cd0999d1eac01a841708c72c845dbc7a20f54333e507c02f99a21b3a1980315001e⟩,
⟨217,0x92c1c20a905001ac0c005d,33,0xd90bee18007db81bb0b5c6640aaa8f5100e85fe8cdb19af011c0088cd0999d1eac01a841708c72c845dbc7a20f54333e507c02f99a21b3a1980315001e⟩,
⟨443,0x1b23d3703c41c20da05802a411407903581680b2019,17,0xa6213ce56d88b512482d9618105f78fbe1eac3d605b58f44335e55547a88e0c⟩,
⟨106,0x4960e105481ac0c005d,57,0x1b8285e279c74d124e2dfa586caa401042a665e1862b0f8003762b1c234132f01b2383003a18582ff466d8aaa99af335c02382f385ae00d420b84638f381e6833307a899a1333a3d5871f805f18282dac938141f33205dbcb210f5400443d10ccf99a21b3a1980315001e⟩,
⟨217,0x6f5c4960f9074038416007803581800ba019,58,0x87c95980d8e3d3015895de2578279cad915b32eae424caf2196432de659cc7598ce2c366534ca6194a329e3a44997935812ee15c002a8050062604682e88616162a0dd871f8f7d18286640bb78f54110420b00350b6b2f0c017c0c117fa00443d10ccf99a21b3a1980315001e⟩,
⟨443,0x359014c07883841a206b,17,0x464020831c89ac16fd2d963cd0666199d1eac00887a2198e33203d50ccf99a2⟩,
⟨85,0x1bd712583e41d00e103c01ac0c005d,30,0x4de005501b20c4c2d7077827fc06ec0c118582ff40dd871f8f7d18282daccc80f5400443d10416006a333e66886ce86600c540078bc3005f⟩,
⟨85,0x12583e41d00e103c01ac0c005d,24,0x27a236980470e141f6866bccdb0055334266747ab005f283e5dbcb210f5400443d10ccf99a21b3a1980315001e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨217,0x12584001d00e103c01ac0c005d,54,0x6a284d51f8a0388af0846402b64f9885b0297245e653c67e0e911cd03d0871f9270283e5908cc71990105801a86f28d8e27be5014bf693821b4c38500470fb700443d10bb78f54333e66880dd9858336c3ed802a99a4334266747ab0d9d0cc018a800f005f⟩,
⟨85,0x92c1d00e103c01ac0c005d,70,0x33806e1079c2d340180e4818700c54747937218e44e44917912f22084f987cf852313ce2cbc59b0a4c1fce3f80bc417871fda03640dd9382316662b0c2c140527be36986f319b6011c38506c70fb61f6e01541bb0f351e843d44cd219a1333a3d585b58e3f00be49c0a0f976f1ea805d8416006a00443d10ccf99a21b3a1980315001e⟩,
⟨217,0x1bab12583a01c20d804c81ac0c005d,35,0x44288e511fb20fa31c80c79921052e6364ca6194f1d2206ecbc3985830422fbccdb0f5616d638fc02f80221e8820b0035005527be3d50ccf99a21b3a1980315001e⟩,
⟨386,0x49610007403841b00d004c81ac0c005d,44,0x2b4c5c34b4817951f8a5a9caf095b227cc65909b79917245e48e4ca6994c329e39a07488f421c7e017c938141f2c844f7c6f28d8e2704369870a19af01b25dbc7aa199f33443674330062a003c6684cce8f56⟩,
⟨492,0x6eab4dc24b11883f81f80f806c03401600a004c825010006b,17,0x183a04021bf04f3849527cc119091790b6052e2dac938141f1e886638cc80f54⟩,
⟨502,0x1baa07f03f010007903581780ae037,18,0x7ec8e4017e262ccc56020114e83cd07a10f5133623d5ccd80eda1df23b985b58fbe⟩,
⟨386,0x24b07403841b00d004c81ac0c005d,54,0x1098ac9112a0c5464c8c75225e4f984f381f61c903a3cca781ec2f105e1c7f68182123c0dd877c8f511eae38fc02f802611042dac0bb082c00d400887a20fbe00aa4f7c6f28d8e2704369870a19af01b25dbc7aa199f33443674330062a003c6684cce8f56⟩,
⟨217,0x12583a01c20d804c81ac0c005d,30,0x8508951932119063a93582dfa5b2c0c100d91eae6684cce8f5600be00887a2198e33203d50416006a333e66886ce86600c5400787df0055⟩,
⟨217,0x92c1d00e106c01ac0c005d,61,0x194d32443a688c594921870298801802270d8e0f3834b06812fde61ac3020d891b1006ec028016801246160bfd17871fca66d87a919af0626046804705ae0ef0036479c0376334266747ab0e3f00be6640bb78f54004c22085b58176105801a80110f44333e66886ce86600c5400787df0055⟩,
⟨386,0x125836413007903581680a8029,13,0x17f91b1a06646ee8f3816d63d500110f44333e66886ce8e0c⟩,
⟨85,0x4960e807081ac0c005d,46,0x81709770376330016e98583042379444a8315336c5cc06ca8c72335e50049fd93ff280a4f7c0c100d900aa2c541bb0f51334266747ab005f1c2a5dbc7aa088216d605d8416006a00443d10ccf99a21b3a1980315001e⟩,
⟨217,0x92c1c20d905402640d605d,39,0x40b84bb81bb1980063cc2c18211bca66d8b980d9518e43edccd7940127f64ffca02940c27be2c547a899a1333a3d585b5805f00443d1070a976f1ea820b0ccf99a21b3a1980315001e⟩,
⟨217,0x4960e106c81ac0c005d,24,0x1f6e03c40c1008e01b23d60cd0999d1eac3df402f976f1ea800887a2082c00d4667ccd10d9d0cc018a800f0055⟩,
⟨142,0x12583c41d209803581800b4054,29,0x1bf2ff4181063919b61f003bc407899af335c02382d70f381df23d447ac19a1333a3d585b58f7d33205dbc7aa00221e88667ccd10d9d⟩,
⟨386,0x6c8c4960e103c81ac0c005d,40,0x1cb825dc4de01bb1980063cc2c18212f0e31c8cdb0f521de266bc58a8ef91eac3d605b58e3f283e5dbcb2100221e8820b003500d927be023802a805f1ea8667ccd10d9d0cc018a800f0fbe⟩,
⟨492,0x6eac4960e103c81ac0c005d,39,0x3b02320297216c653c74881bb2f0e6160c108bef336c2dac71f80221e886638cc8082c00d43c6406c93df011c015402f8f54333e66886ce8de51b1c0608cd0999d1eac1980315001e⟩,
⟨502,0x6f5c4960e103c81ac0c005d,50,0x56497882f0e3fb472e097719801eb4660989f30422c5471f941f2ede59084410b6b02ec20b003500221e883c6406c93df011c3d50ccf99a21b3a37946c70182003c326463a96e4334a017c02a99a41eae198031519a1333a3d587df01ec⟩,
⟨823,0x1bd6dd504041e20e103c81ac0d00580148090010006,15,0x84c1008bd72f105e1c7f6891e1df26690cd0999d1eac22085b58fbe⟩,
⟨386,0x92c1c20d003c81ac0c005d,50,0xc10189e031e2f5c14b9237329e3a445b58e3f24e0507c06c93df011c369870a01822ede3d5019b81f6062a0dd864c8c752dc86694cd20f57334266747ab0fbe03d83c6402a8176105801a801300221e88667ccd10d9d0cc018a800f005f⟩,
⟨266,0x4960e103c81ac0c005d,30,0x232010a26b05bf40c10c9918ea5b90cd281ec1f7c3d5ccd219a1333a3d5802f80221e886638cc80f54333e66886ce86600c54007878c8055⟩,
⟨386,0x6b204960f107083440d6029,16,0xe2e1254433846418e44d60b7e96cb162a3d585b5998e33203d50ccf99a2⟩,
⟨492,0x1baa07481e00e006b,8,0x1ed83e0879c19b11eae6684cce8f56⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨502,0x4960e103581800ba031,52,0x20844f9822f09e7144829307e10d8e2f105e1c7f68fb71cb85ebccbc1076052e13284bb89bc1e843d44cd0999d1eac38fca0f8c1416d63d10bb78b002c842c5406c93df011c3d500c1082c00d4667ccd10d9d0cc018a800f01ec021401547be805f⟩,
⟨85,0x24b07081ac0c005d,41,0x10b611a45b802320c7201d406200fb1821336c07b00c1010a27be023806c8f1900aa20b00350b00331c0088b2119901e883d50ccf99a21b3a19803150b1511f024787ab0f5116d600787be805f⟩,
⟨106,0xf107483240f006b,9,0xf802dc25b9079c0f5133486684cce8f56⟩,
⟨142,0x1b7ed9183a40f0070,2,0x7db80f1⟩,
⟨217,0x6eaf64426708003841b80d006082e01500a003581a00c0049,49,0x149932284e28ca791c01d263a34bb493ff280a42e0af88fe716a21ff083b110412ee26544c209bc05a416b80c40315012c05d84160b1506ec3d44cd0999d1eac57845168a2416d65fe8c1098b3336c66407aa00221e88667ccd119a7⟩,
⟨266,0xf107482a40f006b,9,0xf802aac555c79c0f5133486684cce8f56⟩,
⟨386,0x6eac1d20e103c01ac0c005d,29,0xd90376042805f00221e883d50639199f3344669c047006a1e323d587ac0e3f1efa3a54b3f967100be28b45120ea400aa2dacc2c19b6⟩,
⟨502,0x2000f907403841b80d00500264114060,3,0x3a4491c140c⟩,
⟨823,0xdebe9b84ce09f04c023c0d6029,11,0xd20433876521322c541bb0b6b1e8816b8cc80f54⟩,
⟨823,0x3757a6e13384001c20dc06803041400980358180052008,30,0x3a582cf00a02d483fe056f147e3f9c79e14921cda0cdca4091060d8e0ac408d05ae2bc228b45120b6b2ff46084cdb19901ea805d80110f44⟩,
⟨1114,0x1b2208003fc1c20df06e03401700a004c82580d6060,9,0xe9127225014ba717691ea26684cce8f56⟩,
⟨1115,0x6eaf64426708003841be0dc06803041700a00358180052008,26,0x16789950ff82d3451f8e411fce11687240f351e8428b45120b6b304262cccdb01760044441019b95e11e88667ccd119a7⟩,
⟨1117,0xd7b69b84ce23109403841a80d005002640fe0770358150052008,15,0x500414b8d95059e29d43fe19a1333a3d585168a2416d605d80110f44⟩,
⟨1117,0x1babd9103f81c206b0300174052008,50,0x8a694811a841b1c6a686d81b1c38585a5045d147e3f9c79a8f42334266747ab001e304262cccd518eb27206364ca78e9308b63a54882033703766160b3f805f2ce238fcaf080be00443d105168a241d482dac02a8f54333e6688cd399b6⟩,
⟨1167,0x359011008003841bc0dc06d83401820be05b828013e0990358180092029,25,0x4cf016e3508433876708c810888a690ca1cda2c54cce8f5616d60088cc719901ea844107a2199f334463acca78e93⟩,
⟨1194,0x4581fe0f804001fe0f107703a01bc0db068030417c08a,4,0x2c804974b2f15b3⟩,
⟨1167,0x6f5f6440ff07403841bc09903b01ac0d206002e815c092029,54,0x640854d18721b8c61d8d422e32156425506c7091e38506e88f3519985fb4c2f8f46329c65fcca51964329a36989c818d9329e3a4cb3f81bb30b0017c71f8e95220802f80110f44145a28905b58f54333e6688cd3801e334266747ab15f12bc23a90b388055⟩,
⟨1194,0x44a19807f83841bc0d705b8280132087,6,0x84093a6208a57f4a009104⟩,
⟨217,0x1babd9103a01c20a803581800ba049,56,0x216a26884bb89bc059e37403fe0fa1091e3654255045d27206308c6718d932986528ca78e9308b6441019b831502ec03644160b1506ec6684cce8f561c7e007874a967f2ce25784c1099aa0376616002f80be00443d105168a241d482dac02a8f54333e6688cd399b6⟩,
⟨1115,0x1bd7d6403fc1d00e105481ac0c005d,28,0x322463eca4b10e121981f30af88e3f2cfe57840dd98581e8c664005f00221e8828b45120ea416d63d50ccf99a22a40017cb388055⟩,
⟨1117,0x359014e08003841a00c105b82c01520a004881fc0d6049,21,0xc3a07f80fe037306c70844350841491b2205a433883b8f35199866747ab0f541e88667ccd108c7⟩,
⟨217,0xdd5ec881d00e103581800ba049,45,0x14ec1e944970ac881040f9812d4232045d1fce116c8af952001b23cd06660f51333a3d5871f8e952cfe59c4af097fa30be06ecc2c005f1e8c6638cc800be00443d105168a241d482dac02a8f54333e6688cd399b6⟩,
⟨1117,0x3757a6e07083401920a903581800ba048,29,0x125725785264c7c909321a04330846924422fa2224a900f511d2a59fcb38805f2bc23d1805f00221e8828b45120ea416d601547aa19b6⟩,
⟨217,0x6eaf6440e807081ac0c005d,30,0x1898337105811742d7114118e4036405f002233203d107aa199f03766688cd383761eac38fcb3f967100be28b45120ea400aa2dacc2c19b6⟩,
⟨823,0x1babd37099c2000e106e03401820a805002600d6060,7,0xc4c2d70337332020b07aa0376⟩,
⟨1117,0x4001f20e807083701b40d806802e0140060,2,0xb0d8e91⟩,
⟨1167,0x6b242000f907403841b80d005c02800c0054,4,0x2eb211747118d9d⟩,
⟨483,0x37560f907403841a00a004c01ac0c005d,28,0x14fe523c7060e932a566538b1318fd31f8078ca9003371ea22890af08ea42ff466d8ccf99a2091e59fcb38805f1d2a015400f0e3f⟩,
⟨483,0x1bab07c83a01c20d005001ac0c005d,13,0x1f61e8c078cccf99a2091e38fc00f0e952cfe59c402a805f⟩,
⟨823,0x6f5f4dc24a07082840d6060,8,0x4402f87a20f54145a28907520b6b⟩,
⟨1167,0x1bd7ce809281c20a103581800bc011,16,0x7cc095400005ae0d8e02f8cc80376145a28907520b6b301c51ec9ee1671⟩,
⟨1194,0xdeb83e41d00e105081ac0c005d,37,0x390014e15f8245811e00443fe07a2848f2bfc5d642228e161c463674cd1199f066e4f70a3d94590f4a3d44cc88f53003c59fcb38805f2bc228b45120ea400aa2dacbfd1807⟩,
⟨1195,0x6eaf3a222107c83c41d00d806883301820b705001ac0ba05b,13,0x14a224ae570cac2967d1fc0343c67e999f1e8a3d5071f997a⟩,
⟨1203,0x34de0f107083440d6011,6,0x85802118e6667cb6596fd⟩,
⟨1205,0x1babd4ee7401c20d8067033014006b03001740b60500100044010005,26,0x4c0898428bc1b1c1440689080602a435083fc19fa350c79a8ccc16d638fc752167f2ce2015402f97ed30be66d870b1990⟩,
⟨1478,0xa603300d60500268124022005,5,0x3b503a002a479a0ccc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨217,0x37560e103c01ac0c005d,79,0x5fc401898122681ff05af14992448523479e1481220c1b1c201842207f833402e30c72096a00882ca8f461e8866702598464331c056ccc804ab1d2865b8cb6961b2c305868aff15ff2eb238587118d9d03764d60b7e97102d9636100f184aa1f6e03640c1185f30b06084cdb08f8123c3cd46660f51333a3d58cc88f531c7e007874a967f2ce2017caf08a2d14483a9002a8b6b⟩,
⟨386,0x3841a207803581800ba05b,63,0x52644de14810e2e1b1c249945e08065860b0d068907f83ed03508e161c463cd46660f5133423a54b3f95e11f0466c479c01ec1efa361063a96cb1eae3508b880cfc2dfa66747ab185930a403f4bfb1854037628b45b5846426b0017ccc7199000443d107aa199f3344669ccd780d92ce228907520055⟩,
⟨386,0x1c20d103c01ac0c005d,52,0x12d45cc474a09a7272448e0882140c158e37986c7018201fa5fb0bfb185730a811900dd93582d966684cce8f561c7e0078b3f96712bc228b45120ea400aa2dac7c119b11eae3ce00f60f7d00be3d180110f44331c66407aa199f3344669ccd780d9⟩,
⟨483,0x1bd612505f82000f907403841b80d806802800d606002b8064022005,17,0xb5117fe29d47ef80ca1fcc3a407430f5133603b6877c8ee616d63a545120ea4⟩,
⟨1194,0x2fc07f03e81d80d603e,3,0x2d445ff8b6b⟩,
⟨946,0x84428010e07f83841b20a004d02400f006b030017407800c,47,0x59641d9162924ba25dccb79418041c6538ca6194a329e3a4cbb49608162a3d445b58e952bc23a90cd280221e8807d80c10f46333e6688cd399af03d83df4b3f967100aa017c71f8fb41f040364cd88f571e706684cce8f56⟩,
⟨483,0x7082800f006b03001740b4011,72,0x16a22ffc53a8fe6076419403350387014e2cd833e8cd31a4c041063a96d903c660e0c29980230d85fecbf098ad2ff05fdcbfa97f42ff42b1c6c70f34199866c076d0ef91dcc6684cce8f56003c28b45120ea40ed6138c5b5811a0b5c07d87c119b11eae3ce00c10f4603d83df4b3f967100aa017c71f99901ea800887a2199f3344669ccd780d9⟩,
⟨483,0x38414007803581800ba011,21,0xfb408ba388c0f199a1333a3d5871f8e952cfe59c402a8f8233623d5c79c01ec01b23df402f8182⟩,
⟨946,0x5f80fe07d035815c07c037,4,0x16a22ffc53a8b6b⟩,
⟨1117,0x1ac8d4d84402000ff07883a01bc0db06803341600300100044018008,7,0x34d8b761719084435081410288⟩,
⟨946,0x3841b207803581800ba011,85,0xfb11f3e08385978977132a1174b040fe60764334c693010418ea3ed0a5b96d9162a3cd066619b01db43be47730e952cfe57847c119b11eae3ce00f60f7d00be06082718c06066e1a7836d06c728f60c402d70376315a5fd0c3618a730a65fa8bfb8d8e0720029c08f13dc33223d4cc0117f501fa28b45b580221e882890752068928b259c402a99901ea8667ccd119a70f4a078ccd0999d1eac66bc06c801e⟩,
⟨1117,0xd9104641f20f107403601820be05c02dc16009004001ac0b403e01e00e0040019,27,0x43ec83d8ab129bc47988b98606247863f4c84923f2a4e457c4bb8700162a6684cce8f5616d63d107a3199f3344669cc1c17f8⟩,
⟨1195,0x8003fc1f20f207403841b80d8068033c170060,3,0x3a68b8b161f⟩,
⟨483,0x1c207803581800ba011,81,0xb4a14ea3f98255840d1a840a08144099508ba0ec86c7012007205fa8c0118ad0620153c36d00a70d3c5fdcbfa97f40b5c1b1c344811e01fa0cdc60313dc181251eca2c87a503c6138c48f03761e6a3d087a899911ea666c076d0ef91dcc6684cce8f561c7e007874a967f2ce257845168a241d4801545b58f8233623d5c79c01ec1efa017ccc80f5400443d10ccf99a2334e66bc06c8182⟩,
⟨946,0x10007c83a01c20dc06c03401820b705802800c0037,6,0x551196f32286530ca78e91⟩,
⟨1117,0x33a024a0f0847823410e08003e41e20e806d83401700b7050022810e06b01b806402c010,39,0x5810b841629256a596435694990c66495c10f85bc0db44af0ad906c021266590cb79914318463acc67194d32966530ca5194f162a24787a88b6b004c00889a18464331c6640b388e23⟩,
⟨217,0xe103c01ac0c005d,70,0x5a50a75147e3f98bb48e481d261174bfd97e1301062b4bfa17fa029a154c63a8d951f685b64b9e974b1c180ec82d7134303ec119023401e30304663801119901e8c3d107aa199f3344669ccd501ec1f0466bc06c8f381e6a3d08cd88f5733603b6877c8ee6334266747ab0e3f003c3df474a967f2ce2017caf08a2d14483a9002a8b6b⟩,
⟨333,0x6ea82320e807083541a00b004881ac0c005d02c0158092008,47,0x20b078a88950d12085435081d019f856847ef8bf1314e5fd4bfd0f341e843d44cd88f5733603b6877c8ee616d659fcb38805f2bc23a9002a8fbe01b23d18cc80f54004c00887a2199f3344669c6c719a1333a3d58cd7801e⟩,
⟨333,0xdd503a01c20df06c834016009103581800ba019,43,0x63344149913030a1e98a4914810e9829fc13d814d062831d4b678d951bba18581bb0f57334266747ab0b6b003c3a54b3f967100be2890af08ea400aa036470619aa1e8c00887a2199f3344669ccd7974a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨333,0x3a01c20df06c83401600a004881ac0c005d,54,0x36d01f817fa62bc7f3054a0a9a30ec2ac8a741a843654b8a06be08b431d49ff940522084fec2d7014d2e9439207ab99b01db43be477319a1333a3d585b58e3f003c3830cd50f4433203d50ccf99a2334e66bc5480e951448578475200d92cfe59c402a805f⟩,
⟨333,0x1d00e106c83401600a003581800ba010,50,0x76a970824b44ad4b1c945e2932495c95e15b221266590c8a18c2319c6534ca5994a329e3a4c0a68464331c66407a30f441ea8667ccd119b2334e6694cd78a901dcc3be4cd219a1333a3d5871f8e952cfe59c402f8a242bc23a9002a80d9⟩,
⟨185,0xe807083641a00a003581800ba010,38,0x21d87642924529cbfd140601722988cdb0e231ea466bc6ce99a73344667c7aa1990331c00282321520268626f00a68f5116d638fc00f167f2ce2017c5120ea400aa3ef806c8e0c⟩,
⟨333,0x3841b20a103581800ba010,25,0x5300db43620c0406c52fe8159ccc7043b1bba11909ee132b28f61e9479c0f5316d60078b388a241d48015406c8e0c⟩,
⟨185,0x3a01c20d903581800ba010,28,0x224066bc0e819a719fa6688639999f1ea86640cc7000a08c84d60b7e96cb017205347060e952cfe59c402f8a242bc23a9002a80d9⟩,
⟨333,0x1c20d103581800ba010,50,0x9181380251c16b02fb8db407be1a1c21c165614c466d81de06a11c463d48cd781d01b3a669c67e99a218e6667c7a28f5433206638005046426b05bf4b658d841ea266447a98b6b1c7e007874a967f2ce2017c51215e11d4801547df00d9⟩,
⟨386,0xce883841b00d005001ac0c005d,29,0x16372e6e529c531125d18183d48cd78e4d334e6688ccf8f451ea83d445b58a241d483ef806c994e32f4652c7488e3f2cfe59c402a805f⟩,
⟨11,0x3a01c20a003581800ba010,64,0x1fbe5fe8154027b2cac2cf43d3149902ec495c41603140c1c046895e0c72333e16b886b90e1212666889128e592b64002c5480e4d24cc4d0c232198e33200608cb21921322863f4c67194d32966530ca78e9106ec3d587a999b01db43be47730e3f1d2a59fcb38805f1448578475200551f7c03640a680b9⟩,
⟨185,0x3841820a1035815006e010,28,0x300e66d822284e6335e3674cd386da33441b14ccf8567331c046c34f0f540014119021c046827b84caca3d87a533223d4c5168b6b⟩,
⟨483,0x33460e103581800ba010,48,0xade37b829486c5132a1d304c2149205da529cc4f9821301c0ce44158a62336c38583300f522aaa66bc6ce99a733443830ccf81821ea866407a98f511c7e59fc02f8a2d16d63ef806c814d1e32002c05c8a241d4859c402a801e⟩,
⟨502,0x37560e103581800ba010,47,0x4960b9f10e72e6e3fe4a870e931d22499cb2616e02aa66538c66997a32a46450c8999103222643ca4b15f12cac29885f78f5116d638fcb3f95e11f7c03640a6800b01722890752001e331a4d0c232198e03c659c402a805f⟩,
⟨504,0xff07e83c81e20e106e03401820b7050024410e060,16,0x2e885cdc92c0e9321d06538cbd191232266440c8794962cfe4d0c8479656⟩,
⟨680,0x6c8b34410007f03a41b20c105e02dc1600a0048821c0f206b02480dc052005,35,0x659c8e397490e5201885560a9f2e980d704d109950e9826100c28e0c162a23e048f19b01db43be477319a4334266747ab0a2d16d63ef87aa199f3344669c18a8376⟩,
⟨504,0x1fa0e103581800ba010,55,0x6144c3060e155816b8a4c90b63228653c74882a803f059587a88b6b1c7e3a54b3f95e11f7c03640a6934308c8006047c0b15123c3ce07a1998e03c631d4b720f571058667ccd119a7335e555ccd281f633486684cce8f5600be002c05c8a241d4859c402a801e⟩,
⟨680,0x1baacd104001fc0e907083701a00c806082f01700b70580280122079035818006e029,26,0xc289860c1c2ab02d71499216c6450ca78e9105503d585b58fbe003023e058a891e1e703d0ccc719a2334e66bc63a8f57⟩,
⟨96,0x3f81c20d803581800ba010,70,0x273054f0db4363813d860e0d7e01802d7194f21703a44cd80eda1df23b985168fbe211e3d0c7aa031518ea3d5c1bb01f8167a30445b587a802361a24a2f02a81058667ccd119a7335e555cb7219a533486684cce8f562686119000580b9003c053406c95e114483a90b3f805f1d2a38fcb388055003007d847c0b15123c3ce0cc701e3⟩,
⟨96,0x1fc0e103581800ba010,47,0x627c100887b132a2f4c0c28e0c00c066c076d0ef91dcc2dac7df00d91e32006047c0b15123c3ce0cc701e318ea5b907ab882c333e6688cd399af2aae66940fb19a4334266747ab005f001602e45120ea42ce2015400f01f8⟩,
⟨333,0x37ae26704001e40d005801c00a4010005,5,0x7fc1bdc0194c4f9821⟩,
⟨333,0x6ea84ce0fc04001e40d606802c00a4010005,23,0x629c5f9189a1fbe2f5c0a68f341e843d44cd88f5733603b6877c8ee633486684cce8f56145a28905b58fbe⟩,
⟨635,0x6df34dc0fc07c03c41d20c104081ac048008,9,0x2eb3042265460199a4334266747ab0b6b⟩,
⟨11,0xe103581800ba010,51,0x16b885c060e1c18053413d95f100c007e00bb031510583d50ccf8c7533445b90aab99a71e860060cd299af03ec4d0c232198e03c63c6400580b9162a3ce047c091e06ec3d5ccd219a1333a3d5800f167f2ce2017c51215e11d4801547df00d9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨96,0xdd503840d606002e8164092029,61,0x38702361db833f908b1a4c3f7c0820bf130a6629cc01186c219a4f7cc0e18210b5c19801a785f719320dd879a0f4219983d44cd88f5733603b6877c8ee6334266747ab0e3f003c3a9074a967f2ce2015402f8fbe01b2138c7a319901ea838302528b6b001605d80110f44333e6688cd399af⟩,
⟨185,0x10485700f806002e815008802400a0044010005,4,0xcfe02a4022802b⟩,
⟨483,0x4ce20801c00c005202000c8044014005,7,0x15801a0005030385fd40418176⟩,
⟨96,0x6ea81c206b03001740b2029,51,0xa3461380b2183a02e4c1e01e317e25fa4c54186d054c04683b585ae22825b2c63a806002ec020c2528ee606ec3cd07a10f5133623d5c71f801e2cfe59c402f8a2d14483a9002a8b6b01b2138c00580221e886638cc80f54333e6688cd399af⟩,
⟨483,0x6ea81c206b03001740b2019,33,0xe231b1c45a8b6586000c1c3d4400f15e11d483ef806c8f441c18200cb388055123c23e0cce155710580180ccf99a2334e66bccd2005f334a6684cce8f56⟩,
⟨96,0x37540e103581800ba059,29,0x14811e8e44509ef85ae03c620b040180601c1823e048f0e3f2cfe59c402f95e11d480154271800b33383d10cc80f54333e6688cd399af⟩,
⟨483,0xd3703841b00a904c81ac0c005d,16,0x29023d1c88a15201c7e59fcb38805f2bc23a9002a84e300163d109ef8f54⟩,
⟨389,0xdd503841b009f04c81ac0c005d,37,0x16cb1d2231d49c88185291e5234a490e6029023d447ab8e3f1d2a289006c802200c04410af08f44134e4f7c7aa167f00be3a90271800b2ce2015441601e3333e6688cd399af⟩,
⟨502,0x13383c41c20dc0648304132087,3,0x4504b65967f⟩,
⟨389,0x6ea81c20d804c81ac0c005d,50,0x1c3811b0cc019fc6698bf1314e6008c360d2630381c5c3d6876e030a05d841601e3219a3cd07a10f5133622dac00f0e951f7c03647a319900044269c9ef8f542cfe138c0058c7503ec3d10ccf99a2334e66bc752167100aa017c71f8f57⟩,
⟨504,0xdd5099c2000e106e036418209904801e40d606002c0124052008,23,0x53460198211134225443299a416d63ef80110f44134e4f7c7aa199f3344669c7119405334266747ab19af⟩,
⟨389,0x37540e104c81ac0c005d,47,0x579c92d911922280838aab882c100607e0b7e89690624061463a81f6134e4f7c47c091e06ec3d447ab99a41c7e59fcb38805f2bc23a9002a80d909c6002ccd299a1333a3d58cce0f541e8c00887a2199f3344669ccd78060⟩,
⟨504,0x37540e106401ac0c005d,49,0x7ad02ec1294417810418ea333071f805f2ce201547df19a5334266747ab00221e88614cc0f17f71fbe2fc4c5397f501b23d44cd88f571e843cd0cd80eda1df23b98bfd0bdd030a2dac03004e3001666407aa0f46333e6688cd399af⟩,
⟨185,0x65d841211003e01ac0c005d02a012005202000a0044010005,12,0x51a309c0590c1d017205d82528ee616d6138cc36183c⟩,
⟨96,0x1baa07081ac0c005d,77,0x16cf2d3647d88f899243234463c91f9795210045f48af95a0105e20b040180b92dc833080fc16561fbe06ec5f897ea30a6629cbfb97f52ff40c4008d0bdd0ed616b80c28060331c0088cc80f461e883d50cce199f3344669ccd299af11f024781bb0f341e843d44cd88f5733603b6877c8ee633486684cce8f5616d638fc00f167f2ce2017caf08ea400aa0364271800b⟩,
⟨185,0x70834014006b0300174032005,41,0xc81e7c6688c9099140d5e6530ca781b81d22060871f967f00be138cb2b0bef2be2298806c95e12ce218580610e0c00ac15802b78050145a2890bfd19b600c011c45b5831000160dd87520055⟩,
⟨185,0x3841a006b0300174032005,11,0x122ca3d9459017259c45120ea400aa002ccdb0060⟩,
⟨200,0x70832414206b0300174050005,32,0x1b3a116c1c800a72dc420ac08f057e066e03f49ee14590f4a66447a9801e2ce228b40058a6216d62890752005501b25fe8c0399b600c002e4b65805f⟩,
⟨389,0xe1064827013006b0300174050005,29,0x45b2dc436744158f540720029ccc8011e0afc1da02d719911ea60078271800b14c42dac5120ea400aa0364c0399b600c002e4b65805f⟩,
⟨347,0x70832413806b0300174050005,28,0x720029c08d8d9d0d1266880ad9990333e06087a213fb03ec061471f801e1d4859fcb38805509c6002cc0399b600c05b2c02f80c8⟩,
⟨389,0x99c1fa0f107083701920c10500274132060,8,0x329e3a4480493fb03ec59fcb2b16cb⟩,
⟨200,0x38419206b0300174050005,25,0xa902a405b884158f54332016b80c2815b019002e471f8e952cfe59c451215e11d4801545f7806001b22dacb65805f⟩,
⟨200,0x1c20c903581800ba028,34,0x786a128b233f46ce8a90201c667c22d953d2a403d1000b802201902c5447c091e003c3a54b3f96712bc266d85f78a6200c02dac5120ea400aa0364b65805f⟩,
⟨347,0x1c20c903581800ba004,40,0x19fa4db4ba213820d425ce06ce800f294e66880c293fb27b8667c2ce0f44000c00881bb0f511c7e0078b3f800b14c4289075217fa304266d8b2b0bef00c003645b5967100aa5b2c02f80c8⟩,
⟨502,0x3841920a004e01ac0c005d,42,0x36381820a605b503b60d9d2ed25248cd114a7333e07e47a98f511c7e0078b3f967109c62fbc53100d9301c5b2c02f84a50ac01fd024d817602b6002c0641821336c01805168b6b2bc228907520055⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨502,0x1c20c904e01ac0c005d,34,0x78885010d3c160808f057e27b807d8cc88f532ce20364c1d04a504f00c441bb00b92d96017c3f9049b02ec056c00580c8304266d80300a2d14482dac7520055⟩,
⟨200,0xe106481ac0c005d,31,0x5b500c1176933446640a53999f0b5c07e40c2945903ec02e40ad84a501905b2c7a88e3f2cfe59c402f800b17de29880300b6b14483a9002a80d9⟩,
⟨76,0x67441c209d03581800ba005,31,0x5688026020d334e5ce0189010b03046688a538c730966667c7aa03761ea238fcb3f805f00162fbc531006016d6289075200d901905164b388055⟩,
⟨80,0xce8038414009803581800ba005,36,0xd605bf42b00c731d28383005c80500bee0c40a4900df038616b83d001b806ec38fcb3f967100be28b4271800b17de29885b58a241d48015406c97fa336c01800641990⟩,
⟨347,0x19d0070834414006b0300174060005,36,0x6220a3441610cd1100078c73c0e231b3a3d187a201bb096636101bb0e3f003c3a54b3f967100be138c0058a6216d62890752005501b25fb4c2c19b600c06638cc80050⟩,
⟨386,0x66882000e106e03601a00b805002640c001c,3,0x653c3430e91⟩,
⟨389,0x1a6e0cc04a01700b70500264128079035812406e011,10,0x13c0895067420b08e010ef22083d101bb0b6b⟩,
⟨389,0x38413a06b0300174060005,36,0x333e061463919a209103a34a0093ff0304056c9c00050332001307ab0f511c7e007874a967f00be57840058a6216d6289075200d9304266d803000c80d5a5164b388055⟩,
⟨483,0x1c20a003581800ba004,33,0x3fc04ae133c6a197161c90529c63984b3333e3d10000002206ec3cd46660f511c7e59fcb38805f00162fbc5310b6b14483a9002a80d930be66d803000c8⟩,
⟨76,0xe104e81ac0c005d,34,0xa0197690304643ca5384b3292c269c4de00503320061402601e328b21ab47a88e3f1d2a59fc02f95e109c6002c5310a241d4859585f7806001b22dacb388055⟩,
⟨185,0x69bc1c20d005001ac0c005d,47,0x43c09c114061ff06364205197e07f8133cb398d4319b03498b9c17692e2c5248724010b3344529c639999f1e6a33307a98f511c7e3a54b3f967100be138c0058bef14c42dac5120ea400aa0364c2f99b600c0032005c81e3⟩,
⟨76,0x1c20d005001ac0c005d,62,0x9c88de61d263620b8b186b1a84334c4a482880e2c04101890c72334436741c800a702361db4344998e22080140cc802141e8c3d107aa00b91e700dd879a0ccc1ea266747ab0e3f003c3a54b3f967100be5784271800b14c4289075200552fda601cc2c19b61fca2fbc03000d916d6032002601e3⟩,
⟨76,0xe105001ac0c005d,22,0xad896e1ea812cc02601e31c7e59fc02f800b2cac2fbcaf88a6200c02dac51200d92bc23a90b388055⟩,
⟨11,0x7081ac0c005d,43,0x42c01115eb1ff06608cb119662b6a56d814c8f45091e38586ce99a70624668863984b3333e0cdc603004c019057c45310bef336c018000580d92bc22890b3f8ea42ce201541bb0f511eb02dac00f005f⟩,
⟨76,0x35920e105081ac0ba005,23,0x15818805e72ff415f821c19b60d4e66bc6ce99a706ec66447a98b6b003c37e83c3145927b859c4761800b⟩,
⟨76,0xe105081ac0ba005,45,0x4a5105e0a3467e0fdf334a5fa818800a70d441aa8cdb17f70b5c1a24cc7020f038811a0cc80f54333e6688026037633603b6877c8ee6334266747ab0b6b1c7e017c7620dfa0f0c35c0a2c932b27b859c4761800b⟩,
⟨76,0x7082840d605d,13,0x19a21b3a667c3538f44001e00880261459003c59c4761800b⟩,
⟨32,0x7081ac0ba004,52,0x18e62254b68801715b0008057384882a403e7c7db96732b3e5938b3e997e32cc653cb851009313e33f40079656336c34383538bca335e36746f399a700426688ccf8f4400442c5447c091e1ea22dac71f801e1bf438e0b3f96711d86002c02f804c⟩,
⟨33,0x353a0e104e82180d605d,51,0x4bf07fa943824fc3f0cbcd971a1e322b60573938e1f3e4d0c7db964e2e0a567cb26167432fc65e0cb310091e843d445b58e3f1bf438e0b3f804c1c46627ccdb16562ce23b0cb7e970a19fa34386ce801e1fc066bccd38dc10016379ccd1005f⟩,
⟨80,0xd4ee9bc4600e103c81ac0ba038,58,0xc828f3f2c8e2d343770fe714c45424bcd96fa2e343e8478c8adb15b03e7caba158f18164d0cbca164e2ce6567cb26197e32cc3cd47a10f5116d638fc6fd0e381c6859fc02606a7313e62cccdb16562ce23b0cb7e970a19fa34386ce801e1fc066bccd38dc10016379ccd1005f⟩,
⟨85,0x7f033810007e83c41b80cd05e02ec14009d,6,0x9b0138e28705938b82970a⟩,
⟨96,0x1b23d37892843a1f00db06702000fd07a83c41d80dc06802e015c0ac05002000f206b02f016007001c,25,0xb4d336e1bb87f38a622a125e6cb8d0fa11e325e5056d8ad82f483e7c79a8f421ea22dacc4f98b3336c66bcb2b1671⟩,
⟨185,0x8943380f406e02f01760b8052028013a094,3,0x50d09b29360⟩,
⟨200,0x1a9dd3788c43e00f407403901c20b104e81e40d605d,52,0x294c5b507a016910910070c9c59380017233e4b7d14d32f2837e80100e232ff466d8b7e970a2686302c5b5952032f8645ccbd805524ac563c84780212ae86394b2b0cfd1a1c367400f0fe0335e669c6e08de733440130b3f96711d86002c02f8e3f⟩,
⟨217,0x6d82300f605f02e015c0ac04e8254120087035816006c005,10,0x471999011fc070c5021380271023e048f0b6b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨217,0x1bab12506d83380fe07b037017c0bc05d82e015c0ac050027412008703c81ac0b0005,14,0x47188fe0d8e2808a11936001b21bb853108f8123c2dacbfd19b6⟩,
⟨347,0x1a9d0db06701ec0ef072838417c0bb05c02b815809d04801e40d605d,35,0x5a7c67c97382e32597cb2080d91bf4008071196fd2e140084cbe197f32f20154b2b0cfd1a1c367400f0fe0335e669c6e08de733440130b3f96711d86002c02f8e3f⟩,
⟨200,0xd4ee9bc4621f007a03a01c20b104e81e40d605d,54,0x9e3974c2d465018b6a0cf929505c64bbe8e411f42056c064171a1c68388cb7e970a1f7c64249a18c0d18162daccbe193c32f66538cbe805524ac563c84780212ae86394b2b0cfd1a1c367400f0fe0335e669c6e08de733440130b3f96711d86002c02f8e3f⟩,
⟨96,0x353ba6f0f8038416209d03c81ac0ba038,57,0x165d2e7003649c30fa1017237b8a6a15c71e3203200300dfa1c7038d001006a7313e66d8b7e970a32124d0c6068c0b16d65480cbd997c32fe65e402a92562b1e423c010957431ca0140b2b0cfd1a1c367400f0fe0335e669c6e08de733440130b3f96711d86002c02f8e3f⟩,
⟨96,0x1a9dd37838416209d03c81ac0ba038,29,0x196400c065f002a92562ae8563c71f967f00be013067e8d0e1b3a0078b2b0fe0335e669c6e08de7334459c4761800b211e0084c728050⟩,
⟨185,0x6a741d20e105802740d605d,24,0x1b4a50186f80f511bf459fcb388ec30098388c7f019af334e37046f396fd19fa34386ce99a2003c002c02f8021⟩,
⟨96,0xd4ee9bc1c209d03c81ac0ba038,43,0x50b4a42136029323f0c9c7163000aa5938cbd197332c46584ad915aa01720180c8a18e531be01407a10e3f2cfe013071196562ce23b0cb7e970a19fa34386ce801e1fc066bccd38dc10016379ccd1005f⟩,
⟨185,0x1a9d07081e00d605d,26,0x7d6967d2eb258ac5f80fb716d638fc71c167f2ce23b0c711970a19fa34386ce801e1fc066bccd38dc10016379ccd1005f⟩,
⟨200,0x34dc23108c04001fa0f106e036019a0c105c028013a0870358160040005,10,0x86105cc038616809198b6b211e66407aa18d9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<101 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x8601080208040007e00f801e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e0098012802400460088010001d0038006c00d00190030005c00b00150028004c00900110020003c007000d001800280048008000e00180028004000600080008000 else (if page<2 then 0x11402240440087010c0214042008301040204040007f00fa01f003d807a00f201e003b807600ea01cc039007100e001bc037006d00d801ac0a6806900d0019c033006500c8018c031006100bc017402e005b00b4016402c005700ac0150029805200a2013c027004d009601280248048008e01180228044 else 0x19c033406600cb0194032406380c6018a031006180c20182030005f80bd017802ec05d00b8016e02d805a80b3016402c405800af015c02b405600ab219a02a805480a8014e029805280a40146028805080a0013e027804e809c0136026804c8098012e025804a8094012602480488090011e0234046008b)) else (if page<4 then 0x2220440087810e021a043008581090210041c08301050208007c08181020202040007f80fe01fa03f007d80fa01f203e007b80f501e803cc07900f001de03b807680ec01d603a807480e801ce039807280e401c6038807080e001be037806e80dc01b6036806c00d701ac035406a00d301a4034406800cf else (if page<5 then 0x2a605480a8014f029c05300a5814a029205200a38146028a05100a181420282050009f813e027a04f009d813a027204e009b8136026a04d00998132026204c0097812e025a04b0095812a025204a00938126024a049009181220242048008f811e023a047008d811a0232046008b8116022a04500898112 else 0x32c06540ca0193032406440c8018f031c060c0c6818c031606280c48188030e06180c20181030005fc0bf017d02f805ec0bd017902f005dc0bb017502e805cc0b9017102e005bc064016e02da05b00b5816a02d205a00b3816602ca05900b1016102c0057c0af015d02b805680ac815802ae05580aa8154))) else (if page<9 then (if page<7 then 0x3ae07580ea81d403a607480e881d0039e07340e601cb039407240e401c7038c07140e201c3038407040e001bf037c06f40de00be037406e40dc01b7036c06d40da01b3036406c40d801af035c06b40d601ab035406a40d401a7034c06940d201a3034406840d0019f033c06740ce019b033406640cc0197 else (if page<8 then 0x440087c10f021d0438086c10d02190430085c10b0215042608481088210041e0838106020b041408241040207040c08141020203040408000ff81fe03fa07f00fd81fa03ee07d40fa01f303e407c40f801ef03dc07b40f581ea03d207a00f381e603ca07900f101e103c007780ee81dc03b607680ec81d8 else 0x4c0097c12f025d04b8096c12d025904b0095c12b025504a8094c129025104a0093c127024d0498092c12502490490091c12302450488090c1210241048008fc11f023d047808ec11d0239047008dc11b0235046808cc1190231046008bc117022d045808ac11502290450089c11302250448088c1110221)) else (if page<10 then 0x5460a8815082a0053e0a7814e829c05360a6814c0296052a0a50149829205220a40147828e051a0a30145828a05120a201438286050a0a10141828205020a0013f827e04fa09f013d027904f009dc13b027504e809cc139027104e009bc137026d04d809ac135026904d0099c133026504c8098c1310261 else (if page<11 then 0x5c80b8c17102e105c00b7c16f02dd05b80b6c16d02d905b00b5c16b02d505a80b4c16902d105a00b3c16702cd05980b2c16502c905900b1c16302c505880b0c16102c105800afc15f02bd05780aec15d02b905700adc15b02b505680acc15902b105600abc15702ad05580aac15502a9054e0a9815282a4 else 0x6480c8c191032106400c7c18f031d06380c6c18d031906300c5c18b031506280c4c189031106200c3c187030d06180c2c185030906100c1c183030506080c0c181030106000bfc17f02fd05f80bec17d02f905f00bdc17b02f505e80bcc17902f105e00bbc17702ed05d80bac17502e905d00b9c17302e5)))) else (if page<18 then (if page<15 then (if page<13 then 0x6cc0d941b2036306c40d841b0035f06bc0d741ae035b06b40d641ac035706ac0d541aa035306a40d441a8034f069c0d341a6034b06940d241a40347068c0d141a2034306840d041a0033f067c0cf419e033b06740ce019b033506680ccc199033106600cbc197032d06580cac195032906500c9c1930325 else (if page<14 then 0x74c0e941d203a307440e841d0039f073c0e741ce039b07340e641cc0397072c0e541ca039307240e441c8038f071c0e341c6038b07140e241c40387070c0e141c2038307040e041c0037f06fc0df41be037b06f40de41bc037706ec0dd41ba037306e40dc41b8036f06dc0db41b6036b06d40da41b40367 else 0x7d00f9c1f303e507c80f8c1f103e107c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd07980f2c1e503c907900f1c1e303c507880f0c1e103c107800efc1df03bd07760ee81dc83b8076e0ed81da83b407660ec41d803af075c0eb41d603ab07540ea41d403a7)) else (if page<16 then 0x850109c21304250848108c21104210840107c20f041d0838106c20d04190830105c20b04150828104c20904110820103c207040d0818102c20504090810101c20304050808100c201040108000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e9 else (if page<17 then 0x8da11b0235846a08d211a0233846608ca1190231846208c2118022f845e08b8116422c045708ac115422a045308a41144228044f089c1134226044b089411242240447088c110c2210441088010fc21f043d087810ec21d0439087010dc21b0435086810cc2190431086010bc217042d085810ac2150429 else 0x96412c425804af095c12b425604a90950129c25304a50948128c25104a10940127c24f049d0938126c24d04990930125c24b04950928124c249049109201238246848c091412242438486090a121024184820902120023f847e08fa11f023d847a08f211e023b847608ea11d0239847208e211c0237846e))) else (if page<21 then (if page<19 then 0x9e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e300fc138827084e009be137826e84dc09b613680e704d909b0135c26b04d509a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c50988130c26104c1098012fc25f04bd097812ec25d04b9097012dc25b04b4 else (if page<20 then 0xa6414c4298052f0a5c14b4296052b0a5414a429405270a4c149429205230a441484290051f0a3c147428e051b0a34146428c05170a2c145428a05130a241444288050f0a1c1434286050b0a14142428405070a0c141428205030a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427a04f3 else 0xae415c42b8056f0adc15b42b6056b0ad415a42b405670acc15942b205630ac415842b0055f0abc15742ae055b0ab415642ac05570aac15542aa05530aa415442a8054f0a9c15342a6054b0a9415242a405470a8c15142a205430a8415042a0053f0a7c14f429e053b0a7414e429c05370a6c14d429a0533)) else (if page<23 then (if page<22 then 0xb6616c82d885b00b5e16b82d685ac0b5616a82d485a80b4e16982d285a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca05930b2416442c8058f0b1c16342c6058b0b1416242c405870b0c16142c205830b0416042c0057f0afc15f42be057b0af415e42bc05770aec15d42ba0573 else 0xbe817cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dd0bb8176c2ed05d90bb0175c2eb05d50ba8174c2e905d10ba0173c2e705cd0b98172c2e505c90b90171c2e285c40b8617082e085c00b7e16f82de85bc0b7616e82dc85b80b6e16d82da85b4) else (if page<24 then 0xc6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c36186830c86180c2e185830a86140c26184807b06110c20183c307060d0c18182c30506090c10181c30306050c08180c30106010c0017fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f5 else 0xce819cc33906700cde19b8336866c0cd619a833486680cce199833286640cc6198833086600cbe197832e865c0cb6196832c86580cae195832a86540ca6194832886500c9e1938326864c0c96192832486480c8e191832286440c86190832086400c7e18f831e863c0c7618e831c86380c6e18d831a8634))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then 0xd6e1ad835a86b30d641ac435706ad0d581aac35506a90d501a9c35306a50d481a8c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c34506890d101a1c34306850d081a0c34106810d0019f833e8eb40cf819ec33d06790cf019dc33b0675 else (if page<27 then 0xdf61be837c86f80dee1bd837a86f40de61bc837886f00dde1bb437606eb0dd41ba437406e70dcc1b9437206e30dc41b8437006df0dbc1b7436e06db0db41b6436c06d70dac1b5436a06d30da41b4436806cf0d9c1b3436606cb0d941b2436386c60d8a1b1036186c20d821afc35e86bc0d761ae835c86b8 else 0xe761ce839c87380e6e1cd839a87340e661cc839887300e5e1cb8396872c0e561ca839487280e4e1c9839287240e461c8839087200e3e1c7838e871c0e361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c2838487080e0e1c1838287040e061c0838087000dfe1bf837e86fc)) else (if page<29 then 0xefa1df03bd877a0ef21de03bb87760eea1dd03b987720ee21dc03b7876e0eda1db03b5876a0ed21da03b287640ec61d883b087600ebe1d783ae875c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873c else (if page<30 then 0xf7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d187a20f421e803cf879e0f3a1e703cd879a0f321e603cb87960f2a1e503c987920f221e403c7878e0f1a1e303c5878a0f121e203c387860f0a1e103c187820f021e003bf877e else 0xffc1ff43fe07fb0ff41fe43fc07f70fec1fd43fa07f30fe41fc43f807ef0fdc1fb43f607eb0fd41fa43f407e70fcc1f943f207e30fc41f843f007df0fbc1f743ee07db0fb41f643ec07d70fac1f543ea07d30fa41f443e807cf0f9c1f343e587ca0f921f203e387c60f8a1f103e187c20f821f003df87be))) else (if page<34 then (if page<32 then 0x108020fc41f083d107820ec41d0839107020dc41b0835106820cc4190831106020b8416882c105620a84140827104c2094412082310442084410081f103c207440e081b1034206440c0817102c205440a081310242044408080f101c2034406080b101420244040807100c201440208031004200440007ff else (if page<33 then 0x11062208440887f10fc21f443e087b10f421e443c087710ec21d443a087310e421c4438086f10dc21b4436086b10d421a4434086710cc2194432086110c0217c42f085d10b8216c42d085910b0215c42b085510a8214c429085110a0213c427084d1098212c42508491090211c42308451088210c4210841 else 0x118a231046188c21182230045f88be117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a21142228044f889e113a227044d88991130225c44b08951128224c44908911120223c447088d1118222c4450888110e22184428884)) else (if page<35 then 0x120a241048189021202240047f88fe11fa23f047d88fa11f223e047b88f611ea23d047988f211e223c047788ee11da23b047588ea11d223a047388e611ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca1192232046388c6 else (if page<36 then 0x128c25144a20943128425044a0093f127c24f449e093b127424e449c0937126c24d449a0933126424c4498092f125c24b4496092b125424a44938926124a249049189221242248048f891e123a247048d891a1232246048b8916122a2450489891212222440487890e121a2430485890a121224204838906 else 0x131626284c48988130e26184c28984130626084c0097f12fc25f44be097b12f425e44bc097712ec25d44ba097312e425c44b8096d12d825ac4b4096712cc25944b2096312c425844b0095f12bc25744ae095b12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094b129425202220947)))) else (if page<43 then (if page<40 then (if page<38 then 0x1398272c4e509c91390271c4e309c51388270c4e109c1138026fc4df09bd137826ec4dd09b9137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a913500a5c4d389a6134a26904d189a21340267c4cf099d133826684cc8998132e26584ca8994132626484c88990131e26384c6898c else (if page<39 then 0x1418282c5050a091410281c5030a051408280c5010a01140027fc4ff09fd13f827ec4fd09f913f027dc4fb09f513e827cc4f909f113e027bc4f709ed13d827ac4f509e913d0279c4f309e513c8278c4f109e113c0277c4ef09dd13b8276c4ed09d913b0275c4eb09d513a8274c4e909d113a0273c4e709cd else 0x1498292c5250a491490291c5230a451488290c5210a41148028fc51f0a3d147828ec51d0a39147028dc51b0a35146828cc5190a31146028bc5170a2d145828ac5150a291450289c5130a251448288c5110a211440287c50f0a1d1438286c50d0a191430285c50b0a151428284c5090a111420283c5070a0d)) else (if page<41 then 0x151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f8a7d14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d152e29ac5350a6914d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a5114a0293c5270a4d else (if page<42 then 0x159c2b345660acb15942b245640ac7158c2b145620ac315842b045600abf157c2af455e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf155c2ab45560aab15542aa45540aa7154c2a945520aa315442a845500a9f153c2a7454e0a9b15342a6454c0a96152a2a505498a92152208045478a8e else 0x16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae515c82b8c5710ae100a001805700adf15bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf))) else (if page<46 then (if page<44 then 0x169a2d305a58b4a16922d205a38b46168a2d0c5a10b4116802cfc59f0b3d16782cec59d0b3916702cdc59b0b3516682ccc5990b3116602cbc5970b2d16582cac5950b2916502c9c5930b2516482c8c5910b2116402c7c58f0b1d16382c6c58d0b1916302c5c58b0b1516282c4c5890b1116202c3c5870b0d else (if page<45 then 0x171c2e345c60b8b17142e245c40b87170c2e145c20b8317042e045c00b7f16fc2df45be0b7b16f42de45bc0b7716ec2dd45ba0b7316e42dc45b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5309542d405a78b4e else 0x179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176c2ed45da0bb317642ec45d80baf175c2eb45d60bab17542ea45d40ba7174c2e945d20ba317442e845d00b9f173c2e745ce0b9b17342e645cc0b97172c2e545ca0b9317242e445c80b8f)) else (if page<48 then (if page<47 then 0x181e30386068c0c181630286048c08180e30186028c04180630086008c0017fe2ff85fe8bfc17f62fe85fc8bf817ee2fd85fa8bf417e62fc85f88bf017de2fb85f68bec17d62fa85f48be817ce2f985f28be417c62f885f08be017be2f785ee8bdc17b62f685ec8bd817ae2f585ea8bd417a62f485e88bd0 else 0x189e31386268c4c189631286248c48188e31186228c44188631086208c40187e30f861e8c3c187630e861c8c38186e30d861a8c34186630c86188c30185e30b86168c2c185630a86148c28184e30986128c24184630886108c20183e307860e8c1c1836306860c8c18182e305860a8c14182630486088c10) else (if page<49 then 0x191e32386468c8c191632286448c88190e32186428c84190632086408c8002c6077c63f0c7d18f631e863c8c7818ee31d863a8c7418e631c86388c7018de31b86368c6c18d631a86348c6818ce31986328c6418c631886308c6018be317862e8c5c18b6316862c8c5818ae315862a8c5418a631486288c50 else 0x19a0333c6670ccd1998332c6650cc91990331c6630cc51988330c6610cc0197e32f865e8cbc197632e865c8cb8196e32d865a8cb4196632c86588cb0195e32b86568cac195632a86548ca8194e32986528ca4194632886508ca0193e327864e8c9c1936326864c8c98192e325864a8c94192632486488c90)))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then 0x1a2434446880d0f1a1c34346860d0b1a1434246840d071a0c34146820d031a0434046800cff19fc33f467e0cfb19f433e467c0cf719ec33d467a0cf319e433c46780cef19dc33b46760ceb19d433a46740ce719cc33946720ce319c433846700cdf19bc337466e0cdb19b4335c66b0cd519a8334c6690cd1 else (if page<52 then 0x1aa435446a80d4f1a9c35346a60d4b1a9435246a40d471a8c35146a20d431a8435046a00d3f1a7c34f469e0d3b1a7434e469c0d371a6c34d469a0d331a6434c46980d2f1a5c34b46960d2b1a5434a46940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a0d13 else 0x1b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a86b48cd91ace35946b20d631ac435846b00d5f1abc35746ae0d5b1ab435646ac0d571aac35546aa0d53)) else (if page<54 then 0x1bb0375c6eb0dd51ba8374c6e90dd11ba0373c6e70dcd1b98372c6e50dc91b90371c6e30dc51b88370c6e10dc11b8036fc6df0dbd1b7636e86dc801e1b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36982440da41b4636886d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d94 else (if page<55 then 0x1c34386470c0e171c2c385470a0e131c2438447080e0f1c1c38347060e0b1c1438247040e071c0c38147020e031c0438047000dff1bfc37f46fe0dfb1bf437e46fc0df71bec37d46fa0df31be437c403a0def1bdc37b46f50de91bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd9 else 0x1cae395872a8e541ca639487288e501c9e39387260e4b1c9439247240e471c8c39147220e431c84390471f8e3e1c7a38f071d8e3a1c72017c0260021017238e071b8e36001638d471a0e331c6438c47180e2f1c5c38b47160e2b1c5438a47140e271c4c38947120e231c4438847100e1f1c3c387470e0e1b))) else (if page<59 then (if page<57 then 0x1d403a7c74f0e9d1d383a6c74d0e991d303a5c74b0e951d283a4c7490e911d1e3a387460e8a1d123a207438e861d0a3a107418e821d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239c07370e6d1cd839ac7350e691ccc39947318e621cc2397c72f00b41cba396c72d0e58 else (if page<58 then 0x1dc63b887708ee01dbe3b7876e8edc1db63b6876c8ed81dae3b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b287648ec81d8e3b187628ec41d863b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb31d643ac47580eaf1d5c3ab47560eab1d5405447530ea51d483a8c7510ea1 else 0x1e463c887908f201e3e3c7878e8f1c1e363c6878c8f181e2e3c586dc0f141e263c487888f101e1e3c387868f0c1e163c287848f081e0e3c187828f041e063c087808f001dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee81dce3b987728ee4)) else (if page<60 then 0x1ed03d9c7b30f651ec83d8c7b10f611ec03d7c7af0f5d1eb83d6c7ad0f591eb03d5c7ab0f541ea63d487a88f5003763d3c7a70f4d1e983d2c7a50f491e903d187a28f441e843d047a0006a02143ce479c0db61e6c07b079a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f24 else (if page<61 then 0x1f4c3e947d20fa31f443e847d00f9f1f3c3e747ce0f9b1f343e647cc0f971f2c3e547ca0f931f243e447c80f8f1f1c3e347c60f8b1f143e247c40f871f0c3e147c20f831f043e047c00f7f1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db40788f6c011c3dac7b50f69 else 0x1fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd21fa23f407e78fce1f9a3f307e58fca1f923f207e38fc61f8a3f107e18fc213423f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf1f5c3eb47d60fab1f543ea47d40fa7)))) else (if page<68 then (if page<65 then (if page<63 then 0x204e40988129024204640888109020203e407880e901c2036406880c9018202e405880a9014202640488089010201e4034806100b201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd43fa07f38fe6 else (if page<64 then 0x20d0419c833106520c8418c831106120c0417c82f105d20b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d2098412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b1035206840cc8189030205e40b8816902c205640a88149028 else 0x215242a085390a6214a429085190a22142428084f909e213a427084d909a2132426084b9096212a4250849909221224240847908e211a423084510892110421c84310852108420c8411081210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac8351069)) else (if page<66 then 0x21d843ac87510e921d0439c87310e521c8438c87110e121c0437c86f10dd21b8436c86d10d921b0435c86b10d521a8434c86910d121a0433c86710cc2194432486410c7218c431486210c32182430085f90be217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae215a42b085590aa else (if page<67 then 0x225a44b0895912a225244a08939126224a449089191222242447c88f111d2238446c88d11192230445c88b11152228444c88911112220443c887110d2218442c88511092210441c88311052208440c8811101220043fc87f10fd21f843ec87d10f921f043dc87b10f521e843cc87910f121e043bc87710ed else 0x22de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a0113f227c44f489e113b227444e489c1137226c44d489a1133226444c4897912e))) else (if page<71 then (if page<69 then 0x235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0233e46788ce919c233646688cc9198232e46588ca9194232646488c89190231e46388c6918c231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b89170 else (if page<70 then 0x23de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e023be47788ee91dc23b647688ec91d823ae47588ea91d423a647488e891d0239e47388e691cc239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c88d891b0 else 0x245e48b8916922c245648a89149228244e48989129224244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210241e4838906920c241648289049208240e4818902920424064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f0)) else (if page<73 then (if page<72 then 0x24e249c0937926e24da49b0935926a24d249a0932926424c64988930926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c249649249241247248c4914922124324844904920123f247c48f491e123b247436d491c9238246e48d891a9234246648c89189230 else 0x25624ac095792ae255a4ab095592aa25524aa095392a6254a4a9095192a225424a8094f929e253a4a7094d929a25324a6094b9296252a4a50949929225224a40947928e251a4a30945928a25124a209439286250a4a10941928225024a0093f927e24fa49f093d927a24f249e093b927624ea49d09399272) else (if page<74 then 0x25e24bc097792ee25da4bb097592ea25d24ba097392e625ca4b9097192e225c24b8096f92de25ba4b7096d92da25b24b6096b92d625aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b2 else 0x26624cc0997932e265a4cb0995932a26524ca09939326264a4c90991932226424c8098f931e263a4c7098d931a26324c6098b9316262a4c50989931226224c40987930e261a4c30985930a26124c209839306260a4c10981930226024c0097f92fe25fa4bf097d92fa25f24be097b92f625ea4bd097992f2))))) else (if page<88 then (if page<81 then (if page<78 then (if page<76 then 0x26e24dc09b7936e26da4db09b5936a26d24da09b3936626ca4d909b1936226c24d809af935e26ba4d709ad935a26b24d609ab935626aa4d509a9935226a24d409a7934e269a4d309a5934a26924d209a39346268a4d109a1934226824d0099f933e267a4cf099d933a26724ce099b9336266a4cd09999332 else (if page<77 then 0x27644ec49d813af275c4eb49d613ab27544ea49d413a7274c4e949d213a327444e849d0139f273c4e749ce139b27344e649cc1397272c4e549ca139327244e409c7938e271a4e309c5938a27124e209c39386270a4e109c1938227024e009bf937e26fa4df09bd937a26f24de09bb937626ea4dd09b99372 else 0x27e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c44f849f013df27bc4f749ee13db27b44f649ec13d727ac4f549ea13d327a44f449e813cf279c4f349e613cb27944f249e413c7278c4f149e213c327844f049e013bf277c4ef49de13bb27744ee49dc13b7276c4ed49da13b3)) else (if page<79 then 0x286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d1419282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f3 else (if page<80 then 0x28e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945800aa515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435 else 0x296852cca5914b1296052bca5714ad295852aca5514a929505298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a9474))) else (if page<84 then (if page<82 then 0x29e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5 else (if page<83 then 0x2a6a54d0a9995322a6254c0a97952e2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f5 else 0x2aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b9536)) else (if page<86 then (if page<85 then 0x2b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb9576 else 0x2bec57d4afa15f32be457c4af815ef2bdc57b4af615ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b6) else (if page<87 then 0x2c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f7 else 0x2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc85988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b28964f2c9c5934b26164b2c945924b2416462c8a5910b2196422c825900b1f963e2c7a58ecb1d1639)))) else (if page<94 then (if page<91 then (if page<89 then 0x2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d else (if page<90 then 0x2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd else 0x2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe)) else (if page<92 then 0x2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e else (if page<93 then 0x2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e else 0x2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be))) else (if page<97 then (if page<95 then 0x307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe else (if page<96 then 0x30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e else 0x317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e)) else (if page<99 then (if page<98 then 0x31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be else 0x327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe) else (if page<100 then 0x32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e else 0x19b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 57, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6457) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6583, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank50270) j)) : ∀ i<6457, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
