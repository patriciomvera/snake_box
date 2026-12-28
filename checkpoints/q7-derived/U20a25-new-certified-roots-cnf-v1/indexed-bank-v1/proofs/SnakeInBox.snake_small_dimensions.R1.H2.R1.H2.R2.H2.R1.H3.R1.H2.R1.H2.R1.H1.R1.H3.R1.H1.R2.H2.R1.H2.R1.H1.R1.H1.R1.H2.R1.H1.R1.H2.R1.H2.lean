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
    let pair : Nat × Nat := if page<101 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0603378a010703bc042510030906025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f090102110803110e050c140b0d070302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be0186020101830101760e59030130ff02d11078061a4d070101e0100807040201f008040341050131ba1f200908703c070136bb0408250f2533070104b43284380c022806016e0c020424050103ad010503a9010503a038040321050130a303b357201d050101802d13031d181c070133d001801a030102e9019e2e31e1180809372024190b01314f1803010c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a0502255b02021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,507) else (if page<2 then (0x328c08670303202002021c0102300103101002020c0102380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020d0210010e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12040735b90210010707060301e007090b040401bd01d70713040501d709110a0441060201d7190b04033e060203d92fcc018d305001840c1108052d329c018d3001cf050a12010e11300c0236d703240428250602348467104039050432c302eb7c070e03102f080301c11e11010e050304872f8603b240280504049d2ebc03ee100f071a0719090433df01f808110721060201c030020501af30110f031e060230a102bb01801f10410603318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a40201018090201a50a2608020208070c0903070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d03150702019f182028040301c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090204872f8503b3231d1430070303c4041c19040330c0019f101107191008070a2f140318150c100230e002cb20510f07290703018732ff38019f09110e082109042f8501eb04400c307f0901030420100d0402e933b40c022c300f0a07020e0b041c0f11030d0f060332dc01c0160a10010e070303c520020518031d070c0903050800,577) else (0x1c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301c11621030401c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c35080303c0042510040331863b040801991c0c070301c01b210309050301c11f180705030c07012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0101e01008073c05023801022020020218010230010310100202080102308601c01b21070188060333e5091728030185060331c604170918070f79080333e50642030e7706033c01031c01030c01032f8502b301e11e08050301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b08320807150305070901060101318a018008391f1816070202a101a916320107100313090201b7180828040332c4018040270721060333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c0390610040301c12e09070f050201c0200f10030c06025b019d329b7c11180603019f2138030501c020180708070507013c0102039d300c032404050700,539))) else (if page<4 then (0x6237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050232fc0180610a054b060230871b028301804e12100146090201e10a0c083c050233d16122030333fe07020e040501a708020707020f070334b30186020635b20712010e050301e0100b0404032d32cf018060220138070232fc0180611b0c050301d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050233fb300801c7040301af08093f040301e333c620205009112e080301cf210b0420050331c61b213807180818080301c0270a0e040332c701af0f030534ab0186020635aa07083a040401af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d08030418060236ff010806190504019d5b30e672020c2f180f0a100b0333b62f091728034620080502bb01af14030602bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c41030401c01b21030401c0201c03040301e11c020432d001db1012020c0c050800,563) else (if page<5 then (0x338450204709172807022e2d33af01803e061427080201f92f8503ea0921050301c10e12030301e302a42f8502d80192200a070333c6112f0a0707031e08100609081b0204011e1202060a18191705022f8502b301b7092f050336d7071110012e06032d33fb01b73018050333ac097603020211070301c0011f010e0503039d050a31040436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0336ef1001070729060301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb0188210704019f22020501b70a200304018e1130030533b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709040301e32d01f72f850494120507080201c0011622040301c0011f18040436e3380505120106070204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0237820c2c0202050236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b5039533020820030f050900,595) else (0x348512080711050331b80180400116090f07022e33e77606041706042d33f901af05080410010e090401ef010801bd2001b608120807120e090230a402f1017930050302a301af3003043008018503050f0622030401da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050401c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301c01f19030430fc0190085808070321080101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c0c09030536da1104031c2506020c038408020b02151e13090236da28020636fa081904060e060230e0038c01020c091b130a0c1f0b0130bd029918030c15040b0c091803161c133810022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f181906034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070101bb140c240402038c0441060e07060236da2503350403601f03060b0c21070332a55940241b091803180901039538040612030315080104872eea1c03a90188050231b8019f18030431e740300e0a1806030189018734c80206061711080332d458680f04033001cf12120c30060201e0130c032d05022008781f2814050700,588)))) else (if page<9 then (if page<7 then (0x1e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c06035b34d60702077e0a20080231865b20083d1b060231865b200838061a070231b83740490403318a0180083817050232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e9404128060232a4200180410f0f050c08022fac6401a8183f18110e321808330c0131b87a060859050201f92f8503b3372a050201b43293441b1205022f33e21a10191106025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f04042f853f02fc26090504030c0903041806032d33a4028408384f010207180a04030c0903150706032d33b12801c80f09100b04190a02319360206711050231f32070082b050101805b150c030917070236da301d0328050103ad30ce3017100801a0070230a502f16011013e060232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c2006021f01402830050332f003a64107142406032f8502b30180030531b87a064017050301b728081824050600,600) else (if page<8 then (0x338c048a020f07050407050e0a011001d0100e010504060a090101bd4101180402019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060101b1020e020d053c07020291022e020805051c080230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050102b11f0830221c66070133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c1304032ef1029544201807030c0d1c0a0235a90838510f0502368f381f060a5c060132fc6b1040260503104021050f050233a3045d0a0557060102b343020402db1b3d41040201b632fc2040180f13070202f63d380952050101b42d5a2f338c08403d06510a0102ba33bd145324050202a7319510085e165007012e2d30fc03b33806064f080133d1610f0c4b050133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d0202d231d8107e2205022d34aa04018301072107022d34b2042054111f070235a60b010705050336da0c09031c050235a9083860040333a34c030c1018060232fc0180610a05130602028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d33f25a1c09060333d1220278040f060236de1d020536e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341050800,617) else (0x1bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020a03040506071110050306013b1630140101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c020020401cf111e030301c038020401e018060111050102d7502806010504061210060b00,411))) else (if page<10 then (0x2b301c0020602cf0408165a1006020e0220190c04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b01018008170e0a510807010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b02019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e08320107071f080201c0011f18070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05021001e10707090712070130010220200202100102380103180802021e0103060210070400,515) else (if page<11 then (0x1af12020501c0013003042d33a95001af111001200e09035b34ab0801c0040433df01dd020601a7080623040501af300811040401c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c142106022eea1b02bb166a1f4110080235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a8100a0e050332d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0404019f111001200e10070232f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e051306055a03d50807050407070301b70a3803044601ed01a611291906050c080a00,569) else (0x36cc4d1f0203040d07010838020262010320180202300103101002023001031008080301400103200206030120100f077d050240010320040202020204030131b108473f0402201f0202300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060232d301a70821080711070230fe03d20f3a040330df039b2908110503019d31a9724e2e0a060330fe03d20f3204042d31d602a301c0040530a402a301be0230050402a301c0012f0805032d3294038d0742050401c03001070721060101c0300807031e0601028e32c637087e3b060332934030080c05022d33a95001a80711100f20090333ae297738040433ae29018827040401b70a2618040335ad7e12070920060f051c080b00,478))))) else (if page<18 then (if page<15 then (if page<13 then (0x32119040f24060103af010503aa010503a7010503a20105039f0105039b01050c02222030050401a040100807030c07040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e0602039b2907090805020187339f380186210811070336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050401c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0101e0130507052b06025b32f5107e3b050333ef0f071208071917080230a403e102380710060201c0012e030432f004b7020536ef380709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060133ef0f07120f191f070201f00807030213060235901d04387f070218080336ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010134b208512d62050103ad02040847050232a91d42030210100202180103080840030120023e03013808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c02070d090800,487) else (if page<14 then (0x36eb010603ad010603a8010603a5010603a00106039d01060398300c0309050202fd31d37e03040809111d110203180d01542b030608030904140901348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049201010180010160010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020003860d010202033030080131f3120e3e3a260601039f29040f240a0600,455) else (0x1c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e070133d1610f180402027e6010020d0603018060100c03050302bd60120306028e01801f020a020109080232d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b020536e60c24110309180c0800,417))) else (if page<16 then (0x31b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a0130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23071701110e0b00,413) else (if page<17 then (0x201914d030a1202040809012eac03b337400907060101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060132f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e0302019e329f09681805023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f1107017a06082513211710080130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041156f0408100800,557) else (0x4330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090230861b02d801823018060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e010915090101bd330f03021306012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030132bb7010124e1f09013709022f8501eb0180601f0903062f090233946d13601f03152908022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050402a13220071701153a20100a0233fe070920040433fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e03010180610a050f30060201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e05022f8502bb019f241d17060233af01034001032008020201bd120e0a18050302060202040408110400,479)))) else (if page<21 then (if page<19 then (0x1bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b09022f8502a26977110f10070201e32d34c7071148060360019b042216210603328f201030061d020517070a024028170505180605080101be1d021c010207070201c02018070302140700368f01010180010104872f8503cb0f065a060131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f0703101040030134b3770e1b3f050120010310023e03012001031004020202023c03011b03cc021c10053b07015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030101ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f020333980104329118370303019d2f8603ad022b40060220200202339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a96707092005012f8501db3001c00f063b070201f00f05051e191f110800,473) else (if page<20 then (0x1a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060132d42501b221070502018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e0101100101380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b0133ef0140410311270702038c0441060e07060236fc1d020633a40287018c1c02160309120309140c00,433) else (0x329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901a042018036071809011f01210d014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280901050108090232f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e160900,438))) else (if page<23 then (if page<22 then (0x1c021180204050101b90720190602060101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f043030230a3038a02022505022eef03902303022eef02ea20200905022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f070133d6126e0301121b53030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0180711040201e01f020501f80703020c30060101d8081f060a2006022eea01ce7c4450012c1a29090133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a307700502019d329118106705022eac03a31027040303a310081f40050210081f3010050230a303a211081f310f1908012f85028b43250b370e083f0306080c0230fa5f202009050630b765202003183f0a07180a01018a31d502d2380199050230a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a040340090773040301c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d020103180c00,538) else (0x20e0202040c30030133d010413d232f060130a17201e8093f2246070201ff061220040234c2087803030851271f040234b3770f131628060132be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f0402400102082002012f8602b2018040010e111f080134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a64838060301b70a020401b709011618050210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f850104432eac048a03032eef03bb4f030320200202201808030132d65710461338060201c1010501c0010e08210502338c03f301160404318a018d330f080a17070202be2e32cb437a160602019d5a2eac028b01c03f06042f85028b01c0013e111007022f8602a3101c018b1d2b090709016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b70426170304190800,500)) else (if page<24 then (0x2b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c020434d43503091805012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d403700760060135b2084837065206012d32cf01f80711014e070101fb0411074805015a33d77908070907410801028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d4516e030333e767020432f5304f1f040335bf010434e8010433a567070140050120010308023e030101ff030e13040220010308043c030101f80106121e05023385403e0a180502348101042f33d4019a03032001030810020230a102d84318081f190f30190a00,415) else (0x3883c0311040231b60401830e100501028e339c0f09072005230d2102400d0d012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f030501806f10060338060230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc611e011b0700,430)))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then (0x1e01f020501fe0105040830060133ac067d1f040101c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b040304390601200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db018003012ef102d92018077d06012ef102d50438070503308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01f020501fc0303060830060102d22f8501fd0180631704072d090101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09150601039d0105039801050394010503900105038d3c0311101c0600,480) else (if page<27 then (0x19d31910180403f050401c1023c030433cd450f0a1312380a080335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e090701308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d231f080135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd28077305012f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e010504381e0700,529) else (0x180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f09010707020180601f0309053007010180601f03060b06020180601f060b01022d080101b543319742021c1f1108032d33e9601f030e07290801018901b532ac4808304e31080232ac01804708302106010180400b34031e0601019d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f060202bf019c31d43c4f3009070232ac01804708350503432fe001dd4f0a271a150a073f050c030180403f0302040602019d31910180404503180701318a01800e290a20060234eb3f0808317f0603018041023c040334881b023c5f200a0702018040013e040433b301ff212136103007040180411e2005050301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a11090103f031bf3c4749050232e102c90801884105025a33a23c2522050330e60180063d0419060235af3c4738110502019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f300905037302018b062d050434b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c03f0a0710200800,595))) else (if page<29 then (0x20e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040232b80908460402404002022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b30204329c06020402043703032eef03bb020432880105020c0204328c082f0303202020030102b1261909080503019d309101c03f07030770080234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070132e601800f0838111f0901370a010180601f03020c060201eb01e01f060b050203d92f8502b21b021c601f0909030180601f03050180631c03060830200800,414) else (if page<30 then (0x35ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e0702358230305d3b050301af12020501b70a300707050235aa1237010605060101c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080102d0182a067805012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f060102f310020d0207086d08016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef03900204038b052b0303328a01042eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11806052d1111273f0c010180023e0301018001032004020202023c0301018001032008020202060202040438030101800103201030210400,450) else (0x1c0300f0302042807000180010103f05002011001020801020240020106020601051c2107012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a0818080706020b01030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601373e02493e0504018040380601050c070132c401804027110a060101c0032d0807032607000180010150010108010204400201202002011801011401010e010132936e0c090401400102380802013c010238080202040402014002022504002d34aa040184092420240800,352)))) else (if page<34 then (if page<32 then (0x31e0370205329007090917050231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717120602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030130a302da40030333ad070946040233c6010332a93d02022e338f202604021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080130a302da4071040232911868030201b430a103950d0c045907022e70329f205118060131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030233b209710303370920510612060107051c170a1707080a500f0b0133ad0704057b050230c702b30130070a7a070233b80104329b0e7203023384101a2512510e070131fe01c828010e090315160a080b0132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c0204280600,503) else (if page<33 then (0x4001020810020133cb04086a061018200f090130ce018f100216093107022d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030334ab010433de4f070908050130e203e70708410502028e32f44708402e060301f708063b040230a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a1040130a102da400302018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010230a302da30100905027132a3020430a3039d020433b4010532970c02040180050101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020333ad07092069280600,454) else (0x5c018733d7030301e333cf080187040202be32f408285f050235b2721d030235d3010334b3771003022d35b0020331d90187020334dd01820203080802022e3584080186040333a75e020334d001045c018734ce030433f601045d34b1020533d701050377020401b633a54f0f040334b3010533cf087e030435aa0708030334d8010433fe010435b20187020435b1010534a901860107040301e334ce09030433a10291305602060140080110010308023e030110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207073107012d31d701d201f90621060235ba3047050913060234af020c640707020612090235a3070708040e2f0701039a4812030235a3070f12012e060135e301032d35b8020310010308010301e334dd020434850104358c010533d70186020435b1010503970801200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f18030302e8308803ee08102006022d33a901f807051c1718290900,423))) else (if page<35 then (0x32d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878082e060031bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818020231d50478081205142008011b01d12c047c5010010f040a0109190e01400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001012e2d34b1018740290600,416) else (if page<36 then (0x33b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f040230e101a857060a20060201ff030607110f060201f7080622040302e833f60810180811070132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0101f730e1019f0838110f092e090231c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f05040180430c300404048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad023c7f04034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf01802e0400,525) else (0x19d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac350505174817100801038b18181f310f0601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030232933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100031f3120e78040101f00f030204380601019c31900180471805020720203e0a050201ff06030731050132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04025b2d33f82b027c0f07042d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f090712060235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f030535ab027c020d09060435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f062204022ef102a138080f0918070f0326180c0231ff01f00f031e0719300800,515))))) else (if page<43 then (if page<40 then (if page<38 then (0x404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010333ae01042eac038b183704022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c030130bd02d90830072e0602308702e73f210709253a080110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f3010310600,440) else (if page<39 then (0x31b601f51506010f060231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f06016b01f50a0e03010f0c54090102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b06022f5801a60f08200a07070901180c0201c03b03011c050301c03f1105020414070201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703670e01af11300106080e130a03019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0133b8010371329b4b350401018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490b0a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b0132c304082f3e02090701712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380804330400,588) else (0x35ad7e1514040334a5018518030401fe01110d0a1606023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a0601370b0004b1010133b601023388010232cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c7007016701c03e01060b010a65090132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e3107070310070231b601f51209010f60360800,500))) else (if page<41 then (0x32f102047818050235ad020183030335aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070135aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b072106022d35a4060819050232d67a062d13050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d070135b11028561b19060101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e02170a370a00,539) else (if page<42 then (0x35a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e0220080131b80180080633050201e332cf01807b04080713080235aa20204811050301f807050c040335802d0183030501fb04080911050201f9020421040334a240480f12050318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301ff03110d0f05022e348401800870100612010e110b0101ff03020c0720060201fb041111160906015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e81056050306024003012c35ac0204781534070134b30f0840040434b3171030191633370800,528) else (0x4c031110010b010209090a0101fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050101b432ca02022013060133ac01043381067a030232fb40710302019d309101c0490710055b080231e03709180851063a08000180010171329b0e2f040202f033101f4005013c010108100202020e30030108200202021e20030101fc030c1014140601329b0e67030202f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060101f80703020c050201f807060b3005012e30bf02cf6804042e338e44240e0e2507012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050235a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0404018831bd1b02ce2c083818080702100c0234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f20380800,489)))) else (if page<46 then (if page<44 then (0x1fe01050c040301fe0109030401ff0207030401ff0504081005021301850e0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d070106080a09061a060101fe0111150219060101fe01090510050301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e0101820501018001015a32910410400501380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0309092f050101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff040e0f040201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d01203b0700,499) else (if page<45 then (0x33b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f851a02b13f09270602019d3091180e01b20e110807110a032e338f0818040230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae1810085005015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf019001cf290711090201e80306081007030e4809012f30a25d3004018c3f090817080a0c021f031d0a07100111070902019d31d1180e200a07091809031f05020a0f070a10010e090b0302cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012b01012ed44302b348282021070133d01107060317071a02033b0b0233c93f111003043907020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050101ff02070b2d050135aa0838470404018832b301f00e01091b0419360a0401fe01050418203e0700,599) else (0x1ff05030911050201a00f02070a050235ad0184010b1007060234b3010601e332cf018602770f120116090132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c06012d32ab335301ff0513095710250b0c0133d851019304180502019e32a929061f050333cd7c070718050333ef070f1004032c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a050301ff0503190f050203d930d90180030531a831080199040301f90611110e08060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411101703020c07024302a40304053306042f852702b3102009060301020b0109180f0306090301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f060308155b400800,527))) else (if page<48 then (if page<47 then (0x20678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a9372907070927490801140d021518101246080101b534a50477040201e333cf086f4005015b34b60864023e060135b2185f04040202023c030132e1038b3e08040202060202040438030131d240330233050134a50477030333d0180605150a36070335b2050c101d030c110713100b02020e0202040c0202080802025b2d33e0450183030507022d35aa0302033006012f33ff0184067203030e08022f33ff018a7503010d2b080135b2047515040235af01830e2a040135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a06012e33fb08100659110610090234d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17410800,482) else (0x18001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800103200103100404030110100202100e0202180103080802022d328402a7080642570703180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c0411050131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c0301400878410400,335)) else (if page<49 then (0x1f80712060a050220010308020e03013680361c0d040120010308040c03012e32b008426d14150810070809011c0a0d0b11011b02cc02018c04031b02d1018903031b03cc020c200502081802021b02d1019903031b03cc021c040310100202100103080808030134b3770e030333c637061b070501200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b322e0402338c080204339301402130050102db16014021062a07015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b072807091906013393014039090f06011c184815150e060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700,469) else (0x33cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b04000180010130a302a3018f10100e22070103d931e101870302019d31d9503f04025b01b333c6221d050235d301032d35a8020331e17710030235db01032d35b0020334dd0182020334bd02730303368237020308010301e33398360108050201e333d70186030333f60f020333cf06027e040435aa010533d50277030532fd284f0708050333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060101f8010611110e490700,377))))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then (0x33af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d0901200103040808030131d501e0100f410116200802600103041c020210100202700103100103040c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090c0303017d080102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201f1030c15080403050c300a022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330903090c0309020a0304051407180a0d023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d1030218038666030230b71b02ea10572e060130e21b02fa40261f060132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa027e024c0500,540) else (if page<52 then (0x208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b09350340080101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030120010310010304400202083840030101e0100b04033e3b070101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010104d0400,411) else (0x33f403041807020b1102030a1023240e0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b01040397010403930104180402621805030804020a040333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030333cd025b030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070034aa1028561b050101f00f030204050201f00f060318050101e36607180818090f0a090433d010081c0d0e06010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101c801f90e01090601090807380b0101d7190f413705010e022003011008184f0400,389))) else (if page<54 then (0x80103021010030118074137040235ad7e06030501fe0105010b0d0a07011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050134cc1c040756050001800101080102042002011e01011010020135aa1030560a0c0601180102760e020233cb0c573804031c0408030135af01910f070401060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3020233f30201800301038d04030c15050104030b0103120601039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a3103e060701359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f433002540f00,375) else (if page<55 then (0x1c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c020121050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c9107821050130d102b33738112d1307012d5b34a22068040b12080101f807030e10050101ff03050907090601442eab01eb01804808100f1003060b012f2ec1047c040232f3710b071d0458070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d10410401070104411f02022eef02b33d43081722070106022003011c0101411f0f13570500,406) else (0x30fc02d31868040233950161030201885b33ed01035e060235c109373118050134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060135a90f314908050333de09680602060a0701045a1c030435ca6e080402046007000180010102041c030104041803010210020208081003016020025f040001fe0105040810060135ad01880b0d5e05000180010104021e0301040802020206180301181b02d1018d040204100202020e1003010f7602024036020233bc44171b040233bc690d0e0401602002022d01f931e1280305090b0803041c040301760b0303011c03eb0202018001032001032eea1b03cc051902025d080035af7c06030301fc03030e1005011f7602021f205603022101041d7c15030235af018b060f040135af01042d01042101041d01910a055c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104012eef02ea40103605017c040202020220030118010135af7c0f0c0a5b0600,383)))) else (if page<59 then (if page<57 then (0x33e901025b33e70202338f010234af010333d41302025b34dd120180040101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c24080201e31c0903050f06031404060b0708210702030319090305141c080206070a070504081818090202cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a011f0302043807030e280901071107090305071118190a021f0908010e0a181808021a02b10612070302040f20100b035b33ca2304120c180712090201a001901f090f19100f0a09021f050c010e0a170111070a0231d01f0504082709070f030a025b319702c80e1138090127090134c20103135a26030135ab0d12090803111c241c600b00,607) else (if page<58 then (0xc010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b0804020206020204041803012801020712160302020e0202040c0202080810030133841f18086e050230e101a84f08060a060108650a17096106001c03ea020134c00102349701022d34950180600400,335) else (0x18833d502018004023591010435b110400303359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a07000180010101e32b33a408285f0601019d31d93003032e01e033ac28203f06012e01e033bb10291728070132fa2b4f0302019e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b57030201e32b33a4304f05030808080301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf0187030334ab0186020435aa070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e010208080202060267030001e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e04650900,409))) else (if page<60 then (0x33ce09074037050231ff01d808100305074101150a0233cf0878030301b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04003694010135e3010134810101019d32e6020132d0010134a704018d03010188010135aa200472040132fc5b101066050133d010205e040134a220205604017132a3020330a30104432eac039d030333b40c0241040102bc2e31d0784705037131e0402026050133e3010232c620020133e81b020110010103db31ef0205048831c202085e0e060108205103020840310d040135af7d0b090401080101750188020301ff090306040135c17108050401040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231e82020030331d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd0203018934b102032d358b0204018934af020180066a0600,396) else (if page<61 then (0x33c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030135ab027b030332ad18039a4b080502020602020404087104002d34e102025b01032d34df02025b010334b301025b34b1020201e333d7018003015b34aa020301e333ce107904015b34ba71030232eb0e122049080601018934b17e030233d70a027202700600,412) else (0x1800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050103852d133f040102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e333ce18070161060101e333e60701035e060130fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e0802319702b0260202021c070234a3030309190b110440090134a60a031817090c3408012d34ba0203018934af094031780600,493))))) else (if page<68 then (if page<65 then (if page<63 then (0x287010901ff010901e70109018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f38070504180805090902580801d8080305080304082c0d0c030a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e1221080606027901c02e0208071f070302c9102f09070f0603018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d0226040101c0300807040201c038060121050102cb26190908101a070102b41c251f17050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e0400,493) else (if page<64 then (0x31a701e0100803050401e0100206328101e70205020902040803550401d20a0410040403410a0231a701e0100b04033e07025f010a019907070a100f11300802010e09010f08071908035b34a1030903090c0c07050a0a280d0231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c00206018801b60a3004050199072120040531c40108019d30a901c02e020807070301f10703042105020804030d090204251c09020a3505050707090117090202c910111e040402c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac07180238050401c0013703042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca0418070202021a1a090502d7021e0218050211080207070a100f121e070420010707050b050c08022d2f2d31ff01d709100f3809032eea1b516a018f1030111f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f0908100f070302ca4603071001030b0803308d02d70a2010050a090101870a00,540) else (0x2b423020b131a050208031a1f05010805021001d010080a0706032e070a020389020305170304030509020c030c11100309030a090138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041c140c0309040f070302d9083007080505070104010131e801e10f2116020f0703019f29110804042d31f202b8030e2a060107071f0b0202c9100f11080710070333c907210f1101170708030a0711070d01031803040f0b027901e702080e050401b60a2e02080718070307090f1907090f07080222070818090f0304080201f807070a0725041803040d02030d0102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060331a701e007090b04410101870900,482))) else (if page<66 then (0x2be0117020f05030401ec0405030338070201e019060533050207050309010f020d191f0a0202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c0013703042f8502d911180405081c0c1907050301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030401913f0a030604060707090f060201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c0404071908051507080c11100604018d01d603070907030c08022d02e303180404038907030e0a030b070201b60d040f0a1006040e0a07050a0a0709050a0a0201b709013e0403510291100f30050301af121f030431d0281703070717070302ac210137040402d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f070307110604100f3803051220060106050301d70a1a030402ca3f0a170304060302d90804200c04060402ca460307110505019401c0042c010303070302b81f021e1a0502080a01870a00,525) else (if page<67 then (0x19f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310e030402c938020502b3013903061001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f01090602050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401b7180821040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d01870a00,441) else (0x2e2d32f901c01f050501c31c110304030c09030920040808032d32f901df030531c401b60a1f04050a0e020807120604070402a5030801c107073a04057501a9172a0601070708022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b7092a0402080106031f0e0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c050302af2d11010907060201ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c16080101c020020501d7091e010513060101a31d020502a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040402c9070829040432a101df19030432a101c03008040401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030301c0010e29040302b4190f052405030a0e0208071106041c0c110c18071201870800,492)))) else (if page<71 then (if page<69 then (0x1e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e07080201980401980c03101904060207090f03040201881100018419d40201018419d3020101e0070903080442070110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060107110709010818070202a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b060302c81003050720060201b531d101ff110718060401f709190f0818060232ae01c3080704040804030d0b04110f08024f01b0220e12050301b728080a040302b1070831040402b8081021090e060233c907110e11050402bd100206110e0208071906032001c018070514060301c02b0d0303030c0907050f110c080331a402a50106050c30070401c0032d030401a80705020a020e2008042d32fb01df0305338701d01108072201870700,512) else (if page<70 then (0x3a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d070201e3028d432ec70830025e019f300a041b02d1120703021329080331d501b3019f4104042f8501a201b007182206042f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e0208071118090301bf1001b010200f06041001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b133070a070510090201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d100f030601880700,592) else (0x2d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c927180403080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b000201f72f8502d32f0502080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c0301083802022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f10040508040309040305070802328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a507111028072101880800,429))) else (if page<73 then (if page<72 then (0x61d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f1041030301c719100f040234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e0202333007012701ff07031502190205032d0b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202b1070831090e060202bb37020402e3070908040202be1e020407240c030402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102cf031d031b011507010711200a0e10060202bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab1107221807050a018a0900,494) else (0x2b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101e103111020050401c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101bb0c1424040301c01b2103040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d33080130010124010122010102021b030201030830150a01019f1e2a030301bd0327180402019f1e301204020214020132ad01bb0b15240502019f1c25030301bb0520030332ad01bb0b1a1f0502019f341e010212018b0700,420)) else (if page<74 then (0x8180201212010030101fe0105041b050240010320010302040c030120080202040408030102e23e020220200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e2003050183019f0d1e1321060401c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d0101c0031d030d0f0602141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320020e018d0400,388) else (0x2060202040418030131ef0103433196400302103002022f85038a02032020020220010310101003012f8502e31003050719100f090140010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f0702101802022f8502f3270810050201fb04030d040240010320010301c0201908040202060202040103019f302d03040301ae0201db120f0104070202ed060a030308060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060130873602c910100b05081007090b0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d018f0700,436)))))) else (if page<88 then (if page<81 then (if page<78 then (if page<76 then (0x2b9010602b4010602b1010602ad18040311300601030903190308040d28090102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c0301400103019d31f62a0303100103019d329709080402071101061819060331c401c02e0208071801910800,416) else (if page<77 then (0x20404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad130903080435070102bc180403113001940700,417) else (0x2af010602a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e020110010232812001c007110719070301a701c106110709171107100a0101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030131d708100702031b1f080201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308101003012020020233b50103201808030140010320040401970400,439))) else (if page<79 then (0x818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f807030528050220010308010333ef010401b53393020402af180110040202b00304071a0f0602020e020204010302b00721030402bc0f0904030c3001990800,368) else (if page<80 then (0x1c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020101f90309020c0c042908021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c030c150f11011b090260019c03091f280d070201bb06200304018101c11d03160503070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc0309182105020401020220019b0300,442) else (0x20e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a0604021620019e0c00,443)))) else (if page<84 then (if page<82 then (0x2a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120103001a10400,401) else (if page<83 then (0x2e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e04030f04029d070718060431d101f807110e0220070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007090805015001a8070a07013707022e308d02c91f04032e32cc1804020b06030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a7080601212001a60700,407) else (0x1ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060102b007071107042d070134e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817020f20090102a8090309040402bc080403211b01a90700,427))) else (if page<86 then (if page<85 then (0x2aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020105040503060a0e0802060809010f0820070101f00f03061b0502030309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010309030903090c0c1409010503050410080f07020c09070c080503030c091305030c110801030c0903090c140702340c01f0030b01101103110c01b00c000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101f00f030618230601100103042002020818200301400102300102041002010e01013c010237199202053919910208360401ad0700,421) else (0x2041805011a060232ab01ff070a0709060301e404180504050302b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a0307080101c1030408090c200702210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e030102020c03010201fc01020403053302010a0b01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c09182001b00900,439)) else (if page<87 then (0x1fc03040d111f060201fc01022107190101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101f9060a1719050201ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c05022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a07100602042501f8030601e1010601c10702055b31cf01f80106110e0703019907070a07070220080101f807050c11050202b007070a10011f070102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b110701328801c10106030513200601b80a000602400301080103021030030102a4021303022501f8030411042d070132ab01f807070a10060201f906051309050202b0010631d101f80711040402b007070a0e02210701080103022002021010020201f80705130a20060102130a061d050101fb04030e27050201ff05011b1d0a01b70700,503) else (0x1fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101ff04081014050201fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c19060102a1030b010b050b0218090101fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850390020102024003010401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb0300,458))))) else (if page<94 then (if page<91 then (if page<89 then (0x80102022002012001020801020210020110100202100802021e01030e02080301100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d101b01c10600,316) else (if page<90 then (0x10100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb04002d34a8020301e333ce10030202b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020234a7010433d001045b33ce1f030302b70718030333e8010402ab11070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401102001c70300,345) else (0x18080202040402010201d5020002b0010502a504031110050133ca1e020302a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e030133e804070904012001030408020202a10318090403080701041c0401cd0400,327))) else (if page<92 then (0x80810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f806010e13050101f806011110050133cc1c04070401040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c0401d50300,373) else (if page<93 then (0x121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020202b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c03010208020204041803010390010202100202040c1001df0400,311) else (0x1f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c03010208020204040801ef0400,297)))) else (if page<97 then (if page<95 then (0x1cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5029b0200,278) else (if page<96 then (0x19f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d002c50200,280) else (0x18f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a402e90200,280))) else (if page<99 then (if page<98 then (0x188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c0101019701010194038d0200,268) else (0x4f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b10200,217)) else (if page<100 then (0x2f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015403d90200,216) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003303fd0200,254)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6457 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6457, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨6457,0x6a744620e106c82740d605d,27,0x1fb00a901ee2724367c3a416022be8397c6ed8de2003a37206a48d602ef864e0c98992932483780c890eec15242a686ef8b1c⟩,
⟨345,0x353a23107082740d605d,37,0x1ac253a4ddc98b81593272619c6f48d9f0e9058086f10de1003a32a865d8d491ac05df0c9c15da1ef464c4c948d681b1c6490afa0e5f1bb63780c890eec15242a686ef8b1c⟩,
⟨345,0x1a9d07082740d605d,55,0x99c04f939205d810d80d607c417764b444b79529320063a00ac991032243bb0c8f0a92204a378045908d8069e3ba46f48d9f0e903470b010de1003a3720bb7977c327057687bd1931325235a06c715f41cbe59fc6550cbb1a9264906b00ddb1bc42a686ef8b1c⟩,
⟨2706,0x1a9d07083640d605d,24,0x11a152c61193922cae0d3cc898eeb163800746e4177c327064c4c948eec322419500ac86721a9264906b00ddb⟩,
⟨786,0x1a9d07082600d605d,44,0x1a22308c3f58436062402340900082009e152c1a78de21b3e1d206ec8d1c2be8397c6f0801d2ef85f84c9c193132522a4c7760a9a1638377c7c90edd32241950c87865202b2644c77586721a9264906b00ddb⟩,
⟨345,0xd4e83840d605d,41,0x143331a03b64c7f8d512bfe4c408df91c926ee0c485490a931dba3bb0c89065402b22a686ef968c2cfe32a87bd0cbb0ce464c46b40d491b1c64a4c920b1c1bd23580b0115f41cbe376c6f10de1⟩,
⟨786,0x1bd711883841b0099035817407001d,36,0xd3e1a344cd10a4238c3088362090112b41d206ef0de11db83b78c890eec324205643348b1c2cfe32a43368d490ce43580c8f8eed1bc4616c9bb95f41cbe376cbb797bc⟩,
⟨2706,0xd9188c41c2099035817407001d,56,0x7a633bc1fc8fc522841bb44b7843605720384428016105e030883f60f50271007b872303122fc25e8cbbe193832620d3c7688c7b163837a46cf87481bb23470b0115f41cbe378400e8edc32206448776192102b259fc654866d1a9219c86ed8d60323e3bb46f11850⟩,
⟨2707,0xd3706401c20cf05402640d6031,6,0x827892c12de2b2058e0edc⟩,
⟨2707,0x1bd711883841b209c04c81ac0ba038,44,0x18721bb49688195152630a0bf0977c2ede3b4463d8d9f0e9034706f08ca90cda3524c2d985026ee64b069d0a923246647c339065432243bb06b001ee2c0457d072f8ddb1bc4007476e192118444e207768159⟩,
⟨823,0x11883841b209c04c81ac0ba038,57,0x3372f922facbee8cef1872413c80692d1086c03844280f4f32702a4c61107ec271007b89cc0ac8116423601a79926163837a46cf8d1c2c0437886f0801d1db86440654866d1a92616cc2813772be8397cc960d3a1524648cc8f8eed0ce41950c890eec324205646ed8d60⟩,
⟨786,0x8c41c209c04c81ac0ba038,60,0x66c5ed835306971f001a34b75941b28666340c7f95ff2d185acc7bc9310062425688df91c9066e363469d0a92159022c846c034f326439d874a8e82324637a46ef0dd92c04378476f0669163819d4b3f8ca90cda3524339065432243bb0c9081591ac0647c7768de226ee57d072f8ddb⟩,
⟨786,0x4620e104e02640d605d,19,0x42b84cd07c40fd8278041f03121164236058e0de22be8397c6ed8de1323c3b70c908159⟩,
⟨823,0xd4038415206b02e812403a019,31,0x44147bc91062ef81714046834f326439d874a8e82163837a4b01001d1db864840ac8675195219b46a486721ac0647c77694ab1bc457d072f8ddb⟩,
⟨823,0x8c41c20a9035817403a019,32,0x1ef45c5c88290f0220c43f88e814c718440cdca5e14ab324637a4b0115f41cbe378876e0ede3242056433a8ca90cda35243390ddb1ac0647c776987f⟩,
⟨72,0x19007082c013006b02e812005201d,36,0x86c01200208bcd18443a086f08edc32200424b3f8ca90cda35243390d60323e3bb46f1016105dc0d3cbdf177702a400742d9057a16381d206cf8ddb32243bb0c908159⟩,
⟨1477,0x1a6e08802a01380900358184092005,6,0xca892c15902c70c890eec⟩,
⟨72,0x4620e105802700d605d,74,0x2d8d4e041e133c1de860c0c6c0d801db01f9205212c02e28d0e1850012056408d81d043b4463d8dd91a38642c72f8de100443b7033481090cea59fc654866d1a92647c7768de230a00584177034f2ef45e5cbed978a2ec65df469a17760ce43b546b017842eee5e80bb6177902a41fb019b8654003a16c82bd0b1c0e90367c6ed99121dd864840ac8312⟩,
⟨72,0x23107082700d605d,31,0x26c21b026b25a225bc024176c2ef20bb80a907ec066e16c82bd0312069e2c706f10d9f0e903470afa0e5f1bb60074c88065432243bb0c908159⟩,
⟨527,0x11907082700d605d,46,0x77095c52d6653f8a8c8d8d2d0e57d8a9495da326234d07bc99382eec5df076a8ee9326439d874a8e82324637a4b0115f41cbe19d4b3f8ca90cda3524339065432243bb0c9081591bb63580c8f8eed1bc463a0c800048⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨527,0xe104e02600d605d,50,0x8c3124e207440a0831901b20465328a5e0c220fd80c4c046859702a406b014785b20af40d3c7748b1c1b3e1d20b0115f41cbe378476e0ede02120074b3f8ca90cda3524339065432243bb0c9081591bb63580c8f8eed1bc46298024020f⟩,
⟨527,0x1d00e105802700d605d,48,0x1e9e35ec9cd0f731a745cacb95183532625c4c7bc8f7a2d145a30a9e953c1da23b6c77499321cec3a54741192632463778b0115f41cbe19d4b3f8ca90cda3524339065432243bb0c9081591bb63580c8f8eed1bc463a0024020f⟩,
⟨786,0xfc07c03a410007c03801ac0b405802a0140092005,18,0x5fd0d93038234e8c1097cd1da43ba87bc8f7a326439d874a8e823246647c7768eb5⟩,
⟨527,0xe105802700d605d,35,0x54a4aed031218445cc4b31820f1dd23c586cf8dde1a385808afa0e5f003a19d4b3f8ca90cda3524339065432243bb0c9081591bb63580c8f8eed1bc463a0c800048⟩,
⟨72,0x7082700d605d,56,0x2d6657106c695f62d1864c469a0f7932705da4bb7826705d8026c77084360f8853f8a8c92d112de083cc8000481952352433686750ce4195076a88b211b00d3cc990e761d2a3a08c91991f1dda35803a40d1c2c0457d072f8ddb1bc40074c8f191032243bb0c908159⟩,
⟨527,0x8c01fa0e106682c40d605d,76,0xf6805a819a8289024204204cd01ac0af4445c8e018862d5a4c7079c18622b8e557cb8995c42ba64f8cb4395f62ba257dcb460ac81dd2644c77599321cec3a5474119263246647c7768de91b3e1d206ef16021bc2007476e0ede27d40120c80096f177a2eec770951929fc20f858e02ec086c4b44c8819121dd81f10afa0e5f1bb6378846c08b2323c64840ac834f⟩,
⟨710,0x1f80e105881f00d605d,46,0x1db063d04ce0b1818b805f2f465dbcc938f791ef464c873b0e951d04648cc8f8eed1638367c3a40d1c2c0419e09f5004812de058400e82ec086c4b44c8819121dd81f10afa0e5f1bb6378846c08b2323c64840ac834f⟩,
⟨786,0x1bd711803a01c20cd05882640d605d,68,0x19ce30a006b0d3a17fe3ba88e002dc2034028405383b607f2099c13697e12f9a5dbc7688c7b3246647c6f48d601b3e1d2068e1602003a62dcc7a096f05d810d8968991032243bb03e208d8116464781a78dbc058c083c9870c22203e3b7076f167f1bc22eec58e0ee12a3253f86f1192127d40120afa0e5f1bb63ba47768159⟩,
⟨786,0x11804a01c20cd05882640d605d,47,0x4d88ad011bd0ad81dbc41119380624407c75a82b81dd258086f08edc1dbc4fa84b78bbb1dc25464a7f083e1638058400e82ec086c4b44c8819121dd81f10afa0e5f1bb62360459191e324205641a7967f1bc417889870048⟩,
⟨823,0x7e02520e105c01f40d605d,29,0xf382b503918b998ae217445de8c1499382f425e78bd18ed01db63ba4c998eee3246647c7768dde2c0457d072f8ddb1bc405645748b1c⟩,
⟨527,0x4600e106682c40d605d,75,0x343861401fb1818081c1368ba10d88600469a17972eca5dacbee982a2f7064e0bbc97760266017c0d6057a06240aa815c03371b782ba4163020f1daa3a0874a8ed01da23b6c63d8ee9323e3bb4c998eee1ac03c586cf87481bbc3470c85802231e825bc5dd883e1638058400e82ec086c4b44c8819121dd81f10afa0e5f1bb6378846c08b2323c64840ac834f⟩,
⟨710,0x6d4364607501800a4032005,10,0x73a8e7f056e0ae0bd19938326201ec0b085a4⟩,
⟨786,0x35920f003300e005a029,26,0xdb0aee06fe020403b000004600ae03b588af1cea20584360ec41d9e1e08459034b1e3a5e8cc9c1931325e3cacba69929⟩,
⟨823,0x6c8c3f010007c83a01b00b7,3,0x5d20b6c958b⟩,
⟨1477,0x6a42000f907403681b00b8,5,0x15a431e461f4c3d987a⟩,
⟨1597,0x68f81fe0de058028013e09c04b024411002d,9,0x108c30d044e0a05902f11863eb045a88a0⟩,
⟨2028,0x1bab03e81ac0aa01d,5,0xad90ce02ba47bf8b1c⟩,
⟨2082,0x6ea810c06b,13,0xf92321e6440c890ede11126484c921929326223604590ac8⟩,
⟨2706,0x6b202980cc035817008800c,6,0x1c70ca9323e3bb463d8ed0⟩,
⟨2707,0x4600b00370100064014008,5,0x482013c14885ad⟩,
⟨2777,0x23208003f81f40e403b01b807c032005,19,0x1eec3110504147617a008197aa305e5dd8564897f156c2b2046708a60d40147008405ad⟩,
⟨3129,0x1b2006401680b2019,6,0x69e05bf0b7c3090c919926⟩,
⟨3345,0x1b2207983800b2019,19,0x3728b838db92ad630546a185d40b94171c2e09919323e648c71e174b2daa5bb4b620db1⟩,
⟨3551,0xcd10928172073,41,0x8a711140ab817703561e4e04842cc8f2d09a02758ab684ce32703d484210e341d9c3cbcad90161101c52f055309891e3e0420010991f32463ca473a8ecf1daa3a1874d057a26ee57d05b30f22⟩,
⟨3552,0x1b2308083840c2049,10,0x5c50c4b1ea05808b0196041f0c57d05b30e5f⟩,
⟨3654,0x8c03840c203000f8064022007,66,0x32a19122424480caed0f911ef2619cc7a15a10c483e00b3516032b643b386110dc81a741a5c1dc8d6b1044649cc909924325264c4bdd18292f1464e0bb6976a2ed25dbc1368d191b5017286d105c10ba813942718db109e013b41488277045408d01201923323e008400f00220b64118494d84b1096057d05b30e5f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨3654,0x3840c203000f8064022007,63,0x37543178f790bfc3360b4c03ad07363e0019e96660c6c1a50353061d1d8630886548cef07720ef0253049b0942128c68e0d1f1a4c3b38130026d1044649cc92192932625db0c14977d2f1464e0bbd17792eee5dd8bbe0e46045408d01201923323e008400f023200441184c96929b096212c05b30e5f⟩,
⟨3804,0x38019e07082f81780b8058027c116061,8,0x284a397893191f123fc501cafa0e5f⟩,
⟨3820,0x1ac9cdd03e41c20d605482600c2021,38,0xad4131c25dc39542a2905d29a0613cc31987e30f63fac7c913f631e846e4961875c321e15e02a5856e0e3a1c88c8994e42e9a64a4b0194bc0cc61664348075d0ece57d05b30e5f⟩,
⟨2746,0xda76a6c3e017e0be03c41c20b003f81f40c203b,6,0x55d0abb2c0457d05b30e5f⟩,
⟨3874,0x33a024a066026012007003581840b005001800a4040005,17,0xca9013a64a413599312ed664e0099805f0af4647c77682ec086c6440c89034f⟩,
⟨4122,0x37ac23007082c40d605d,61,0x111f2e2261648c593fa20284210b33964e27103de46110cbe0db632a4c949927326264e077499321cec3a5474119263246647c77698a6320037a46f096021f24643cc8819121dbc4c38791020f0f88647896895f412de2224c90815911b02b204590f161bc4367c68e07481cbe00746ed8048⟩,
⟨527,0x23007082c40d605d,42,0x6a8938b271a03c804f80a704d65f68bb7901a1e440bb021b020f17761f10968896f069e2c706f48d60003a37843a40d1c1b3e3c586f1191e1dbc57d072f8ddb32206448444992102b2236056408b2⟩,
⟨3874,0x3593a6e08803c41c20dc06082c014009d04c82400d605402800c0040005,28,0xf824d6803c13c104d65094977009f237c47009c90dc81a7636387748ede27d45808c879377261c10d8c8819121112236056408b2⟩,
⟨3874,0x37afa6e07883841b80cc06082c014009d04c82400d605402800c0040005,17,0x26b010202740790ca91e4410d8c8f8eed3220644844488d8159022c8bb797da⟩,
⟨4122,0x1180384132091035817409a045,24,0x2310598c9c40c2203702fa07768ee9314c00749730de2201a3e48c8799103224222446c0ac811643b78c908159⟩,
⟨4127,0x1b80d005e02c014009d04a0244118087,4,0x309c6194814921a⟩,
⟨4357,0x33a0f107082e01600a004c8250122087,8,0x2068450c8a8184e30b06194c32100d⟩,
⟨5091,0x33a011e048823c10e05e02080dc04001a,5,0x3be0d3e1a3481783f9⟩,
⟨5417,0x34dc24a08f03c41c20dc058028013a09904881ac0bc020,35,0x1a3427b0b12212c14f4a129150312a6160c27984d22844f8c31b12ee220a2668822100d25cc2c709f516021f24643cc8819121112236056408b21dbc4ddcafa130e⟩,
⟨3874,0x6f5c4600e106602640d605d,51,0x54f072a924a210648c8c2d121c30fc6190c208fea21625374377092c124c3c88a9497902ef83ba458e18e81bd2358000e8de10e9034706cf8dd92c0437887c9190f3220644844488d8159022c876f192102b2083c9bb95f41cbe376c9870048⟩,
⟨6457,0x118038419809904801ac0ba031,56,0x27a44e3c925108324646168977121c30fc61e8c3218411fd442c480994dd12583ba458e19001bd237849f516021bc43e48c8799103224222446c0ac811643b78c908159041e4ddcafa0e5f261c01207bc8cbe195264a4c989938323e3bb46ed99321cec3a547410f22⟩,
⟨4122,0x8c01c20cc04c82440d605d,41,0x38d2faa0ed8bc5901f203454a49730ed018f637a46f10de10e9034706ec93ea2be8397c6ed8f92321e6440c89088911b02b204590ede32420564107930e009032a4c94993132703c88c8f8eed⟩,
⟨3874,0x4600e106602640d605d,50,0x8c5911f2028598cb27138818441b6cc9c901a2e324fe87bc8cbe195264a4c93993132703c8877499321cec3a5474119263246647c77698a6320037a402407482c0457d072f8ddb1bc43e48c8799103224222446c0ac811643b78c908159⟩,
⟨4122,0x33440cc04c02400d605802800c0040005,18,0x654809d325209acc98976c32705de4bbe02eb035810d81a78b1c323e3bb4c88057a⟩,
⟨3387,0x6b244600e104881ac0ba019,30,0xb2b907f18440234bbe19381b9064c469d8d8e32520d3c7768ee9163835806ed8de2003a3e48c8799103224222446c0ac811643b78c908159⟩,
⟨5417,0x1bd706601ac0b00500268080032005,10,0x1c6808100ec013cbed177c1da031ec2d90b1c⟩,
⟨6457,0x1a9c08c03401820a004c02440d606102c015c040005,24,0x205e406c3468c220f8205380468152069e3bb47748f92321e644076f05b20af46448444992111b02b204590b1c⟩,
⟨6458,0x4600f2078839c1c80e10660324122087,10,0xb0f1652230c453488f9663201e6270c5312e6⟩,
⟨3387,0x4600e106602440d605d,66,0xa9e96991d6a30a0034807c184464e8be517db2ef25dd8c9c97191a744fe8c9399311ef264e0a948cbb197c32a469d92e61da231ec77499321cec3a5474119263246647c77698e8320037a40240d60003a37843a40d1c1b3e5808afa0e5f1bb637887c9190f32203b78107857a1e446448444992102b2236056408b2⟩,
⟨3387,0x23007083300d605d,57,0x17192e545c887bc953d2a7832f87738ca932523e00c93993129ba0cd8bea9938125824e0bbb97762ef840680d60d3b1e440d3c7748b1c326439d874a8e82324c648cc8f8eed31d000743a40dde1a38367c6ec9912111264840ac88d8159022c8b0115f41cbe376c6f1020f⟩,
⟨3874,0xd3708c02000f1068033416009804802000d605e02c00f8062005,25,0x17132d145ca87c0153c2a6a0cd8a6e97762ef824b00d6034f1dd22c70c990e761d2a3a08c7419121112236056408b2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨319,0x6a7046010007883701a00cd06082c014009d04c02000d606102f0160062005,56,0x23d054845c38f801da4607c19b19382ef45dd8bbe013f29ba3ad48f491eb2782509490f189530c6613cc26184b26384c5c82c923720763c8849c034f1dd22c70c990e761d2a3a08c931923323e3bb4c800f1627d43e48c8799101dbc15e8c8908893242236056408b2⟩,
⟨3874,0x353823008003c41b80d006683041600a004e82440d60610180080032005,38,0x9081700f823088a6e97311d6a47a48f593c1284a4878c4a9863309e6130c25931720b248dc81d8ee916386498c91991f1dda4fa87c9190f3220644844488d8159022c876f1921⟩,
⟨4122,0x36f9a9cd3685201e20e902c014001a005,7,0x308805416671d6a6498c91991f⟩,
⟨319,0xd4e08c02000f106e034019a0c1058028013a09804001ac0c205e02c0140040005,53,0xf4a2b643ce05d08ba215c42ba4b958f792e325a30b45153c2a6a406813599272ed85f28c1499382ef25ddcbbe02eb035810d8791013f0af40d3c7680edb1dd22c70c998eee326439d874a8e82324c648cc8f8eed31d06440c8908893242236056408b2⟩,
⟨3874,0x67404220e106e03381760a004c824011406b03081780a004f0180080010005,25,0x125e30d0503c84b0e5a30c41a3404f80a107b40fe413583d32ed85f787688c7b1f24643c9bb95f41cbe10d8c881912⟩,
⟨3874,0x1baa07e03e01c20ce05d826412006b02e8130060008,51,0x28413591c02ede37207bc864a174460acbf80f221da03b6c7748b1c32663bb8c990e761d2a3a086f48d60003a378433c07481bbc34706ec8ede26ee57d072f8ddb261c012021b191032242224c90815911b02b204590cef32523ba8c8f8eed⟩,
⟨6459,0x4600e807081ac0ba009,46,0x803911321084e2061107c100f201e01898eed1dd210d881d930e027e37646cf8d1c1bbc1d2000e8de91f24643c76f0de100906440c8908893242056446c0ac811645a28a9e16022be8397c6ed820f2cfe63a06f10d3b⟩,
⟨3874,0x4600e807081ac0ba030,65,0xbfa1a742fa46de17e11bd43de8c9c0f22327633bcc948eea1dc24e68b4c95262e565ca8b89968c2a105a28a9e15351da231ec7749923323e3bb4c740d6019a640ec987013f2c0437646cf8d1c1bbc1d2000e967f1bc437a47c9190f3220644844488d8159022c876f192102b257d072f8ddb1bc234ec1078048⟩,
⟨6459,0x6a704600f107483701820a00358184022005,15,0x38461107c12cc6537475a8eed1dd22c70c8908893242236056408b2⟩,
⟨319,0x11803840d605d,53,0x13c1284a4bb88f6189330c845d887810b120265c4c496168a1e4454f0c9d843620764c389bb813f2cfe34ec1078f92321e6440b0113ea322457d04448ede1bb2367c68e0dde0e90397cc908de1003a37886ed8159009037a456408b211b03ba458e18e8⟩,
⟨527,0xd9165201e20da05d02c01520a004d82640d6060,6,0x70c935a1dd2648cc8f8eed⟩,
⟨3387,0x6c8b58f9d0125846013007903000e0022005,8,0xb90076c2bd00ed322436e4b788dca⟩,
⟨3874,0x33a00f107082c015206b02e0080022005,35,0x38649ad13601a76195054d16f11cbe57209d500c31e363ba8afa0dd11ba43758b8416022e123b547680edb1dd22c70c998eee3246647c7768f861ba8643cc881912⟩,
⟨3874,0x34dc0e104801ac0b8031,55,0x26b470c93601e74266869d8b05142a2a6835316f11cbe195031e0efd1f0257d0061970b2e1a5810c1a97892ef83758c9c0f061e123c88246845f1f24007c21b190f3220644849608891dbc2b2076a88b211b03b407688edb1dde2c70c91991f1dda3e186ea096f⟩,
⟨4155,0x23007082400d6031,50,0x801164f202e533471b8c2303943e484b30dc9001410d421b0f5d13ae12344a00a1523fc3c2478c894d1cbe4ea8b84970b2e1a57d06eb19381dca64c4c981929324864847910ed51da03b6c7748eef16386444c898eeb31f43e186ea013f⟩,
⟨2665,0x69bf2ee23007082e812206b,45,0xe2f1db2595061192e71ae029a47ae8dba32244af0b778dc932203bacc6898fa1b1c3ba072f95f41dca3c24b848eef1534275c50a8f192e163b54c980ee92e1a375876d8ed01f0c375009f8b1c326264a4c921921⟩,
⟨6459,0x359223007903681b00d006482a4110087,2,0x80114cd⟩,
⟨6460,0xd9189984960fa07801e40d6049,4,0x186e30bc7848eef⟩,
⟨6461,0xd3788c01c20da05d02a412206b,37,0x1002299a38dc611993c25ce3d74c7d17091cbe275c50a8f192e163b54c980ee92e1a375876d8ed01f0c2c70c98900e1f24643c53491fe275457d07729929324864846ea013f⟩,
⟨6462,0x1a6f133092c4600fa07403841b00d40648244110087,6,0xb47907e2cf04000c4e18a6⟩,
⟨6461,0x69bc4600e105d02a412206b,51,0x204027873909bc15949c40db1327c5334611810b1aca07286a493d31b905b04c9e900e1dd65df0c9c0e5f1534275c50a8f192e163b54c980ee92e1a375876d8ed01f0c2c70c98801f1f24643c53491fe275457d07729929324864846ea013f⟩,
⟨2665,0x1a6f11803840d6031,52,0x1c5e3b68b2a12e7184635c07ae81ca1b745bc46e512bd125064f400f990f14d2275c50a91fe1e123c644a68e5f27545c24b85970d2be8375877419381dca64c4c980d8e32526490c908ac81daa3b4076d8ee91dde2c70c6898fa1f0c375009f903b⟩,
⟨6463,0x1ac911803c81b40c9048821c0e0060,4,0x20fe3c2071b9929⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨6464,0x92c4600e106c03240d6031,52,0x1ade2df476d0df12e1a38bc78c8dd61dd036e4b340f061e123c28801107f1daa3b407688edb1ddc3bbcc91991f1dda63447c30dd4027e4af472f8dca2de210cc25812da125241c84b7903b1dd23e48c8799103224222446c08b21dbc2b205348b1c⟩,
⟨6464,0x49623007083240d6031,11,0x5ac8b2a165232803ba4b78888914d2236056408b2⟩,
⟨6465,0x69b84960e106c835419006b,24,0x16da5dd86110d343248077c6a4938b1ace3b547768b1c003e643cc8819121dbc397c6e5088911b02b204590db1⟩,
⟨6466,0x6a734dc24b07c038419009803581700b0056,32,0x1512359475a0f1b2e12607c69a19381ba25de8bbb177c16da308876a99331ddc648cc8f8eed1f0c375076f0dca0b6415e8c89088911b02b204590b1c⟩,
⟨6465,0x69b8496230070836419006b,37,0x28f01025df026f19381aca3d40c988d4932526490ca101080b6415e839d138d1b1a5ac8ca096df1b623ba458e0dd4027e007cc87991032243b786e516f11112236056408b2⟩,
⟨3421,0x6b24496230070835c0d6031,33,0x12e713ae38bc50a8eda1ea03d74b85970d1dd03574c988d4932523b6cc6898fa1ba804fc95e903b1cbe253458e0dca2de2222446c0ac811646504ca00a69⟩,
⟨6467,0x3591a6e12583841b00d706402e816009103c81ac0b8055,32,0x309c3ef00f2985930ac5f5c828900d09b6650861d8d651eae4af47c913aa2de2363408581b9003e643cc8819121112236056408b21dbc3088c920eed⟩,
⟨6468,0x6eac496230070835c0d6031,38,0x353068d15fe50646f88e2f1f020794b8698352fb4375877419381da03b4476d8b1c31a23e186ea013f257a40ec00f990f3220644844488d8159022c876f0e5f328265005348d5d⟩,
⟨6469,0x6eab4dc24b07083601400780358170092031,38,0x94857a0e7447107a009671ba23c18b8597081e363b5477499331ddc6498c91991f1dda3e186ea096f003e643cc8819121dbc2f104a68b1c1b7264c46e516f11112236056408b2⟩,
⟨3421,0x496230070835c0d6031,26,0xca18d3a328a64c4ca20c22324835746c69923323e3bb409f896f257a40ec4a68b1c1b94222446c0ac811646504ca00a69⟩,
⟨6467,0xdd5092c4600f807803840d6031,52,0x30245f6068981e51a603ee8c2c10b512ce3ad07830ed01da23e186ea013f12de4af49d50bc4129a2c70ca099403248352480681db1b723728c989923323e3bb472f801f1ace5ac86ae8ee92de240ec7c9190f3220644844488d8159022c876f0a69⟩,
⟨6468,0x1baa07f03f010007903581a00b40580148090010006,13,0xa4203e6608453d08d81d2a648cc8f8eed1eae2a6858e1931⟩,
⟨527,0x6ea849623007081e40d6031,48,0x2e126510428007e02c21f04107970a3286076c6dc8c493262648cc8f8f861ba804fc4b792bd2076008800f990f3220644876f13aa1cbe253458e0c22324835246b396b21aba3ba4b788dca111229a446c0ac8116465007768f57⟩,
⟨527,0x49623007081e40d6031,53,0xd3a16fa64f06f889d71c5e28547ae81e52e125c34bed0dd61dd064e01078ed01da23b6cc91991f31a263e87c30dd4027e4af481d801f321e6440c890ede1cbe253458e1941184464906a48d672d64357477496f11b94222453488d8159022c8ca00eed⟩,
⟨527,0x24b11803840d6031,56,0x30b03ee885a900e03b6259c6dc8efd1ea00794b84970b2fb43758c9c1945041e3088c920d491ace5ac86ae994132805bc46e5094d1cbe2f109d50ed51da03b6c7748b1c3246647c7768f861ba804fc4b792bd2076007c7c9190f3220644844488d8159022c876f0a69⟩,
⟨2941,0x2f20fc03c81ac0b803c,9,0xadd30523de4c0e1821326439d874a8e82⟩,
⟨3421,0x1baad916b1c2f00fe07e03e01000790340168092038,2,0x53d0c49⟩,
⟨6460,0x69b846017807f03f01820bc054828010007903581a00b0031,15,0x26684b68a431e74364c5c18b1c326439d874a8e821112236056408b2⟩,
⟨6460,0x1baad9169b84942300bc03f81f80f805e028011008003881ac092031,34,0x7ea156b216a390c2bd0c4b0b8436c4c9e0dc81aba31907749923323e3bb44b78f92321e6440c89088911b022c876f09262be83c6cc998eee1daa24a45640b1c⟩,
⟨527,0x11803840d6031,58,0x4eb8e4314624e2072d8db120ba407081192da18403088c9e0b7d201c24a4c920f061e3664a46e88dd6126a3b94b028bc01784580cb0216022be8083c7c9190f32204af4c8908891dbc29a481d896f15903b5445908d81da03b6c7748b1c32663bb8c91991f1dda3e186ea013f⟩,
⟨2665,0x375423008c03841820a904881ac0b0048,25,0x9d71c8628c49c40e5b205e407080d8c201dd24094411192117882ef85dd0b1c1ba804fc96d0c22324864a4c988eed⟩,
⟨3813,0xbc03f00f20710358160060029,9,0x1814170e208443b0b1c324c648cc8f8eed⟩,
⟨2665,0x1baa11804601c20c105481ac0b0048,31,0x55ac8548e43271039280d60a691840308800f082232242224c909924325264c446c0ac811642f105df0bba16383c18b010dd4027e648cc8f8eed⟩,
⟨2665,0x1baa11805e01f80e106081e40d6058,26,0xc0a0b871204319053487c11dca2b2045908d8163864981079921324864a4c988dd11f0c3c18b010dd4027e648cc8f8eed⟩,
⟨2941,0x17907e01e40d605c,9,0xae91ef22df4c108b1c326439d874a8e82⟩,
⟨3658,0x6f5b75424a11803f81f80f807081c40d6059,19,0x346448c8e431da8275c79b0a421ef23ba4c998eee326439d874a8e821f0c375009f820f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨2665,0x6ea84600fc07083040f206b,36,0x13e4275c5828e431ee636ac68c8dd512422464c1a982e302839285348f062c0a58085e20ed01da23b6c58e19321cec3a547411923323e3bb47c30dd4041e3d5c5be813f⟩,
⟨3658,0x1bd7dd5092c4600e103c81c40d6059,38,0x80e07ea1d6a1f0421d0436124220842578ed01da23e186ea013f041e4094411191032242accae40db1184431246e508893242236056408b21eae648cc8f9924325264c47769814⟩,
⟨4155,0xdd508c01f80f107081e40d6059,38,0x69d9014086c400883f96632d4a3ba454d0b1c003c2088c8819121ba23e186ea013f1cbe5bc46d88c2218923728afa0a691112648446c0ac811643d5cc91991f324864a4c988eed⟩,
⟨1153,0x6ea84600fc07081e40d6059,50,0x4459072086c1f0424088212f763b50c168f3615ba2ba47bc8e4a1e0c40ec6110c491dd22c70c998eee326439d874a8e823246647c7768f861ba804fc1078f5710446440c890dca15665720afa0a69111223604591921324864a4c988ac8⟩,
⟨4155,0x6ea84961a80c805e01f40e105c024411008003c81ac0b0028,25,0xa2913ae3ad4218101d0fd412c07749923323e3bb481288221b942accae408890f822360c909924325264c456408b2⟩,
⟨2781,0x6ea84600fc07081e40e206b,56,0x2f7660b43630add15d23de42578464086c40ec7ec90b626e438646ca8b8c0f823b9477499321cec3a547411923323e3bb41078a9a322064485be8e5f1eb85bc4c7d15c82be829a476d81ad090237447c30dd4027e0078411088932426490c94993111b02b204590b1c⟩,
⟨3813,0xd37092c1e20d8054828013206b,14,0x3f7135a11023ba4c87991032244ea8ae416f11112236056408b2⟩,
⟨4155,0x6ea8496230078834014009903c81ac0d2060,22,0x80a1002184421403e08ee51c323ba4c91991f1dda2088b78888932426490c94993111b02b204590eb5⟩,
⟨1153,0x375423007e03840f206b,37,0x7c11b2a060881d8a7a2d4a5c287808add035a12046e50e5f2be829a45be8dd11daa6498c91991f1dda3e186ea013f15342c7000f082211126484c9219293262236056408b2⟩,
⟨2135,0x37540fe07803001000790358160060029,28,0x1ae860747c00d3a302060506b2882110ae21d8c990e761d2a3a087831923323e3bb46e515f411126484c9219293262236056408b2⟩,
⟨2665,0x6c882f00fe04001e40e206b03401680b0030,19,0x36087c00d3a302835946c9892115123b4076899321cec3a547411923323e3bb454d0b1c⟩,
⟨2781,0x375423007c03c01c20da05481ac0d2060,26,0xbea81d5301e32a448c96481a60400880b8e361d683ad47748f861ba804fc107801e10446490c9499311e0c648cc8f8eed⟩,
⟨2135,0x375423007081e40d6058,34,0xc0e981014d2248456e87c110ae3b407688f86041e3d5cb868f062e12648cc8f8eed1cbe3728b7895f42c0812046ea013f11126484c9219293262236056408b2⟩,
⟨2665,0x37542300b803840f206b,29,0xadd0f8224844108ed01da23e181078f571e0c5c24c91991f1dda397cb7895f42c0812046ea013f11126484c9219293262236056408b2⟩,
⟨2174,0x1baa11803e01e00e106d01ac0d2060,13,0x7c115ba21f856408b211b0648cc8f8eed32426490c949931⟩,
⟨2781,0x2fc08003f81e40d6037,6,0x58289f214863b4476d8b1c⟩,
⟨2941,0x6c882fc17804001fc0f207603581a00b4059,11,0x34e86ba8a6e1bd63b4476d9923323e3bb454d0b1c⟩,
⟨1153,0x1baa11803840f206b,60,0xd4c2bfc3468df121c84cd82b8911e0b9035bc6a30d771e742df443f181d305e6040c070a691f0030887250c491b62215c6dc96f11b94397c78315f42e125c34b02048132242224c90992432522088c988ac8116423607688edb163864c873b0e951d04648cc8f8eed1f0c375009f8f57⟩,
⟨2135,0x4600e103c81dc0d6068,55,0x44786111336188e36c476d109c15123e486b78d65321e36e469d19102de23728c89099a11126484c9219291e10248456408b211b03b44c91991f1dda083c54d1814304264e0b848a15163847f89d515f42c083ce86c10f812e1a375876d8ed01f0c375009f8481⟩,
⟨2174,0x8c01c20d806b834019e0c903c81dc0d6010,34,0x2b4004f20240c4c21c000c0ece462c99b0e2f2c605a5077598a631a22a6858e0ee82ef864e072f95f42c0837582408edb1da03e186ea013f1e743ad46d58857⟩,
⟨2665,0x4600e106d81e40ee06b,40,0x327a10d83f584ab10f4246c78499293248648444486352dde5bc456408b211b03b447758eef041e6050c9c17090bec4ea8afa160413ae2854b868dd61db63b407c30dd4027e120458e0857⟩,
⟨2174,0x34de23007081e40ee06b,50,0xc9e863b086c1fac3098dc91b9419d06dd0d7010fc38dc61184ab1a5e34c047b087a12363c24c94992432423b447758eef041e6050c9c17090bec4ea872f95f42c08275c50a8b1c1b043e04b868dd61db63b407c30dd4027e120442b8a69⟩,
⟨2941,0x359223007081e40ee06b,49,0x19411c6e38bc6980eda12363c246b819291da23bbcc68820f1dd06050b848e5f1b043e04b868dba1b9429a40d6801f321e6440c8911fe275457d0b020dd61db63b407c30dd4027e5df0c9c04811b56215c444887e11b02b204590b1c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨3658,0x4600e103c81dc0e206b,38,0x83907ea086c1f0461104af104223d87768ee91638083cc0a1938156657207c9190f32206448444887e11b02b2045911fe275457d0b020dd609023b6c7680f861ba804fcc920b7d⟩,
⟨429,0x23007081e40ee06b,57,0xe2f2c9e595076d0c221ade07106dc8d3a1e103928c920b7d035a007cc878f5d322057206e51912111221f85348eac1b56215c6c10ac811642360c91991f1dda6344c7d0ee82ef864e0b848f811cbe275c50a970d163847f89d515f42c0837582408edb1da03e186ea013f⟩,
⟨2135,0x1a6e11803840f206b,49,0x1941271038bc973872f0ece15e836305830cd219e07ae863c2de25720c890889159022c846c18d131f4083c54d0ee82f78397cafa160413ae28546f88dea0d4c2c140d68ed1306a64e07c0970d1bac3b6c7680f861ba804fc2408b1c⟩,
⟨1032,0x337424b0708284030010,2,0x21c0408⟩,
⟨429,0x11803840f206b,51,0x102071785d21b6212ac6980a8c123235947848d4932526490c9088571be218b86f501ad13ae397c2fb0a151f0257d0b84970d2c0860d4c1098141bac3ba0c9c048115343d5c7680ed11db63bac7778b1c3246647c77698d11f0c375009f820f⟩,
⟨1153,0xd9188c01c206b,10,0xb858dd61ea064c47680edb1f0c375009f81ad⟩,
⟨2135,0x1bd7ce8092c1000410180080032008,12,0xa4e09dcbde177c0b64042000f990f322064488ff13aa⟩,
⟨2174,0x24b118038414206b,55,0x60a456c0ae901da5edc7bc8dd10da45c2c78d993810ae076c17585b2087415e89b607671daa0d3c7680b1c32663bb8c990e761d2a3a08c91991f1dda3e186ea013f041e06b472f8db92de2372800f990f322064484449921324864a424088d8159022c88ff13aa⟩,
⟨2665,0x6ea849623007081ac032011,52,0x30522b6057497b71ef21b4807684af1da064c873b0e951d04083c78317081ba25c2c78d99331ddc3b540d68f861ba804fc2d9059c1638076c2f11923323e3bb472f801f321e6440c8911fe275436e4b788dca11126484c9219290902236056408b2⟩,
⟨2665,0x375424b11803840d6019,40,0x1c0610cc21b0a692cd004ac2ce0ee91638648cc8f8eed1cbe3728b78801f1f24643cc88191211126484c9219290902236056408b223fc4ea86e8970b1e3664cc7770ed5035a3e186ea013f⟩,
⟨2941,0x8c01f20f207083681b00c90500264122087,4,0x25b44304b341378⟩,
⟨374,0x375424b118038412206b,45,0x11c41e801fa83e08176184a2df477499261f0c083cb788ab32b90007c7c9190f322047f89d5087e2dbe3c18b840f1b32663bb876a81ad1ba804fcc91991f1dda15e8534991211126484c9219290902236056408b2⟩,
⟨374,0x1baa12588c01c206b,52,0x2f761b5cc1686a61baa18f07bc8f80018612bc232043602ec3748783170b2e105c3078d8ed51da03b6cc998eee326439d874a8e823246647c7768f861ba804fc10781ad17882c7000f990f322064484449921324864a424088d8159022c88ff13aa⟩,
⟨374,0x12588c01c206b,43,0x380c8078eb5184410d84908902095e3bf4b84970b30283758c9c01761f245bc48ff0e5f27543b547680ed11db6648cc8f8eed1f0c375009f820f035a643cc88191211126484c9219290902236056408b2⟩,
⟨319,0x8c01c206b,16,0x1e9e3758b0196042be805d80d68f861ba804fc7680edb324c648cc8f8eed⟩,
⟨374,0x6ea82e00e1058028012208003c81c40d6030,24,0x206e40ac8e80eb50f823094490882111ec2b2045908d81da03b447770b1c30a004fc812882232426490c949931⟩,
⟨429,0x375417107e03e00e206b,11,0x3cd87bc8ed430283ba4c998eee326439d874a8e82⟩,
⟨374,0x6ea82e00e105c02c014009104001e40e206b,31,0x3b848189239228440a46548d30195e34486778eb51f8a40748070946125205d85640ee91638647c776985030fe04fc812882232426490c949931⟩,
⟨374,0x6ea849410107c038410006b,46,0x877956b23a0390c75a87c1184a1260490882111ec10d87910176035a3c1c6f10bc017745810b0115551da03b447770b1c027e649c8128822322064484449921324864a4c9888d8159022c8afa0f4f324c648cc8f8eed⟩,
⟨527,0x375411107e03e010006b,15,0x2e88c148f792ed45dbc7680edb1dd22c70c998eee326439d874a8e82⟩,
⟨1153,0x6ea81c20c10358174022009,24,0x2710470c9bb8c250af401e4175834f1ddc04fc812801e104464484449921324864a4c9888d8159022c80240de1⟩,
⟨2174,0x1baa10684001c20c103c81ac060008,34,0xb083280f8230940f7138823864ddc02c97782f3e0d3c777013f204a0078411191211126484c9219293262236056408b215342c700240de10e90367c6ed8dd3⟩,
⟨2174,0x1baa08003e01c20c104001ac060011,89,0x165428661dbcb3887c42ce05a70a9e0c9d31cc62bcc5398fe31f64888ae9901a2d185accbe517a01ef23720bbc977c26381928079028f24424868050809d014e029405103b604ce3b9c5d1176b2fac60a8bf7887e1da03b6c77499331ddc64c873b0e951d04619c09f9927003c2088c8f191211126484c9219293262236056408b215343d3cc931923323e3bb458e0de91ac037886f0867827d401203a40d1c1b3e376c2408dd3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨2174,0xdd504001f00e1060824010006b,60,0x2a4247987c013c1066c4bb8bbb177c28c44c540d6142521cc1944a5e14e103dc24b049c096f10fc10d81a78b1c326439d874a8e82324c619cc3f9896027e649cc91991f1dda409400f0822322064484449921324864a4c9888d8159022c86f48de21bc219e09f500481b3e37646ed8dd3⟩,
⟨2665,0x1baa12503841a00cc05e02c014009804882000d606102f01680b005702800f804001c,47,0x40ac9f18c25133406e0a11038d1f0017fcbea83362efa5e28bbb97762a5264e42bd034f1da031ec7770b1c326439d874a8e82312c0078c8908893242649046c0ac8116457d065499293262647c77683b62052614009f8822⟩,
⟨3538,0x33019007883841820a004e8264122087,7,0x40d08a19150261c40349bb92d1⟩,
⟨374,0x375424a07c038410006b,62,0x81593e3184a26680dc156d071a17fca1297d52efa5e2858917772eec29a4c9c8dd21a740ed865d902919524b9882c92d110fc37646cf8d1c0e904fa833c0de11bc4376c6b000481ba605d87680c7b1ddc2c70c91991f1dda616cc281896027e0078411088932426490c94993111b02b2045915f4⟩,
⟨374,0x1baa12503e01c206b,12,0x1bb6374c5cd8f8602ec3d3c58e19263246647c77695f4⟩,
⟨2174,0x375424a070826012206b,35,0x34e85348cbb162432a4a1292e620b24b44c91991f1dda6140c4b013f104464a4c9895b21ac037886f0867827d401203a40dde1a38367c6ec8ddb1ba6580c0bb15f4⟩,
⟨2665,0x37ada6e12508142000e105c02c00d6019,34,0x2ff84f609fa14704cd063928443e0019b0b12284a0d3cc990e761d2a3a08c4b013f1112236056408b21bc219e09f500480e9037786ec8ddb1ba657d0bc5177d⟩,
⟨1153,0x1baa125038413006b,65,0x4f60a38081c34693ae0c6c487810683b608d405848f302670f8853f8a8c896f14d25db0bd0178a2f2e5de4bbb177c090206b021b087e0b6415e874a8b1c30ce04fc8128022003c2088c8f191032242224c909924325264c446c0ac8116456c86f48de21bc24fa802407481a38367c6ec8ddb1ba6580c0bb15f4⟩,
⟨374,0xdd509281c206b,13,0x1398238612046f080481ba6580cad901762be804fc8128822⟩,
⟨1153,0x1baa12588c41b00b805002640d605c,39,0x6e40200d52184a10d89881014201a0c4c32891bf22ca3bb858e1923323e3bb4c2d9025322064486dc8dca02c21f049ad93aa2b905bc444488d832426490c949931159022c800f0822⟩,
⟨2174,0x2820e103c81ac0b8037,18,0xb868f791f00375456e9829305e5edcbdb17bc1da03b6cc990e761d2a3a087c30dd4⟩,
⟨484,0x37540e105002640d6031,28,0x3c825684b38f22003c20885e20b1c1bb64d6c70c9923323e3bb472f93aa2b905bc40bb088932426490c94993111b02b20459013f⟩,
⟨484,0x1baa070828013206b,50,0xb478f5f209e45006c610341ade4568828900d086c118836001e410fc2668ab58f4f26e64de02408e191db62c70c931923323e3bb4c2d9850027e2088c8819121b725bc46e5088932426490c94993111b02b204590f861ba8376c72f8176⟩,
⟨2174,0x37540f907082800d6031,33,0x10721288309478399452dbe5c207ab8ee91ddc2c70c9319273246647c77688221566572044488d811642b206ea096f1e446484c9219293262376c72f8176⟩,
⟨2174,0x1baa07082800d6031,38,0x7e312da086665082e40f4f10fc12c0791096f324c04fc81299101bb615e8c890d5503b60790c91991f1dda397c00f08221b725bc46e5017611126484c9219293262236056408b2⟩,
⟨2372,0x11907081f80d605c,10,0xb868f801ba25df0c990e761d2a3a087c30dd4⟩,
⟨2174,0x1baa0a0038414006b,54,0x80e07ea0f82205021b0f1b00f60bac2e40e3604ee12c809589440a4e164076a834f32663bb88129910156657207c30dd41bb61ce80ed9923323e3bb472f8db92de237280bb05b2163804202bd01e432242224c909924325264c446c0ac811640078411087e⟩,
⟨484,0xdd5038414006b,48,0x1b2a17742e40f071e9e5c24b858f791baa5de0c1497b82f6e5ef043f01db0af407907680edb326439d874a8e82324c649cc91991f1dda007841119121b725bc46e5088932426490c94993111b02b204590f861ba8376c72f8176⟩,
⟨2174,0xdd505041c206b,49,0x170b1e363de469d8dd52ef060a4bdc17b71daa3b4076d99331ddc64c873b0e951d04648cc8f8eed003c20882d9085705d610e81a78f22257a1d9c2bd136c03c864484449921324864a4c9888d8159022c87c30dd41bb6397c0bb0b1c⟩,
⟨374,0x6ea81c206b,33,0x2771288149c2c8087e05d604202d9057a1e444db095e843a0ece07907c30dd41bb6397c0bb191211126484c92001e32522088c988ac8116423601a78b1c⟩,
⟨484,0x1b22125838413006b,40,0x1f8c403c96d12bd1e4425bc2c8012b0af41ce87768b1c2ef85ef0c9c001e1f2247f89d5013f1f025c346eb0f861db63b406ea0ddb1cbe05d8c890dca2de22224c9099243252236056408b2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨2174,0x1b2212583840d6031,27,0x7944ad0f222fb464e00bb0ddb003c3e448ff13aa027e4db070c81e43246647c7768e5f2de22224c9099243252236056408b2⟩,
⟨375,0xd91092c1c206b,47,0x27fc6b7899a218642f8611017710fc1f049ad8e1926d807906dc96f12b9037284449921324864a456408b211b02c70c91991f1dda616cbd19938003c3e448ff13aa027e5c34b8597091bac3e1876d8ed002ec37506ed8e5f⟩,
⟨484,0x1a6e11883a014009904381ac06c028,6,0x85a07c113342b2045908d8⟩,
⟨2174,0x4960e105002640d6030,45,0xdba2de237283f58d701f5e3638861901427106490611992103c83ad447b092110423b4458e185b30283e448ff13aa027e3c24777970915ba3d400bb970b1f025c346eb0edb1da060d4c9c01761f0c37506ed8e5f⟩,
⟨2294,0x6b244960e105402640d6031,32,0x1ae041446dd04360ace5bc46e5094312502b20c2d8bc41f2247f89d5013f0bc4123478481771dde5c246eb0f861db63b400bb0dd41bb6397c58e0d8e⟩,
⟨2294,0x359224b070828013206b,38,0x2b38fd71332404c85708f630b661fc7c891fe275404fc56e8f502e163e04b869835327017884b78ab4128c21f878481771dde5c246eb0f861db63b400bb0dd41bb6397c58e0ac8⟩,
⟨2174,0x24b070828013206b,36,0x215c1f044cd1921324823d8415096f10fc2b2045908d816383e448ff13aa027e3c24777970915ba3d400bb970b1f025c346eb0edb1da060d4c9c01761f0c37506ed8e5f⟩,
⟨1189,0x6c8c4cc24b07801e40d6011,5,0x4ab094a3b6c7848eef⟩,
⟨2174,0x125838413206b,22,0x21c087e1dd612944eb8add1f025c34c1a99381ea05c2c0bb97091bac3e1876d8ed002ec37506ed8e5f⟩,
⟨2294,0x24b07082840d6030,37,0x436255c17f031d85fb0d4c1b5c2c19861027e5ef02fb13aa17882c703b384081dd612944eb8add1f025c34c1a99381ea05c2c0bb97091bac3e1876d8ed002ec37506ed8e5f⟩,
⟨2372,0x3593ac70bc03e01000790340168070019,4,0x151235942e90d49⟩,
⟨2665,0x337424b07082840b6010,3,0x10d86e20dc9⟩,
⟨2294,0x125838414206b,55,0x474075a8c231288072853490ef110a2ad0449094612de23d8c921921111210e82040ac8116423607759923323e3bb4c108bc4003c3e448ff13aa027e3c247778a9a163812944eb8add1f025c34c1a99381ea05c2c0bb97091bac3e1876d8ed002ec37506ed8e5f⟩,
⟨3424,0x6f5f59224b07c01e40d605c02d00d8032005,24,0x2efc5dc42fc0206009c09e4040831d09bc35942e90d4915900d3cc91991f1dda5df02fb002215342c700840d8e⟩,
⟨3477,0x12583840d605b,61,0xee4257e41c08a107eb1a60208448e09a4134c221449b0b1215682bfc79d063b086c18b431706131b92372833a0ac8116423607688eeb16386140c45987f302817d87c891fe275404fc7848eef094a275c56e8f812e1a60d4c9c0f502e1605dcb848dd61f0c3b6c76801761ba8376c72f88f6⟩,
⟨485,0x12583840d6019,46,0x7e3100e03ca259c791096f0b201ce844499213248358056408b211b05ef0bed0bc4163800787c891fe275404fc7848eef2e122b747a801772e163e04b868dd61db63b40c1a993802ec3e186ea0ddb1cbe21f847b0d95⟩,
⟨375,0x92c1c206b,68,0x229a3ad4c518a6e319c3ce87178e14201e077076c9654213844786118d70039435246c71924324222144448436156836e8c8905780aea15dc2bd01e51b2a23d843f04a513ae2b7454d0f5002ee3e04b84970b2e1a37587740f86003c37507c88ddb23fc397c9d50ac8116423607680edb1638644c775813f304260d4c9c0176⟩,
⟨476,0x7081e40d6018,39,0x5c0428092c0f8230880f710840ca2374898713770af4644844499211f4419e06f0801d1bc405640240dd32bb458105cf8ac8116423607768b1c30b6614009f97a3327005d8afa0177⟩,
⟨476,0xe104381ac0ba018,43,0x99c49602ed03dc304421b03b60ca2374890e13770af46440c8908892c0434703a419210cf037846f10ddb02b201206f48ac8116423601a78eed1638616cc281867027e5dbcc9c01762be805dc0ee001e⟩,
⟨485,0x7082000d605c,8,0x2c0837586ea0ed01db605d8afa0177⟩,
⟨476,0x7081ac0ba018,10,0x7c8920227d407700240de930ce04fcafa0177⟩,
⟨485,0x3840d605c,3,0x3e180f28dd4⟩,
⟨29,0x1c206b,39,0x41880f701ac0f826448611012011123e442f11602011a367c3a4192124044fa80ee0de1003a37886ed8159009037a40f295f402ee5df0c9c017630ce04fc56408b211b00d3c7768b1c⟩,
⟨72,0x69b846210007883241820a004e824410e06b,19,0x3b84ab8923620625094814914525a24b6cab6956b2e0e2f1058e001d30a062589f5100f⟩,
⟨319,0xc803401820af0500244110087,3,0x45089649031⟩,
⟨345,0xdebe90838010006082f01760a00358064020005,19,0x5006d8859902640c8420a94252ae2253045908d8069e275cab6956b2e0e2f1058e001d⟩,
⟨374,0xe004001820bc05b82bc140091,4,0x284a546c964956d⟩,
⟨345,0xdebe9bb3a023108003041780a0048821c0d6019,31,0x1a3414602ee28221f04a129070258c3b840ac991e159022c846c034f0bc4042000f09d72ada61fcbbe1912096005d8c4b156b2e0e2f1058e001d⟩,
⟨375,0x1babce808c42000c1056828013a091044021c0d6061,14,0x3538684284c48d8963156d2ad65c1c5e20b1c003a6140c4b13ea⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨375,0xdd5e740462100060828013a09104381ac0ba019,44,0x227a40d86780caa033833d86588d1612322e6878492d1284a55c44a611e602ee403c6119929011a649071e992102b205d81a78eef0bc4409400f09d72ada55acb838bc416380074c28189627d45df0c0a1938⟩,
⟨375,0x6eaf3a0231080030414009d04381ac0ba019,60,0x23da3c209d716b12d66488492b941c28340ed81fc845904d602ac6f50d9d1a2c12604b7853c0280509413b8db1213250441758b8d0e5a068421b0177322064481a78ee93246647c7768de90bc416c88128108003c275cab6956b2e0e2f1058e001d30da619cc4b13ea2ede5df0c0a1938⟩,
⟨476,0x6f5f4859d106082c40d6019,14,0x19087c512de0d3cb838bc40b3238f444488d8159022c800e8b1c⟩,
⟨485,0x1bab0e004001820bc058028013009004501ac0c205d,23,0x2e346ce868b15fe2e74a088b120d4e3e04a1294261da23b6c775956d2ad65c1c5e20b1c003a5df0c1a9938⟩,
⟨476,0x6eac462100060828013a09004381ac0ba019,54,0x9d7015625dc345821b1315123212605cd11711e12405ca6690ef29561fac55a032103b825bc0f28eeb1dde37a42f1102513ae55b4ab597071788619cc3f989627d460502cc992932486484611808d1c7a0074bbe1938069e007858e088902ee236056408b2⟩,
⟨485,0xdebe8033a20c105882440d6019,14,0x19087c712de0d3cb838bc40b3238f444488d8159022c800e8b1c⟩,
⟨375,0x3756231080030414009d04381ac0ba019,38,0x67e8aff173a33c05890f8120d25094a1301e5118405d80ee0c23011a38f4c90888902ee2b2045908d8069e3b4476d801e2ada55acb838bc416380074c28189627d45df0c1a9938⟩,
⟨476,0x11804f02400d605801b8080032005,6,0x2090082069e17882d90b1c⟩,
⟨375,0x1bab118840018209d04381ac0ba019,44,0x86c14d023a0277023e0bb83f5910a1dcc372073805cd0ba80770611808d324838f4c90888903424f789588bb60ece05dcbbe1938159022c846c0e82069e3a5477585e20b64042000f09d72e0e2f1058e001d⟩,
⟨476,0x1baa080030414209d04381ac0ba019,83,0x62c867418e3223a5504612968c2cf65a6c16e0f7919523e005ef8d5e01f434683580d9d1be234e810a84f60bca3c042ff83f9093013f41dd17ca30225f54be0977d2f1433bc28e069f2ef25ddcbbb177c08960bac34681a108204f789588bb61daa0d3cc990e761d2a3a08c931923323e3bb42f10022003c275cb838bc40cf0166471d0ee9003a3bb858e191211126484c9219293262236056408b2⟩,
⟨485,0xdd5092823210004381ac0ba05800f8070032011,74,0xc5918e319d05a7088e9667184a5a30b3d969b05b83de46548f8017be357807d0d1a0d6037c469d021509ec17942ff83f909fa0ee8677851c0d3e1108c990e761d2a3a08011001e13ae5c1cc93859911126484c9219293262236056408b22ef85e28bbe97c12eec5f54bbb97ca05d60d3c780849830225de458e0e3a1dd200747770ed5324c648cc8f8eed⟩,
⟨485,0x8c4232100060827410e06b02e8160032011,54,0x90f13ae076c47980f894fe2a3225bca1294110d1a0794780849805d63b541a799263246647c7768de9204a008800f156d2ad65c1c5e21867312c19e09f505991c743ba400e8eee16382224c909924325264c446c0ac8116407700bb97632eec6044bb61779⟩,
⟨494,0x49423108003801820a004f8274122087,16,0x23cc4eb89631257284a40bc84c9411204a55b4c36817627d46258ab59707⟩,
⟨1042,0x462205080030413a0870358174032010,36,0xbfc18d827e81fe0a381a7c34681ee086c008800f09d72e0e2f1033c05991c743ba400e8eee16386440c89088932426490c94993111b02b2045901dc02ee5e28bb1977d⟩,
⟨485,0x23108c840018209d04381ac0ba019,42,0x3e080e0221a303061285c10ba83c040f2849808246004c0897a02ef25dd85640ed5116423607410e95324c648cc8f8eed003c275cab5970717882c70c3f8e3a1dd200747771921324864a4c988177⟩,
⟨1090,0xdd507f01f20f106e03341820b103e01ac032005,25,0x168c2c003de408f87c411642360c990e761d2a3a08b838bc40b3238e8774801d1ddc2c70c8f1921324864a4c98896f⟩,
⟨1991,0x6ea82000f907403701b40d8066830416208003f01f00d603e0130064022005,42,0x3f695c702d45804bcf8f800d966040c0a04981e0c1108c7e18f01ee4644c77599321cec3a547411923323e3bb42f105b22ada55acb838bc40b3238e8774801d1ddc2c70c909924325264c4258096f⟩,
⟨1991,0xdd5070023010006082f014006b02e8064022005,66,0x3e20f0102d41260bce980e066c1f1c654896f2cd232ec6de0dc8284a14b429b0f1b1a74504413b8d9d0ba836786ab0db103420bac04104b01daa644c7759933324c648cc8f8eed1bd217882d901082ada55acc8f088932426490c94993111b02b2045901260b32275cb838bc4184a023471d0ee9003a0d3c58e0eee⟩,
⟨72,0x118840018209d04381ac0ba019,53,0x7e300f6344c14605d41b3c3458783068d14625ff8c07004803dc104821b07c7184a02340f281dc322064484449921324864a471d193102ee4fa856408b211b03a081a78e951da03b447748eee3246647c77685e2021000784eb970717882c7000e9896⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨375,0x6ea8350178060821c10006b02d0160050010,31,0x28a47a00eb522ec43bc80707c1082a3ba4c931923323e3bb44eb956b2e0e2f1058e001d323c10d8c88191211126484c9219293262236056408b2⟩,
⟨375,0x1baa0d405e02e0140060821c0e206b02d016003a019,15,0x478332082a02ee12605cd001e2e0e2f102cc8e3a1dd200747770b1c⟩,
⟨485,0x1bd6ce8082438017e0b0047821c10006082c010006b03081740b0057012008003a01600a0040010005,38,0x5e68c2c004e07e41d2870107781790356069f0d1a4ad0a130f8013fa2360768802213ae55b4ab5970717882c7000e866f0cda5ef8aed0f79326439d874a8e820cea10d8c881912⟩,
⟨1042,0x428209094030410206b03081500780380148090028008,10,0x3d984cc05542de44a48e822e0e2f1058e001d⟩,
⟨485,0x1bd6ce8082438017e0b0047821c100078830410006b03081740b0057012008003a01600a0040010005,5,0x12d103ca10d8c881912⟩,
⟨485,0x19d00e004001e20c104e01ac0c205d02b80a4032005,40,0x179a065423a00410960079420902ee02c23a081a785b2021019a4337866d0ca864482e505202ef85de8c17978a2ec65dd8bdf17772f405db0bbc97f92ef004982cc89d72e0e2f1058e001d⟩,
⟨375,0xdd508c42000c104381ac0ba019,89,0x158e066a24e04a4947e212830a0075049b2030404821b171728d230948bb107421fa5128877910d29c21f043e201e52d183c040bb95da303e5ee8bb618112fb63de4bbd17792eec5df009305ca195234e8336866f0ce419d432a191032242224c8f192132481664c948e3a324e64c45640ed5116423601a78ed118f63ba477719321cec3a5474119263246647c7768de9003c275cab6956b2e0e2f1058e001d311661fcc4b0048⟩,
⟨485,0x37ae1a8060827010e06b03080a0032011,29,0xf0932524434c920c2332421fac44499120ca802cc24c00b415903b5445908d81dde275cab5970717880074c0a008d2ef80d3c00f0b1c⟩,
⟨1991,0x1a8060827010e06b02400a0038010,24,0x299a64908bb12c321de308cc90900e0fd6222421b19120ca4195056408b211b0644c775956b2e0e2f1058e001d⟩,
⟨485,0x37ae1a8060827010e06b0308174050019,35,0x45d880b90ef082a532c3e0991e18446484c920d3a0b0019bc33907c703ca2b2045908d81dd2648cc8f8eed2ad602341a781260b325df000f09d72e0e2f1058e001d⟩,
⟨485,0x1bd70d4030413808703581840ba019,38,0x6de0d381aa05ffcc0104ce181814c06ab082a126a014013b808a0240047c177016103ca049804685991daa3a081a78e950b644094084001e13ae55acb838bc416380074bbe17a3⟩,
⟨72,0x8c42000c104381ac0ba019,34,0x34307c20d66054839a831c03580670c890db1111264780a00e3d03ca5df0c9c0177009061fc56408b211b00d3c2f105b2021000784eb956b2e0e2f1058e001d⟩,
⟨375,0xd3707602000d906082f8140098048821c0d6028,19,0x47549ab942521ca41803e107c1159022c846c0ee9204a55b4ab5970717882c7000e991e⟩,
⟨485,0x7602000c104381ac0c0019,32,0xe20017c09002ee02ee504418e01ac03385df0c890db1327022240a00e3a1c7a2b2045908d8069e3ba477705e2204a042000f09d72e0e2f1058e001d⟩,
⟨1991,0x37ae11806081ac0c205d02a00a4032005,32,0x1b78352c69c17ff30043030267082a126a022808f97a31daa3a0874a8161011a0498028053004ee16c82cc82ee069e04204eb956b2e0e2f1058e001d⟩,
⟨1991,0x8c04001820870358174052019,36,0x1b905624b340d3a1e363094c9899380f8e35586d88050024004980468ed51dd264cc7771923323e3bb4812801e13ae55acb838bc4003a16640f298c100902c70177034f⟩,
⟨2174,0x23008c840018206b03081740b2019,22,0xac48a1f1b903c6c69a05d41a2c17286ab0db11daa64cc77709d72ad65c1c5e20b1c003a5dd8c9c177c⟩,
⟨2294,0xdd507f03f00fd07c839c1b80cd06081ac0c2005,12,0x3605604b46158e2c003ba4777156b2e0e2f1058e001d⟩,
⟨3424,0x23008c840018208703581840ba05b02c00a4040008,55,0x1dbc876896f2e54563ca9c8f801a605a3056e870105862e6c7a788f621e65c4cae615da19523de465d8dbc1b763ba4c990e761d2a3a08c931923323e3bb46f489d72ad65c1c5e20b1c003a63a0c7a190002c20078c1797762f405de4bfc9778325264c4c9c177c⟩,
⟨2294,0x37ac23010884302000c103581840ba05802a80a4032005,52,0x17360a247a787bd11ec11a8b89839a2b984fa80148f79195219505ef8d5e197035843378ee9326439d874a8e82324c648cc8f8eed1bd216c8084170717880074c7a19000b322c700b082ee069e5e80c89088932426490c9499313270236056408b2⟩,
⟨3477,0xd9108602f014009b03040f206b03081680b005702a00a4032005,21,0x6c4023c2bb82858a20144e28a44c10b9b3246647c77685b22ad6166429009d72e0e2f1058e001d⟩,
⟨3539,0x375423008003d81e80b803c01ac0c2005,13,0x1b02b5e3d287748b1c3246647c77698f41e3664cc7770ed5⟩,
⟨2557,0x37ac2300bf05f02000b805b82000f006b030815c06e005,20,0x15c42ba47bc97551e70374cac80f8013fa3b4458e19321cec3a547410f1b32663bb876a9938⟩,
⟨1991,0x4001820870358174052019,42,0x2090aea13fa365469a08f61ac021f8c98981f2f745e80baf98292f5460bcc9c177b2ef45de4bbb97762ef81f1c17701611daa0d3c2d90108003c275cab6956b2e0e2f1000e859903ca63040240b1c⟩,
⟨2174,0x1bd611803e41820a904081ac0c205d,16,0x2eaa52cc7bc8f801bb82e7477499321cec3a54741156b2e0e2f1058e001d⟩,
⟨2294,0x37ac2300be03fc1f20e806082a410006b,18,0x5710ae91ef23ce0ac094b32b203ba4c990e761d2a3a08ab5970717882c7000e98f4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨2294,0x1bd6dd508c02fc17c080030415208003c01ac0c2005,35,0x2b885748f791e7056046e98f3a160a27c87c008f61da23b6cc990e761d2a3a084eb956d2ad65c1c5e20b1c003a63d078d99331ddc3b547a00ee9324c648cc8f8eed⟩,
⟨375,0x69b83b0118080036418209804381ac050014,18,0xbb9411063806b00ce034f003c275cb838bc416380074c89088911b02b204590db1⟩,
⟨2174,0x1bd6dd508c02fc17c080030415207803581840ba005,6,0x47b087e1e3664cc7770ed5⟩,
⟨2174,0xdd508c02000c104c021c0f006b0308174050014,28,0x2ef821f8c14982f2eee5dd80bb94b60f826484c9219291e3664c45640ed51164236077499331ddc0078ab5970717882c7000e98c1⟩,
⟨2557,0x1bab08003e41b20c104381ac0ba019,47,0x2c145750f8102b65bb86a896012caa5960b2999240a6014f029b0b7a18466484259031f02ee36c47688edb1dd237a42f105b2021055acc8007c7306a02341a781262ef864e02cc81e53182012000f09d72e0e2f1058e001d⟩,
⟨2557,0xdd584001f20c104381ac0ba019,29,0x17552b282de861187c1296c27f456408b211b03ba4ab6956b0f8e02341a781262ef864e02cc81e53182012000f09d72e0e2f1058e001d⟩,
⟨3424,0x1fa0f507903a01b00c905c02a414c087,6,0x80411712e4c5b18a3a1017⟩,
⟨3477,0x4600f207683a01c80d806a0324110087,8,0x2c4258788c59187223e5c4cc4e18a6⟩,
⟨3540,0x3645ac703081740ac04d,3,0x34e865c0cbb⟩,
⟨3547,0x23008003f41e40dc06c03341920c105c02a414c087,13,0x11872c2c447c6ca97132b9857fc6b015da314c6400a651017⟩,
⟨2174,0x40018208703c01ac0ba019,45,0xd3a1abc36f07bd0ddb1952375087781770f823088c90992432523d404fe8126011a5df0c9c087e159022c846c034f1dd2648cc8f8eed1bd21788084001e13ae55b4ab59707178800742cc81e53182012058e07c7⟩,
⟨375,0x6a7046011808003341820870358160050019,33,0x1066063806b081199122994165c0bb87c111123088c908ac8116423607768ee90bc44094084156d2ad65c1c5e2001d314c166404681e531820d3c00f0b1c⟩,
⟨2557,0x8c040019a0c104381ac0ba019,43,0x3c244a8168c129e3524aff86c41ac23ce05770d9315186084bfe97bc327064c45009929324805dc7778de913ae64003e38b9b0a6c14f025905b20b32175043f01e531820120084001e2e0e2f1058e001d⟩,
⟨3553,0x6b244941f003c81ac0c205d02c00e0040017,30,0x784153e12a034c04a7896f1a921b1075a8d6115dc364c54618212ffa5ef0c9c0a0232622804c948e951dd2275c5cd8b1c0a6c14f0b83801d⟩,
⟨2557,0x4602000c104381ac0ba019,50,0x8ea8639140410342cb87c1111237503368c22324232a4c920de113fa14702590083024c023456408b211b00d3c74a8eeb1dd2648cc8f8eed0b644094084001e13ae55b4ab5970717880074c7405990f8e17505cd887e03ca63040240b1c⟩,
⟨325,0x1baa0e083fc17c0b805b82c015208703c81ac0c2019,19,0x51487b8c2530f84754c4998911dd23bb8812801e11126484c9219293262236056408b2⟩,
⟨3553,0x375423008003f41f00ed06e036019a0c1054821c0d6069,17,0x168c1d68376c7749923323e3bb4ab69924325264c4877956b2e0e2f1058e001d⟩,
⟨3461,0xdd508c043017808003f41820a904c021c0f206b03081740b001d,25,0xca90cda3784aff8f381b0a28805000d3a0cde19c8c91991f1dda37a44eb970717880074c800f5717362c70c949931⟩,
⟨325,0x1baa08003fc1820bc05802a414008703c81ac0c2019,9,0x1426028a55b4abd156b2e0e2f1058e001d⟩,
⟨72,0x2000c104381ac0ba019,61,0xf0609301f1020a814503b819506c299120f822224c8f19212bb464907c00f7932522b745d09931303e6044c14982f32705decbbd17792eee5dd8bbe09fd1736175043f07c703ca630402409d72e0e2f1056408b211b03b4076d8ee9163864cc77719321cec3a547411923323e3bb400e85e2⟩,
⟨476,0x1baa06002c410006b02c00a003e005,28,0x94c033478304360fdc1fa84b78b1c3246647c7768e3a1dd20074777191032242accae4088911b022c8afa1921324864a4c988ac8⟩,
⟨1991,0x19d00a0030010006b03081740b0030010007c022005,11,0x322467909d7094632c436000cd1db62c7000e95f4⟩,
⟨2174,0x5e02d015c03e01e40e006b03081740b405101c00a0038011,9,0xa6d0fc4192824d8cb11d043a545cd8b1c⟩,
⟨2174,0x6ea818007c03c81ac0ba02800e0064022005,54,0x3f102dc14da2f7c10a8d3a0d541ab0380887e095c5fe4c0f98012f946044bf717c12ef05de8bbc97772eec0bac0768e82069e3a542f105b20044174031605f63246647c7768599173638e8774801d1ddc2c7031e088932426490c94993111b02b2045915f4⟩,
⟨2557,0xce8092c28008003581840b0050018007c032014,13,0x17fc2ef61c0425906110a4e23cc00e85b20bec166458e1912⟩,
⟨3461,0x6ea84960c905802a413a09104381ac0be05d,32,0x22f244c4ab592372c8e40cc6450ca919de33c86ea06aa0d583b6cc91991f1dda38e8774801d1ddc18f033c088932426490c94993111b02b20459100e⟩,
⟨2557,0xdd5085018009d04381e40d605d02800a0032010,59,0x265454603360de6148c0a78a3109645de0bfc97f70e0236146128c52082827f4c0c97a83024607cbdd034f1d2a17882d901080b321f0431813aa03b818f033c0b9b1c743ba47770b1c0ba018b02fb15f43246647c776801d003c10d8c88191211126484c9219293262236056408b2⟩,
⟨2557,0x6ea818009d04381e40d605d02800a0032010,33,0x52409641c04bbd17fb13fa16c8084001e0ba018b02fb1923323e3bb42cc8b9b1c743ba400e8eee163818f033c088932426490c94993111b02b2045915f4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨3461,0xdd5092c42a0d005802a413c091046021c0d605e02e816003e019,39,0x44c4819917907ac26684eb83df025628c425917df2ef43b4476d991f1dda17882d90108003c18b02fb05991c743ba400e8eee16386448b78888932426490c94993111b02b20459100e⟩,
⟨3553,0xd7a67404961780a004c010007903581600a2038014008002e010,11,0x254020a05350a4e22c846c0b1c3246647c7769912⟩,
⟨3554,0x33a024b0a002000e206b03481840a2020,7,0x275c3600d2112a03b6c58e001d⟩,
⟨476,0x375410007e827410e0790358174050019,70,0x64a0c7125981f887808de21d6a29b46b3864a2fdc5ddc2590de130045ea0c0f97ba1b0a48dc6548d1a196234c04fe843610fc077031e063027d619e076a8e821d2a64986f485b2021000789d505d03246647c7768599173638e8774801d1ddc2c70c8819121b725bc4444862c0bec57d002407c111b06484c92192932622b204590f7f⟩,
⟨3461,0x1baa06001e40d605d0140074032005,68,0x3f633e4130870109361f881758a00082819f037406671af65fe4c0f97ba30025e9cbb617b12ec660bcbbc177a2ef25dd878b01e203c235486a303a50cde19a43308e82069e3a547688edb0bc416c80110f570ba0648cc8f8eed0b322e6c71d0ee9003a3bb858e0db92de22224c9099243252236056408b20c5817d8afa1931⟩,
⟨476,0x1bd6dd5040010e0790358174050019,45,0x11c2ef03518c150d5e17443de40ee063c0ca836147680edb326664c873b0e951d0400787ab85d03246647c7768b9b1c743ba400e8eee163864486dc96f111126484c92192911b02b20459062c0bec57d00241931⟩,
⟨3658,0x36440c004001ac0c205d02c00a4032005,37,0x7c708e80e68013863c2f745d7c5ef8cb80cde5de8bbb8d4805dc06080b08881069e648cc8f8eed0bc404202cc8b1c1b725bc44449921324864a446c0ac8116418b02fb15f4⟩,
⟨476,0x6ea820008703c81ac0ba019,52,0x30005e983f10de11a4227f44eb84b20106023425b812830425ef0bbe065403b836147250db92de26448444992132482e6c2cc99291c7464c456408b211b03a081a78e951db63ba477705b21638042000f05d00c5817d8afa00483246647c776801d⟩,
⟨3553,0x5e02c014006001e40d606102c012006202800f806402e010,24,0x2f52600c20a07e21512348438086f313ae1490291851c116423607410e951db600742d905f62be816645cd8b1c⟩,
⟨3796,0x6f5c49620503c81ac0c205a02a00fc03c019,19,0x19f06bd85941a685ec45640ed511b03b4476d85d03246647c776801d306a16645cd8b1c⟩,
⟨3801,0x32210007e83c81b80cd06482c0152087,10,0xb8995cc2b62476cc7e102330a06134c261025⟩,
⟨3802,0xce8040010e07903581840ba019,79,0x499c10c952521dc3b8c91c91311db23e0467e870119ec1050bd20ed4223a1f04b478cf2184464846448ca9190e649029b0b121a921ba0817866d0cde19a4346863c1bc225bc0d6052732242b2045908d81db63ba46f485e200442e7cbde17fd30422e6c0468120204a020c1a7831300a014f425905990b642c70bbe193803b8174031605f62be80120c91991f1dda0074084001e⟩,
⟨3801,0x37579d1080037019e0c004381e40d606102d00c4038019,70,0x933821928165494877068b1dc8195091c9235142a44c4103105320665dc821b177f0bf617f02fc0ab41db237844a6896f1dd63ba401105f6275457d05cf97bc2ffa6084041831300a014f425905b202101fac09005990ba0648cc8f8eed204a3638b2381dd1a92649000e9921223a308c44488d8159022c8046977c32700d3c00f0b1c⟩,
⟨3801,0x40010e07903581840ba019,48,0x2ee45dfc10305f80a62148c36b8ed92d1e322429e0a8c197035843378d491b1c6490c9088891db412c85cd8599159022c846c0edb1bd216c858e0022021000782e8062c0bec57d00241923323e3bb400e977c2f786084c9c01dc⟩,
⟨3802,0xdd5ec8c2000dc06482c015209104382040f206b,18,0xa951715220c476cc3f98e531d054f896d8f811e102eb45d29025173e2c70a658ee9⟩,
⟨3815,0x37afb23d6408942000fd06e03401920b0054821c0d606902c00c4040019,19,0x54a44a80ca91e12585ca951715220e44188ed98a330f83bbcc8f8eed204a0078a658ee9⟩,
⟨3816,0x1bd7d6403300d60580280080032005,4,0x2a5232a4c8f8eed⟩,
⟨3874,0x1ac8ce8099849614e074039c1920c605802a412208804381ac0ba017,19,0x149034683d6205e0fe4110821730fc61e883990f01da23b6cc8f8eed004400782fb053d⟩,
⟨4155,0x7f02000fd07403941b80cd06482c015208a,4,0x23a656c4b0b95cc⟩,
⟨3802,0x4001a008703c81ac0ba019,77,0x123e22621950819866b2d1e32a47af903b1f7463f4c268ee71db64ea85cf84b70a4e5ef0b8a8f220a782a3076d0de91ac234c4c10911e1ade36ccb788d840280532c3f50ab32b900c4c02c87c1030430885b69025324812c839d05b2021006b0c8905e21638174031605f62ef800784448e3d11b02b204590e3f2fc264e00ee15f400903ba471f0ed93246647c776801d⟩,
⟨476,0x20008703c81ac0ba019,33,0xee825b034c076d0c2203582db439d19121112649071e8e3f1db25df0c9c01dc0ba02b2045908d81638648cc8f8eed003a1788812801e0c5817d8afa0048⟩,
⟨3801,0x49610006d03240f006b0300168032005,11,0x5ad8b2a96531b6637fc0a00b1c3246647c776801d⟩,
⟨3802,0x6bd358e24b08c0358130005,3,0x7886b796b6⟩,
⟨3815,0x6c8c1e40da06803241740b0054824410e078,8,0x30fe596080e9108297a53907a81025⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨4228,0xdebe9b84960c904381e00d605d02c0144040019,42,0x8bb14c930fc0884b4790ef1a3a26684eb81281dce34c076d8ee93246647c776801d00445bc43e08313009e14f425905b202101fa80d605e216386448090177c204a007855995c8111223604590ac8⟩,
⟨3801,0x1bd7d64040010e06b02e8160040019,57,0x1131206648dcb478654191219bc6ea0d521b1a5af48bc8eda1334275c6dc81281dce4b6077410841db21fa861103130f8206b05b6804f02405df076d8ee93246647c776801d0bc416c858e1025003c18b02fb01dc32245bc455995c81112236045915f400906484c920ac8⟩,
⟨5417,0x69001f20e806d03601a00c9054824410e06b,4,0x1116442045908d8⟩,
⟨5797,0x6c8b4dc24b05401ac0c205d02c0064020005,27,0xe68013975f2eee2f7c65c066f05dc06080b08d480f820d3c58e1923323e3bb42f101081b7218b02fb16f11112236056408b2⟩,
⟨6457,0x1b22d3704001f20e806c024410e06b03081740b0019,18,0x80e85c5111652f4b5284b01dd2409400f16f11566572044488d8116457d00240ac8⟩,
⟨6460,0x3755a6e12584001f20f106482a410e06b,20,0x21e05c5c8bb10fe0b8a1fb880b94bd110259a4b2c9923323e3bb4b78888911b02b204591931⟩,
⟨6457,0x1ac8080032410e06b02e8160040019,55,0x36849607c132783c0460604ae30026044143977905d62e3421b19392cb259a46388e82069e3a54c931923323e3bb42f105b216384094084001e0c5817d8b7895f400906440c8908893242649046c0ac8116464c471d0ee9003a3c6cc9c0ed932663bb876a81dc⟩,
⟨6460,0x3645a6e0a405182200c005401ac0c205d02c0124032005,29,0x21507b40b7031e00ac09362f7c3378d5509165a946a40e953246647c77685e2004457206dc862c0bec5bc444488d8159022c8afa007c⟩,
⟨6461,0x1af4d3705c02d01600ae052022010e06001e00d606102e81600920280100064022005,28,0xcc219280fd870017d62fe46a30261037202a0170844901e81f9c257049b11b03a0874a9923323e3bb400e80220c5817d8afa007c⟩,
⟨6464,0x35e9ac812588c043a1680a404001d00b004c024411407803581840b005402480a0010005,22,0x348ca90fce47ac03a0f1603c235486a30e821d2a3ba4c91991f1dda572044499213248236056408b2⟩,
⟨3801,0xd64040010e06b02e8160040019,74,0xbaa959f1ef25acc6af0d67328063c8c3f987d30f440744458436327a52f47a0088132785fe4c00976c2f946044bf717c12ec65de0bbc97772eec01f00958c25327236e478d8e3a326264e076c8ab332205bc4ae4191211126484c920ac81daa22c846c0ee9163864cc77719321cec3a5474119263246647c776801d0bc4409400f062c0bec57d002401dc⟩,
⟨6457,0x1ac912586a42000fd07c83701a80a90358070032017,31,0x2214ac8051c0d4e17ecb7896b41568567c9e114e631e463f0c3f987d30f62b2045908d81dd62c702fb13aa1c7e0074c989755297a53907749929⟩,
⟨6460,0x1700a003000e206b03080c0040017,8,0xa6c1b5c690891917343b6c58e001d⟩,
⟨3810,0xd6484001fa0f906e03501800a9044021c0d602000e006402e010,22,0x7710436293e52849628f08327825bc7f5993929c852f47758ee92be838fc00e97bc302864e0c989929⟩,
⟨3801,0x40010e06b02e8160040019,57,0x169526605a3cb6b0c89223c1a9c4eb96b42cb4308c31e013d2de216f43e087eb1dc414f4189808d0964020802781202ef83de8c9c0cb80cde359c7a819311a9235a071f8d8e32523b6456408b211b00d3c76d8ee9003a37a42d90b1c204a042000f062c0bec57d002401dc⟩,
⟨6457,0x12581ac042019,9,0xe3d111216642ce0ac81164236058e001d⟩,
⟨6460,0x1a6e10204001f20d806482c010e06b03081740a804800e806c028008,15,0x1f045e481610f1e00985e683a50cda2b2045908d81d043ba400f17bd⟩,
⟨6108,0x2000870358174032017,70,0x160bdc076a3d7c3250cf215d21e281e606e813ae0f7c291828c0c7864f04b7852706023b4476d8c7b0bc416c80840d161b3c36742e617ed2f6c5dd869a17dc1ea00770c8908893242649031588d8159022c810a17c21a6a3b542e08e95004464e0c988d3a0b9405006d8801e163800746ab0ed9327218b02fb15f40090648cc8f8eed⟩,
⟨72,0x10004381ac0ba019,50,0x2e2901d29c852f43f507c1086c01ec17582772fb82accc8816f12b9064487a81776111234e869a19210b9464900a0062b1aac36c476c993903b818b02fb15f40090042000f102515903b5445908d8069e3ba4c91991f1dda00742d90b1c⟩,
⟨476,0x24b04301ac0ba059,14,0xc8919101112643cc908f92324847f831593aa0bec2b2045908d8⟩,
⟨3801,0x69b810c06b,9,0x1910321e64487c908891dbc2b2045908d8⟩,
⟨6108,0x20006b03081740b2019,55,0x12602120f09243c5a3032a15d3322463f076e91f023fc63c07c89867195457f0aca0d14174032ec7a805800b9a57685bd0c230b82367868b05ca0ba816647748eef163837a42f1177c302864e041119293248648476c8db113ae55b4ab59707003a57d00ee0048⟩,
⟨6457,0x334408603581740b0019,39,0x45e48fa87e9086c104020a8c2305dc0c4c22385930b002a4cab589d72e0e57d055a13aa241847f87c9190f32202b2045908d8069e3ba4bbe193810446490c9085991c7a3b6400e8b1c⟩,
⟨6460,0x34df9d1ca489284601a808c01ac0b0019,27,0x45eca6592c318461fac21a82ef05dc0bac1898a932ad6275cb8395f4069e3ba4c8899131dd664a4c9219210b3238f400e8b1c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨72,0x8001ac0ba019,71,0x51f0b47948b191258d0a649715110a275c55a07eb1846573028e06a70c624fac03d808d195417f032904b2050c004465c066f09de35c06a48dba1b923eac9d505f6327861f8c8799001f203e487c88edd322464e45bd17dc0b32363871e99293248648476c977c3270208802405b20bc42b2045908d8069e3b6c7748b1c32263bac00e8de9⟩,
⟨6108,0x92c20008a04301ac0ba058,55,0x1c043550d3019e05a70b3e0eb514da2e6c54d0f502eaa574cb8e97152d181a9c9fd13eb195417f03290cb80cde35243930dc9275417d877499131dd637a4bfe9821327020887840e4b0ad00120c948b7a1b1c6490c908b1c1c7a3b6400e98e832003e44c878f92⟩,
⟨6457,0x4581fc0fd04001fa0f106e03341820b8050026c11406b,11,0x50988f68f5d27864f48b43968c1db60074c4a95da⟩,
⟨6460,0xd6481840ba04d,3,0x352465c0cbb⟩,
⟨6457,0x4581fc0fd06682000fd078837019a0c104d826411406b,7,0x4d709e193d232725a30b439377⟩,
⟨6108,0x20008a04301ac0ba058,45,0x15351d6a47b4ae3971d15122e6c50a8f381ea057fcb0009e02ba2275caed17072be85f70774982132702088b460f9031d05a1c655193c1e10392c2b40048325264007c88de916f43638c921921163838f476c801d⟩,
⟨476,0x10004502180d605d,42,0x976935f26381948aff99392bb419c8afa0d4903b83558bee185f30c4643cc8018fa1f1e3e307c80f921f22644c7758de92d1832a8c9e0f081c9615a0024192916f43638c921921163838f476c801d⟩,
⟨6108,0x1a9dce808b029c10007f83c41dc0ec073835c1820bc05b82c813206b,26,0x1ed03d31a601a34678169c28345a546f88436292657849559328320a639cc4a988a1da231ecc88191226ee55e8ac7933d⟩,
⟨6108,0xdd5ea773a01fc08003f41e20dc065030416e09904601ac098037,29,0x16152c28327464c98b03154626cbee16b42ddc5c7450a97152ac63d40ae895ff2c0057d8b438ee916385f84c9c192932485a3065515da⟩,
⟨6457,0x66883380bc04d026411801c,5,0x135f0c9e1950afa13aa⟩,
⟨476,0x8002180d605d,35,0x352433786723272619cc8017dc2ad6275caed17072be864489d50edd241e47c08ff01dc32782de87840d8e3252392cc920e3d32423b642b40822163800746f48048⟩,
⟨6108,0x19a2088030416209c04c8184092005,3,0x654955096f⟩,
⟨6464,0xd9187f036c10007e83b01ce0dc060825810e06b,13,0x1094142a558c7a815ff2c00275cab5970717882c7000e9931⟩,
⟨6465,0x37560fe03581840ae037,4,0x173a27fc7c08b1c⟩,
⟨6466,0x43a1f808003fc1f20f407903c41700b7,2,0xac815b0⟩,
⟨6467,0x6a01d00b705802a4132087,3,0x45d88779013⟩,
⟨6468,0x3645ac708003f41e20e806e03581a00cd06082c011804c,9,0xc9d315a59d0c7216b32a7854aca9a168c⟩,
⟨6469,0x1b2207883a419206b03081680ae037,14,0xc108a2932702e6c6bb17171db05984b2f8b1c3246647c7768eb5⟩,
⟨6470,0x1b22d37674038017e08003c41d20c105e02c013207903581840b4058,33,0x92c11dc4aaca7094262af4649cbdd8f8032706080c108a2915ba2e6c56419321cec3a5474119263246647c77693772ad627804eb97071788007458e0eb5⟩,
⟨6470,0xd916a733a01c00bf04001e20e906082f016009903581840b4057,30,0x21c8257284c5e8c178194132701f047690ed7328c31106111945159022c846c034f3246647c7768e4b26ee275cb838bc416380074c908eb5⟩,
⟨6471,0xce806401a00c104c823010e010,6,0x81492aa087210d8c881912⟩,
⟨6472,0x11883fc1fa0be05e02ec16e09a,3,0x571c9d1955d⟩,
⟨6473,0x69bb3a02310a004402000ff07403041780b003581840ba01d,32,0x1a3609ac477009b05d8209021c92a60f825098ca18ac8116423601a7801e03b864409bb857a32240120ab589e013ae5c1c5e2001d30fe62583318b1c⟩,
⟨6474,0x46210007f83a41820b0052828413208703581840b4054,34,0xc1a9938328c34e8b8b8f002e2a4248a3914691daa3ba4c91991f1dda55b484b956b2e0e2f1000e8e4b11126484c920d4911b02b20459188b312c2ee45dc0b1c⟩,
⟨6475,0xd402e016e0b00548290132087,3,0x45c08779013⟩,
⟨6476,0x197608802a012006b03401840ba03e01b8074022005,23,0x1b10bdc0d1b2f3e09ac07002ec12581f0456408b211b00d3c4f006690cc62c70c9099241a9219bc339009b⟩,
⟨6474,0x197611884402000e906082c014209903581840ba01d,40,0x2e2e5ca4353908e329451c8a34994b32983ad4c91991f1dda0078ab6909703b855acc45987f17724a9821c869f0d1a4d90444992132483524337867211b02b2045909d72e0e2f1058e001d⟩,
⟨6474,0xcd108c422010006082c014209903581840ba01d,56,0x5545e7c3df17b804381b1088e901407f233bc68d8c2204c00998135819505d8058449607c1328665281a7991f1dda00884f010972ad6644033c06690cc661fc953009b087200780ee069f0d1a4d90444992132483524337867211b02b2045909d72e0e2f1058e001d⟩,
⟨6470,0x668846210006082c014209903581840ba01d,53,0x41211dc0bb00b0892c0f82650cca30f0132625ee8bcf8d34305e64e0bb6976b2ed45da4bb7994a08724a985dc0ed5069e6498c91991f1dda55ac4f009d72e0e2f1000e8e4b0cd22c70084801e03b82224c9099241a9219bc33908d8159022c8c3f9896⟩,
⟨1042,0x11106081ac0c20540148074022005,23,0x104832b80be05d811d0564034f13c0275cb838bc4003a19a43318b1c02120584bb5176c2f3e5dacbdd176d⟩,
⟨6474,0x1a6e118840019a0c1058028013809904381ac0c2010,39,0x10c4a8412e11dc23c04ab886a7284a50988189315263045008a80686312c6140c2d8ed5324c648cc8f8eed2ada392c84b956b2e0e2f1058e001d201a10d8c8819121112236056408b2⟩,
⟨6475,0x1baad63e5d83e010007883341780b00568280110010,8,0x2e2e51c8a9e1539086254209708436⟩,
⟨6475,0xdd569b83e01c008003c41820bc058028011006b0308074020005,40,0x66c1ac05ce8f802f065e240a68ca932963b84346957128222c480bb1425284c0d3cc990e761d2a3a08c91991f1dda55b4ab5970717882c7000e84363220644844488d8159022c8c949931⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨6477,0x6b204941900580280122087035818409a01d,19,0x33bc8348cae18440e540e597d72f0c053433680a419a63b4063d8b1c323e3bb400f1924⟩,
⟨6478,0x35919d0102824411e087035818406e020,23,0x30b010a03d3077e0f40355069f19de1a34819902f07f23a547688c7b1638647c7768022003c5f6cbc517c1⟩,
⟨6479,0x35919d008e83341820b00500264122087035818403a010,38,0x52116082c0e079c7c3194b26304540c73989530b0613cc269140329c3c04c9c17832f123b54c931923323e3bb44eb956d003c198c72590972ad65c1c5e20b1c003a4034c909924⟩,
⟨6480,0xdd505f82020c103801ac0c2005,30,0x5d10f73305c2b745210f1b2c10581c0f38f011daa3b4076d8ee932663bb8c990e761d2a3a08c931923323e3bb44eb970717882c7000e8f86⟩,
⟨3426,0x375610107883040d6061,21,0xdbc1a7427fc7bd0eea1bac3588b0316082c0e3b4076d9923323e3bb44eb970717882c7000e8f86⟩,
⟨6481,0x12506781fe0e0067828013e087,2,0x86f9417⟩,
⟨6482,0x6c8846010007f83f41f20dc060828013206b,20,0x2ddc4e58b0090b932003ba4c91991f1dda55b476c9921324864a4abd156b2e0e2f1058e001d⟩,
⟨6482,0x1b2208804001fe0fd07c83701820a004c81ac0c2005,35,0x1184135849b05da028421b12aa12de3088a1290bf312c619cc2d9952069e3bb4ab68ed9322064484449921324864a446c0ac811645768abd156b2e0e2f1058e001d⟩,
⟨6476,0xd9104402000ff07e83e418209903581840ba005,35,0x3ad4ca615af296663d034f99460d1a195021c936426be4a985db19521bd23ba44eb956d322064484449921324864a446c0ac811645d54ac8156b2e0e2f1058e001d⟩,
⟨6483,0x364423008003fc1f20dd060828013206b,19,0x4e58abc10b9320c3ba4c91991f1dda55b476c9921324864a4abd156b2e0e2f1058e001d⟩,
⟨6476,0x6f5f64410007f83f41f20c104c81ac0c2005,33,0x13f22fb8072c6111425217e6258c2d995332a406bcca60eed2ada5dbcbc497da1db264484449921324864a446c0ac811645768abd156b2e0e2f1058e001d⟩,
⟨6482,0x1bd7d3708c42000f606082f81780a004c01ac040005,28,0x2aba42383f687c1064242644b781a1284a05641a789d72ada55acb838bc416380074bbe0ed90af4644844488d8159022c8c459896⟩,
⟨6476,0x37afb2208003fc1fa0f906081ac0c2005,37,0x65427bc0c540d08424253e6548c7a159a18440234024075a0af46530ac81755069e3bb44eb956d2ef864484449921324864a446c0ac811645768abd156b2e0e2f1058e001d⟩,
⟨6483,0xdebe7404940a104c01ac0b8005,14,0x32a13de062a0684212129f2ef80d3c58e09d72e0e00742bd1912⟩,
⟨6484,0x3755ac80b8053023810007f83f419e0bc05b82c00d606102e0144040011,36,0x2900563c87998e32e2e5504a95111d2cce5a6c9f90c222d183c2832a049b01f812600618eee16386498c89088911b02b20459001e1db26484c9219273246647c7768d30⟩,
⟨6485,0xd9108241820a103c81ac0be05c0190080028010,35,0x359469d04c90d5818b4052868d09760da095a0669086c10404f009d72e0e2f1058e0e3e3246647c776801d003c3b64c88191211126484c92192911b02b204591784⟩,
⟨6485,0xd9104001fa0f8060828413006b,60,0x1f00655056e995519de33cc38306ff13045fe4c0f98112faa5e10c1797782ef45de4bbb9776063817505cd8f1b3270654c5db0ed5069e64cc77719321cec3a5474109d72ad65c1c5e20b1c2bb41d6871f1923323e3bb400e8048021015e8c89088911b02b20459001e1db26484c921929⟩,
⟨6484,0x1baad9104001fa0f806082600d6011,75,0xa2457707bd0d8805a808f07c412de65506778cf31e143e0038306ff09302b74bfc97ba30225e80bea9784305e5de0bbd17792eee5dd8bbe008305d612c01a799131dd664c873b0e951d046498ab589e013ae5c1c5e215da323c1d680240108003c3b64c938b9b1638175078d99331ddc3b5471f1923323e3bb400e857a32242224c9099243252236056408b2⟩,
⟨6486,0x1a6e06082c41220790358160040019,16,0x586058417712d10f84165c45908d8069e2c70c91991f1dda647800f0ed9⟩,
⟨325,0x1baad6404001fe0c105e02801220790358184040019,49,0xce92d36406067791421be233cc69807060dfe5fe4ca717782eec0b0c0b0812005dc613cc5907c1312a62440a29426069e648cc8f8eed13ae55b4ab597071788007476f088911b02b20459001e1db201205cd8b1c32ac1750c909924⟩,
⟨821,0x2320fe07c02000d6037,17,0x9f21f000cd4bbe0ac8116423601a78b1c326439d874a8e82324c648cc8f8eed⟩,
⟨325,0xdd56c882000fd07c030413006b,49,0x11d5284a1f04a088c2202a428c40468335028a655821b19540ba82e6c78d8ed5069e3ba4c998eee13c0275cab6956b2e0e2f1058e15da1dbc1d6871f1923323e3bb400e801e1db264402bd191211126484c92192911b02b204591955⟩,
⟨6484,0x69b82c0118064830414009803c81ac0c205c,27,0x406c3e0902f1a6005485188b8d0dfe17505cd8ee913c0275cb838bc4003a2c7076f075a003c3b642bd19121112236056408b2⟩,
⟨375,0x35902300a604602000c104c01ac0b0020,23,0x2a480bb808100ec054802789e013ae5c1c5e2001d1638007876c80480af4644844499213248236056408b2⟩,
⟨6486,0xd9108c02980da06c03041400910358170090028,31,0x7546548d3020cc43e86101023082a1f0456408b211b03ba4c8f956d2ad65c1c5e20b1c003a647876f001e1db26484611192432523bb425818a6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨6486,0x37afb2208003e01820bc050026012206b,44,0x10540c84cab0efd20fe372069d05c71b6205dc0ac8ed51dd25f68373075a1dbc275cb838bc432a83088046834f003c3b6458e17fd2ef801202bd19121112236056408b232426490c948e3e3246647c776801d⟩,
⟨1130,0x4a00d60380148098022005,2,0x2350161⟩,
⟨325,0x6c882000fd07c030413006b,67,0x376c8e810ef0f881f04235166727e414b4785065404ee36c424c00fc062a0bac5c6843632ac3c64caa0c22011a6050bfe97da2f465df0c9c014532aa0420024057a322000783ad19121db2222476f191e3242649071f192915903b5445908d8069e3ba477719263246647c77689e013ae55b4ab5970717882c7000e95da⟩,
⟨3547,0x8c04000f206b01c0064022005,9,0x1401b620140041044305d60d3c58e001d⟩,
⟨6485,0x34de0f107402dc1600a904381e40d6059,17,0x193c19540768b248d3021f4308c6e40c4b1b3236c4774801e1c7a0074c921921⟩,
⟨6486,0x69bc2000f107402c01520a604501840a2011,6,0x8e80c2331d0126c2539921⟩,
⟨6487,0x6c8c2000fd060826012008703c81ac050011,56,0x3202638caf095352b1e5c74b8b0caa21fa37c4c9e0de90e021bfccab19552956537c78484980e3a2e6cc9210ef1c7a64843f58889322415e86ed8ac8116423607748eef32263bac4f0156d2bb45df0bfe9814327055e850a89d7326255acb838bc416380074812801e⟩,
⟨6487,0x364610007e830413009004381e40d6028,52,0x43461ac88e903632a233c0679840d21321acc61187060dfe0c740ab0313011a175038e8050173643bc71e99210fd6222402419120af0644021b19570044007856408b211b00d3cc898eeb2ad6278050a89d72e0e2f1000e8b1c2ef85ff4c9c1931⟩,
⟨10,0x46013009004301e40d6037,19,0x3b74c890f92035810d400502eb1526175038e8e3d1db215a01a78b1c3222644c775801d⟩,
⟨6488,0xd91e9bc2000ff07e83c41d00d8064830413a08703581840a2011,22,0xca01716202457447ff18fc3146622cc7218e531d05a70b4d968c27e433c065504a3094234c0aed1921⟩,
⟨153,0x353b9a413f04001fe0fd07883a01b00cf064826011c08702a006002200d,17,0x16951aa233a004c98b231ce638cb4e169b223a3438c92168c2c9232a804e801e⟩,
⟨153,0x8003f41f00c104c02400d6061,77,0x1866243c4f7c9d715c71568223ca1413de07c233c004c964927e432a81fc809d076c09b413599581aae36c42a58a8c0cd22bb861199210d8822243da87bd1d6a644823500e508e803802bc057a04de0624028071d17362b2045908d81dd2642c4f0156d2bb45dbcbd197bc304255e850a956b00fe655cc898eeb003c0028bbe193832623d400a289d72e0e2f1058e001d⟩,
⟨10,0x4001fa0f8060826012006b,24,0xaf4047c3b119121048222471e809932ae00780050ac8116423604eb970717882c7000e8f502ef864e0c988145⟩,
⟨153,0x1bd70800304178098048821c0d6060,14,0xc60815903ca15e894f9912111238f456408b211b000745e20b1c⟩,
⟨623,0x37afa6e080030413009104381e40d6061,41,0x684246e4184359865407281f04611059714620c74040807605dc0c4ccaa05d400a00120092857a253e1d68c890889159022c846c034f1dda55ac4f009d72e0e2f1000e8b1c2ef85ff4812801e⟩,
⟨6487,0x6c8f4de10006082f012208703c81ac0c2019,48,0x12a03c20362114415dc40cc2068a8c1b2633c028e05360a7833cc61184b20e0c1bfc18e8313011a16642ea0050021001201a78eeb13c055b4bbe17bc2ffa6084c9c157a142a275cc98956b2e0e2f1000e84b0003c2e6c58e1921⟩,
⟨6488,0xd91e7442000c105e028012208703c81ac0c2049,26,0xc4a187d284a41d0a6f92d10fd63c240c48c521dd23bbcab69814327055e850a89d7326255acb838bc4003a00785cd8b1c⟩,
⟨6489,0x4001e40c906082f81780b8054828012208a,3,0x50948ea92c3⟩,
⟨2113,0xd91e9bf3a210007e830414009104381e40d6061,26,0xa1412db1d1a4b4478488410fd6656461199581d2a3ba4777956d2bb464e0abd0a1513ae64c4ab5970717882c7000e9025⟩,
⟨6487,0x1b2308003f4182098048821c0f206b,40,0x14a13381b409821aca19bc6cc8d49097e19a4345810c0a964ad09588767108264482bd1957324864841378b9b01320078c898eeb2ad627804eb97071788007458e15da2f126084c9c1931⟩,
⟨6488,0xdeb830414209804882180d601c,10,0xc878f920ca43b74958929f32263bac5e20b1c⟩,
⟨6490,0x33a2100064830417c0bc05002440d6028,10,0xcac87eb1dba3ba4ab6956b2e0e2f1058e001d⟩,
⟨10,0x2000fd07c030413006b,45,0x1179258644a83f48f92321e6440c89195a32b0308c69802ef05dc0c4c37f8a93063a16642ea0b9b1c7a077076c856832ae0028abd17fd2ef82854c9c0f50326205141a78ee92ad627804eb97071788007458e15da⟩,
⟨325,0x69bc2c010007883801820be05e02e013209104302000f205c,17,0x6ff189634c0611921523ea1d748f891f0309e3e30c4a989125564a989550e3d⟩,
⟨6487,0x16007002000f206102e0124040011,3,0x1bfc24d8c4b⟩,
⟨6488,0x353a16007f83f41e20e8070021810006102e0160040011,8,0x19b033c06550df10946128438306ff⟩,
⟨6490,0x6a742000ff07e83c41d00d806482f013208603081500a2011,11,0x4becb6313101aa25a5466c0cf01954128c2509924⟩,
⟨14,0x10007e830414009904582180f206b,54,0x70452251607686550fa0267433603468cf00d5c33ec6f8870432b436646ab8db132b03a346119957086c6440c890edd0eba47f874a97da028a55e850a89d717363c247258e3d1dde64a4c9219212ffa64e041101dc1db25768ab6956b2e0e2f1058e001d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨14,0x8003f41820a004c82180f206b,33,0x171d2bc85758ab815c723da5094c4a990632003e407c8800e1dd255b4aed0f091c9638f477799293248648476c957a142a275c411156b2e0e2f1058e001d⟩,
⟨1106,0x13382c013c09c04c824011408603c81ac0b8020,34,0x8bd94cb234a308c241191232ae237cc88187e086a643c7c80f921f222b20774991132263bac4eb956b2f785ff4c9c082232526490c908b9b1c7a3b6400e8b1c⟩,
⟨14,0x2000fd07c030410c06b,56,0x1b321ab8cac03bc1d6a090811a065b000024d449c0654035e1a3421c88ee32243b74229136426be2ed83b3800e028a55e85cd8a151ea03c24c948e4b32486084bfe97bc2f205e2471e99213270077076c8822069e3bbc4f009d72ada55acb838bc416380074aed000a⟩,
⟨325,0x34de16008003c41d00b705802a410e0790358170040011,9,0x6ff32ac65548779025173638f400e8b1c⟩,
⟨325,0x1b23d3784001fa0f807883a01820a103c81ac0b8011,53,0x116a2a80372088e964b1b3233c0546043d15dc1ef429686c408d412083f5814520281a7c611868b3224655c0d78ac81dd63ba4777956b13c000780070a1513ae5c1c5e217892f205e8cbde17fd304264e0c988767176c4d900051921173638f400e8b1c⟩,
⟨1106,0x37afa6fce883c41d00c1050826410e07903581740b2011,25,0x52d09fa1a7c235068b0fd606b8caa8d991dd655ac4f009d72e0e2f1000f17892f205e8c3b38bb616384d9071e801d⟩,
⟨1627,0x1bd713382000f205802080c004e020,10,0x57706c415181ed43de956b13c0275cbde1821⟩,
⟨6485,0x1b23d3784001fa0f807883b01d00dc06082c015206b,18,0xca018fc310c5c58c3d987a21fa650cab695da212e0038005156b2e0e2f1058e001d⟩,
⟨1106,0x37afa6fce883c41d00c1054028413208703c81ac0ba011,17,0x65b08d412083f58452159027804eb970717880078bd18767173638f400e8b1c⟩,
⟨325,0xd91e9bc2000fd07c03c41d00c105081e40d6011,25,0x66f1a9219500d7191208a46554b460caa327837a40a2801e001c5e24c9c1931176c2c709af800a1c7a0074c921921⟩,
⟨325,0x6c8f4de10007e83e01e20c105081e40d6011,28,0x322406b83f58d4901c029b4a6f8eb5028a3ba44f009d72e0e2f10005001e001c5e24bd19821327064c4c921921173638f400e8b1c⟩,
⟨325,0x3647a6f08003f41f00f106082840f206b,39,0x590267098209bc35943378d991a9212fc08486690d161948c880436028a2e6cc920e3d3242644c775956b13c0275cb838bc4003a2c7000f000e2f126084c9c1931254c4d7c9b2000a⟩,
⟨1106,0x1b2308003fc1fa0f807883701ac0c105802a413c06b,29,0x140122425bb8af094852bc86404c63958f30fe61e8b8e971522ec43f4a6f90ef20263ba4ab695da00140038abd156b2e0e2f1058e001d⟩,
⟨6485,0x6f5f4dc26705402400f206b00f8074022005,21,0x4ce1d5a1ecc32b846a02c2095c176092c0f822b2045908d8069e27804eb97a32f7819a458e0109⟩,
⟨325,0x1b2308003f41f00f106082840f206b,44,0x290a61fc89116d42e3a5c548bb045221fa537c877901332aa37a432a01af0d1a10e4c890889028a4d909af92a6176c2b2045908d81dd255b4ab595da001400780070a1513ae5c1c5e2001d16385e24c9c1931⟩,
⟨1106,0x100078830417c0b70548280132087,2,0xa5590a7⟩,
⟨6486,0xd9184001fe0fa07903c41c80c105b82c812c087,8,0x32066220af210942b1e5c74b8a957a⟩,
⟨6485,0x1bd7d3704001fa0fa07c03c41ca0dc06082c81500a004f02400f206b,46,0x71f8b9b3248196c6110db12140470cc2b990025f44fe8987065432aa1a343980eed2ada55acaed102512b20028235001e001c2780428025705d810d8c88191211125e8c1a789d72e0e2f1058e001d0f82236056408b2⟩,
⟨6485,0x3757a6e08003f41f00f107283701820bb05002400f206b,36,0x6c0042432a072f275c18d8050994830ce6400ae899552bb40078bc4993808a455e8007000a086c6440c89088911b02b20459155d2ad6571c50a89d72e0e2f1000e8b1c⟩,
⟨6485,0x6c8f4dc10007e83e01e20c105d82400f206b,48,0x21064c40b5f16b12b0c4f3c86499483116616cc7f99002bac6554cab15c72aba3ba4ab695da212e1ef823507c108a40514abd0a15001455ac21b19103224222446c0ac811645e8cc9c1931003c00384f009d72e0e2f1000e8b1c⟩,
⟨6491,0x34dc0f106082e816206b,3,0x3b84a7f1519⟩,
⟨6492,0x1c108003fc1fa0f107403941a20bc05d02dc1600a004c824010e06b,23,0x5880a299297239c42f4a9416932dd4550caeb15d12e445c98774801d204a6244c7e189231746254c731894⟩,
⟨6485,0x3647a6e08003f41f00f106082400f206b,53,0x1297224243b4a9a94832b1e5c74b87195c31cc62e8c4b1894312a6244a14142532b665543df0eb508d4095c1760436069e3ba44f0156d2bb40078bd199383220644844487c108a40514abd0a153262275c007000a2ad65c1c5e20b1c003a236056408b2⟩,
⟨6485,0x1b23d3704001fa0f807883040f206b,54,0x21892e11dc24f64ae396ea2bac5c88b8a91e821244c4098a931c262c454083d98fc31866160c4318943124624c8ab90442556403495504b032aa6440c890889159022c846c0ee92ada57688129097001c0028abd0a153262275cab5970717882c7000e8145⟩,
⟨2113,0x364610007e83e01e20c105d02440f206b,44,0x8624b84a879315195447848a8014d322041ecc2c065432246250c49915720882104955900d255412c0ab695da204a007884b800e00145e24c9c157a142a64c44eb956b2e0e2f1058e0145324238f4caa801d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨6464,0x6c8c2000fd07c03c419a0c105d02c00f206b,45,0x1716328057446f4995708c210d8c8819120fd6062461191e92d183ba4812801e212e5ff4c9c0452001c00285cd8e3d32aa2104c4b1886312263f0c4914252bb455b40a2957a142a64c44eb956b2e0e2f1058e001d⟩,
⟨6464,0x364610007e83e01e20c105d02c00f206b,30,0x85e81e31b9064f06a48caa03ba6500a128ee92ada5768005001e001c64e0abd0a153262275cab5970717882c700a28e3d003a6490c909955⟩,
⟨2113,0x1b2308003f41f00f106082e80f206b,39,0x196c6d8846108d442f021b0c23322061680c4991223da1f10447896f3280210455a0ac811642360ab589e013ae5c1c5e2000a204a007800717a3327064c40a28b9b1c7a655400e8b1c⟩,
⟨6464,0x6c8f53a24a11888941e80f107603941920a004c821c0f206b,21,0x161703ba51506a8931527064e0884291c61d1a3a54777956b2e0e0074812801e327064c4c92185b⟩,
⟨325,0xd9184001fa0f807883040f206b,57,0xa11bd209accab82ed0936118421b191032241f280c48c2332804aaca12989630ce63f4c8015d62e445c98cab08c22b8e55744a6152010822e6c71e992132aa051445908d8069e3ba4ab695da003c425c007000a2ede5ff4c9c157a142a64c44eb956b2e0e2f1058e001d⟩,
⟨1167,0x1b2308003c018209904381e40d6049,21,0x96b087224a42478c2f12045c1c5e21814327064c45d28b1c111238f47258f08003a236056408b2⟩,
⟨2081,0x34dc17005401e40e206b,7,0x208449487c1159022c846c0b1c⟩,
⟨2113,0xd9184001fe0c906082a414009904382000e206b,40,0x2e2a585ca3e1186223a33bc65498a60948128869810b4082a2464853896b323e3bb4c0a1938326255e871f991e111238f472588d8159022c880a088121de55acb838bc416380074a658ee9⟩,
⟨325,0x6c8c2000fd07c03040f206b,36,0xcae1234346865408724d909af88411042308824799121112649071e8e3f174a392c784014530285ef050a993832622b2045908d81dda275cb838bc416380074005000e⟩,
⟨1167,0x1bd7d91030414209903c81ac090005,47,0x820bff0a270fc434e851489820cde367041209380d1a19500d701af11dc4d909af92a61daa3a0874a956b13c0275cb838bc40044392c5cd8e3e3246647c776801d163864484449921324864a446c0ac811645e24bde1821⟩,
⟨2113,0x1bab08003f41f00c906081e40d6031,58,0xaea16861e7032a4267014d02122608b7718fc02c219506d890bd31241f048220fb8284a25ac4ac893512de3ba44f0156d2bb42e6c71f1923323e3bb4c89088932426490c9488d8159022c8bc498212af428544eb956b2e0e2f1058e001d2028123c6389938028a0078007000a⟩,
⟨6464,0x6c8b4da24a08003fc1820bc05b828013e099048822010e048,6,0x86e0c1d20903ee0955157a⟩,
⟨6464,0x1babd9104001820bc04c822010e079035812006001d,48,0x14521f886ce18010ce402f8061846a086c65003da868d0d88195c33186691d043a54ab589e01c962e6c71f1923323e3bb4c88191211126484c92192911b02b204590a1513ae5c1c5e2001d16385e24bd197bc3042123cc9c001e⟩,
⟨6485,0x1b220cf06701fe0fd07803041620a004f827413609904381ac060011,33,0x13f201e40284053826705d812a43f69951275c0d3c5e2001e32242224c9099243252236056408b22ede5f68c9c0f061c96118471f1923323e3bb400e8b1c⟩,
⟨6492,0x37afb2213381e40d6030013808003e01a,15,0x1ab86cd04f60cb614b45cd8e3e3246647c776801d2f201a7c58e09d7⟩,
⟨2113,0x8003f41f00f006483040f206b,65,0x1171211a247c87787c108d4657034699550c6c4a28a12989530fa618cc34046130b06168c2c985730ac10d88501044261c1950ca00841091e405063889e02ada576800f1097001c6440c89088932426490c9488d8159022c8bd199382af428547830e4b1c7c0514c91991f1dda00284eb956b2e0e2f1058e001d⟩,
⟨2335,0xd9105e02c00c1054826410e079035812403e011,42,0xc3e985922b63f4079d065415183ad43378d65145234e835606ae0e02655c24d89e013ae425c5cd991211126484c92192911b02b204590c4b202643bcab5970717881a4071f1923323e3bb400e8b1c⟩,
⟨6485,0x1a6e080030417c09904381ac050010,14,0x8538415087255acb838bc416380074c8f08890f82236056408b2⟩,
⟨2113,0x4001fa0f807803040f206b,55,0x619005090b304ce3ad44b58a2926c836ec3468de90e02247ccab82ed09361184caa87c10312312c61108412af46084bfe976f142a64e0783034f13ae55acb838bc4003c0038725800a173638f8c91991f1dda007458e191211126484c921929028a236056408b2⟩,
⟨6485,0x24a08003c41c00c1054827c132087,5,0x45226c85044ab59707⟩,
⟨1167,0xdebec882000c105802a413208703c81ac03e011,32,0xca8428032b8fd412d6123c611091f30425ff4bde09d72ad65c1c5e2001e173638f8c91991f1dda007458e191211126484c92192911b02b204591013⟩,
⟨2335,0x6c882820c104c821c0f206b014007c03a011,35,0x1f885148d9c123e12fcbfd981d30005e10bdd17b82f6e3a0874a89d72e0e2f107258b9b1c7c648cc8f8eed003a1f0446c1921324864a456408b20cd22c70084801e⟩,
⟨6492,0x36440cc0358074022005,17,0x17d7072a5e1833684a1029a32a47680c7b163864a471f1923323e3bb400e809b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨1167,0x3644100078830413208703c81ac050011,62,0xbb717fc04c21a3c1ed0cef05da312cb3d8d30184a47ac8f4995c1298195c48f809b0ca83f40c2d187f30fc61e88bb14e1324e64e0247868d32aa43bc80987c40f820d3c7748eee324c275cab597071788409400f0b9b323c64484449921324864a446c0ac81164118471f1923323e3bb400e8b1c⟩,
⟨2335,0x1baad6384001fa0f107603a01b80d006482f016e0b004b0238110087,5,0xfb12e2e638ca95153c⟩,
⟨2335,0x8003f41f00c104e01e40d6011,69,0xce42aac62c8c7d96f52b8a5574cad8bbd123e59b8b59908b32804474ca2901407f233bc6980c2204c0099813380ea1b1a104869d168c0cde19c86f4995c018a026c32a09d72ada576800f10972ad65c1c5e20b9b3224222446c08b208c238f8c91991f1dda007441204b032426490c948b1c15900bb02478841028a0038005034f⟩,
⟨6464,0x10007e83e01920c105881e40d6011,39,0x4024b5993862bac4fd49da93c32cc64a28c5218fc30b66160c2c9857214040507749923323e3bb4ab5970717882c7000e95da001c12c09af930e123e0028cad9921324864a40a28841⟩,
⟨225,0xd6403f41820a004e81e40d606102480a4022005,15,0x4fc807086db10a0644844488d81164118441204b03242649058e0ac8⟩,
⟨225,0x4001fa0f806081e40d6011,63,0x1aa857d8cef04ce592c250809d2a7832a4a8791e90d1a479cab8941116245098a129663312a6398c2d985a30b2615cc2b194021403088070935f123e0bb0412048f08c212c01a78ee92ada55acb838bc4163857680051025003c003871f1923323e3bb400e888932426490c94814511b02b204590841⟩,
⟨1167,0x359010007883041780b0050022010e06b030813403a010,20,0x3296639cc4a9938309e5e24ca6814d17882c7000f04363220644844499213248236056408b2⟩,
⟨225,0x2000fd07c03040f206b,61,0x184f205262541db194b06d064e06f481892ba230883e097132cc65374a9c92e125986400c74194a2d18653c654848f0cc604243348654208840349550439086c0384420991032242224c908b9b324838f8c948145159022c846c0ee93246647c776956b2e0e2f1058e001d2bb4002800f000e⟩,
⟨325,0x2000fd07c03040d6010,68,0x2a503b847ae894c08625a180b814722ba257583e08c222e263b5c76c0eb52a725504966190031f463a0ca5168c25c232a42478654208840349550439086c2b2045908d81db63ba4ab5970717882c70aed001e001c6440c890e701d2a3a08bd199381e9e6498c90992432523bf47258e3e1ea0007400500e13246647c7768ed5⟩,
⟨2113,0x1a6e0a004a0220100078830417c0a004c821c0d606102e80f002200c,23,0x1b1068d87b504ce11a817607c108a4256456408b211b00d3cab589e013ae5c1c5e2001d003c12c02308b1c⟩,
⟨2335,0x2000fd07c03040d601d,54,0xb7716b32d0e57d8c801946176c2104abd19411b1a34e83378de906d2030ccae009b021219a44eb956b2e0e2f1000f000e322439c074a8e822ede5e24bd197bc32703d3cc931921324864a477e8e4b00143b5423081451c7c3d400709923323e3bb400e8b1c⟩,
⟨2811,0x6b234da11006082dc14c09d04c821c0c20300100044018008,17,0x21730ac447485010141844126c1fc8cef04ce0980133191f212e008800f1924⟩,
⟨2335,0x2000ff07e83e018206b,62,0xcad95c7284a5a1cc4a98ff30cc02849f90ca9013a2bec3df046a05d81f04229157a159022c846c034f13c0275cab6956b2bb40078007176f2f4664e07a799261dfa392c76a84611c7c648cc8f8eed12b24d7c32a091f322439c074a8e822e0e2f1058e001d32426490c948f5001c212c00a2800a⟩,
⟨10,0x10007e83e018206b,46,0x3e0846a32aa1ef43468b05173a27c83538f81123e051477e9921306a5e8c7259924327038f8c948f4f1ce03d40070801e001c00285640ed5116423607410e951da23b6cc931923323e3bb44f009d72e0e2f1000e8b1c⟩,
⟨14,0x348410007e83c41820a904c821c0d6028,32,0x25e4519052d130f14a45630a7314b231e461fcc3e987b30f443e08bb07c429c022c846c0ee913ae55b4aed17550014404c877956b2e0e2f1058e001d⟩,
⟨225,0x1a6e08003f418209904381ac0c2028,40,0x29cc42d079d1364160a2e744f9068d1f021a9cc1a994c32703bfc7840f06001c1f0476a8ed11db63ba4c91991f1dda275cab5970717882c7000e975500140078725991e1112236056408b2⟩,
⟨325,0x2000fd07803040e006b03080a4022005,24,0xf7a2c145ce89f208d43e04c1a97a3329864e07840f061da23b6cc91991f1dda27804eb97071788007458e000a⟩,
⟨2335,0x2fc07f03b01ac0c203e,5,0xb05173a3b4476d8b1c⟩,
⟨3800,0x6f5f5919a211883f41f20c1050026410e06b03080c0022008,25,0xa127e4099c0ca80f30936308885f986730b63b4063d991f1dda55acb838bc4003a0078258046116386490bb797da⟩,
⟨6464,0x375423008003f81fa0f1074030413206b,23,0x56fcade97222e2656387a51375320063e87749923323e3bb4ab6956b2e0e2f1058e001d2bb43d5cbaa800a⟩,
⟨3800,0xdebeb234dc10007f03f418209904381ac0c2011,38,0xca30654035e4d7c5db0ed832803e0448f87b50f7a3ad423500e0306a5e8cbc4956b13c0275cb838bc4003a0028c89088911b022c841204b016382b20176034f028a0384725801e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨6469,0xcd108c42000c1050826410006b03080a4022005,11,0x6518062865426be2ed84eb956b2e0e2f1058e001d⟩,
⟨1042,0x668818209c04001ac0c204901800a4022005,12,0xcde104806281950ca8275cab5970717882c7000e84b0⟩,
⟨1042,0x6c8b4dc10007f03f418209904381ac0c2011,59,0x2948c78995b31fa4ed4b00139625da4fc88e1930e08245a3036d8c22217e6514c4b186730b62e74ca00ed21f0064e076c1924325264c873b0e951d04648cc8f8eed13ae55b4ab5970717880074aed0f572eaa002881284613224222446c08b2104812c058e0ac8028a0384725801e⟩,
⟨1042,0x34dc10007f03f418209904381ac0c2011,18,0x3de891f08d427c8c1a97a31f0264e0c98841213c0275cb838bc4003a2c7000f00e1⟩,
⟨3800,0x37afa6e08003f418209904381ac0c2011,49,0x654329206bc9af995b2112557498b13283116616cc7793752b5e55d43df173508d46530bde17a32f125dbc7748eef13c0275cab695da2eaa425cc89088911b02b20459014501c2392c00f157a2b201048ab5970717882c7000e800a⟩,
⟨6469,0x1ac8d3708c42000ff07e83c41d00d806082cc13209004381ac060020,38,0xb8013302bae54d4afb16800db654fc611101832b647048a8955d262c3bb477495da204a425caba957a30b66490c7e18f031cc63c8ad797552ada5640ab5970717882c7000e800a⟩,
⟨225,0x1a6e08003f418209904381ac0c2011,59,0x5e100d7979e1bd23f7823515d1202c1ef8b8c90c921266514c7e18f0272c622cc2d95af2aea64a47a50ed2324e64c4c9c0ed82b2055e8209014510480384c890889159022c846c19263246647c77689e013ae55b4aed0f572eaa002800f10972ad65c1c5e2001d0960392c2308b1c⟩,
⟨249,0x10007e83041320870358184052011,64,0x7b433c034580ab2cf603e407504a72a7e308c9b2135f176c4704844931626506398c45985b31e463bc9cb93752b5e55d4ac8157a1f02247c3da87bd0f7c11a823a0eeb1dd227804eb956d2eaa409400f10972ad65c1c5e2001d08c22c70782800a1e123bbc725976f2f4660d4c9c193132526490c9080e1⟩,
⟨325,0xd64887436c1a80cc03e41ec0da06082f814c09904381ac0c2028,30,0x3378d490ca806bc0d7191226be1fac844944a262c51a49940ee92ada007884b956b2e0e2f1058e001d1e0a3c247778e4b2f1264e0c989929⟩,
⟨325,0x359210007f83f418209904381ac0c2028,49,0x162027b254fca2a972226204c545db11e82e2a45448ad0fd021e243cc80b014531863d18c45985b31e463c0c77939726ec4dd4ad795752b2055e8774956d2bb43d5cbaa9025212e55acb838bc416380074782800a1e1264a47778e4b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<102 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x840104020003f007c00f401e003b007400e401c0037006c00d401a0033006400c4018002f005c00b4016002b005400a40140027004c0094012002300440084010001f003c007000d801a0032006000b8016002a0050009801200220040007800d0018002c0048008000e00180028004000600080008000 else (if page<2 then 0x1060208040808000fe01f803e807c00f601e803c807800ee01d803a807400e601c8038807000de01b8036806c00d601a8034806800ce0198032806400c60188030806000be017802e805c00b6016802c805800ae015802a805400a601480288050009e0138026804c009601280248047008c01140220043 else 0x17c02f405e00bb1bb602e805c80b8016e02d805a993d016802cc43f00b2016202c005780ae015a652cb5280ac015602a8054901a0150029c05300a50148028c05100a10140027c04f009d0138026c04d0098012e025804a8094012602480488090011e0238046808c011602280448088010e02180428084)) else (if page<4 then 0x1f803ec07d00f801ee03d807a80f401e603c807880f001de03b869d80ed01d803ac07500e901d0039c07300e501c8038c07100e001be037806e80dc01b6036806c80d801ae11a806b00d501a8034c06900d101a0033c06700cd0198032c3e380ca0192657006400c7018c031406200c30184030406000bf else (if page<5 then 0x1c9404dc09b013502680b180998132026204c0097812e025a3ba0096012b025404a40940127024c0494092012302440484090011f023c047408e0ad90236046808c8118022e04586c281150228044c08901110220043c087010d0218042c08501090210041c08301050208040c0810101020003fc07f00fd else 0x2f405e40bc017502e805cc0b9017102e005bc0b7016d02d805ac0b5016902d0059c0b3016502c8058c0b1016102c0057c0af015d02b8056c0ad195202b0055c0ab015502a8054c0a9015102a0053c0a7014d0298052c0a501490290051c22101460288050c0a10141028004f809e813c027604e809c8138))) else (if page<9 then (if page<7 then 0x37606e80dc81b8036e06d80da81b4036606c80d881b0035e06b80d601ab035406a40d401a7034c06940d201a3034406840d0019f033c06740ce019b033406640cc0197032c06540ca0193032406440c8018f031c06340c6018b031406240c40187030c06140c20183030406040c0017f02fc05f40be017b else (if page<8 then 0x3f007dc0fb01f503e807cc0f901f103e007bc76d01ed03d807ac0f501e903d0079cca60dd311ec0798ca8195303c607880f081e003be07780ee81db03b407640ec01d703ac07540ea01d303a407440e801cf039c0734bee01cc039607280e481c8038e07180e281c4038607080e081c0037e06f80de81bc else 0x47208e011b8236046a08d01198232046208c0117822e045a08b0115822a045208a01138226044a089011182220442088010f821e043a087010d821a0432086010b8216042a0850109821204220840107020d0418082c10502090410081c10302050408080c1010201040007fc0ff01fd03f807ec0fd01f9)) else (if page<10 then 0x4ee09d813a827404e609c8138827004dc09b4136026b04d409a41340afb04ce0998132826404c60988130826004be097812e825c04b60968549825904b0095c12b025504a8094c129025104a0093c127024d0498092c12502490490091c12302450488090c1210241048008fc11f023d0478391811d823a else (if page<11 then 0x56c0ad415a02b305640ac415802af055c0ab415602ab05540aa415402a7054c0a9415202a305440a84150029f053c0a7414e029b05340a6414c0857052e0a5814a829405260a481488290051e0a38146828c05160a281448288050e0a18142828405060a08140828004fe09f813e827c04f609e813c8278 else 0x5ee0bd817a82f405e60bc817882f005de0bb817682ec05d60ba817482e805ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b4816882d0059e0b3816682cc05960b2816482c8058e0b1416202c305840b0416002bf057c0af415e02bb05740ae415c02b7)))) else (if page<18 then (if page<15 then (if page<13 then 0x6740ce419c033606680ccc199033106600cbc197032d06580cac195032906500c9c193032506480c8c191032106400c7c18f031d06380c6c18d031906300c5c18b031506280c4c1888310061e0c38186830c06160c281848308060e0c18182830406060c08180830005fe0bf817e82fc05f60be817c82f8 else (if page<14 then 0x6f20de01bb837606ea0dd01b9837206e20dc01b7836e06da0db01b5836a06d20da01b3836606ca0d901b1836206c20d801af835e10820d741ae035b06b40d641ac035706ac0d541aa035306a40d441a8034f069c0d341a6034b06940d241a40347068c0d141a2034306840d041a0033f067c0cf419e033b else 0x7700edc1db03b507680ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507282a481c9839207220e401c7838e071a0e301c5838a07120e201c38386070a0e101c1838207020e001bf837e06fa0df01bd837a)) else (if page<16 then 0x7f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e107c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd07980f2c1e503c907900f1c1e303c507880f0c1e103c107800efc1df03bd07780eec1dd03b9 else (if page<17 then 0x862651c218042f329429a4217042d085810ac21504290850109c21304250848108c21104210840107c20f041d0838106c20d04190830105c20b04150828104c208994f091e1040207840e081a1030205840a081227f42040407080c101420204030804100420003ff07fc0ff41fe03fb1bc23b881fd03f9 else 0x8e411c4238046f08dc11b4236046b08d211a0233846608ca1190231846208c2118022f995808bc117422e195708b6116822c845808ae115822a845408a61144228044f089c1134226044b089411242240447088c111422204430882110021f843e087a10f021d843a087210e021b8436086a10d02198432))) else (if page<21 then (if page<19 then 0x96212c025284af01c212b825684ac095612a825484a8094e1298cad04a40946128825084a0093e127824e849c0936126824c8498092e125824a8494092612482488490091c1234246048b091412242440487090c121424204830904120023f847e08fa11f023d847a08f211e007c847708ec11d423a0473 else (if page<20 then 0x9e213c027784ee09da13b027584ea09d213a027384e609ca139027184e209c2138026f84de09ba137026d84da09b2136026b84d609aa135026984d209a2134026784ce099a133026584ca0992132026384c6098a131026184c20982130025f84be097a12f025d84ba097212e025b84b6096a12d025984b2 else 0xa6214c0297852e0a5a14b0295852a0a5214a029385260a4a149029185220a42148028f851e0a3a147028d851a0a32146028b85160a2a145028985120a221440287850e0a1a1430285850a0a12142028385060a0a141028185020a02140027f84fe09fa13f027d84fa09f213e027b84f609ea13d027984f2)) else (if page<23 then (if page<22 then 0xae015bc2b7056d0ad815ac2b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2ab05550aa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a105410a8014fc29f053d0a7814ec791053a0a7214e029b85360a6a14d02998532 else 0xb5c16b42d605ab0b5416a42d405a70b4c16942d205a30b4416842d0059f0b3c16742ce059b0b3416642cc0597210816582ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0e16182c28ed40b08160c2c105810b0015fc2bf057d0af815ec2bd05790af015dc2bb05750ae815cc2b90571) else (if page<24 then 0xbd0179c2f313e30bca17902f185e20bc217802ef85de02b217742ee05db03ca01202ed0d110bb217602eb85d60baa17502e985d2187217442e805cf0b9c17342e605cb0b9417242e405c70b8c17102e185c20b8217002df85be0b7a16f02dd85ba0b7216e02db85b60b6a16d02d985b2128816c42d805af else 0xc50189c31306250c48188c31106210c40187c30f061d0c38186c30d06190c30185c30b06150c28184c30906110c20183c307060d0c18182c30506090c10181c30306050c08180c30106010c0017fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f50be817cc2f905f10be017bc2f705ed0bd817ac2f505e9))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then 0xcd219a033386660cca199033186620cc2198032f865e0cba197032d06590cb0195c32b06550ca8194c32906510ca064e4327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863e0c7818ec31d06390c7018dc31b06350c6818cc31906310c6018bc317062d0c5818ac3150629 else (if page<27 then 0xd4e1a9835286a40d461a8835086a00d3e1a7834e869c0d361a6834c86980d2e1a5834a86940d261a4834886900d1e1a38346868c0d161a2834486880d0e1a1834286840d061a0834086800cfe19f833e867c0cf619e833c86780cee19d833a99460ce819cc33906710fd819c0337866e0cda19b0335866a else 0xdca1b9037186e20dc21b8036f86de0dba1b70ca286db0db41b6436c06d70dac1b5436a06d30da41b4436806cf0d9c1b3436606cb0d941b2436406c70d8c1b1436206c30d841b0436006bf0d7c1af435e06bb0d741ae435c06b70d6c1ad432d86b40d661ac835886b00d5e1ab835686ac0d561aa835486a8)) else (if page<29 then 0xe441c84390071f0e3c1c7438e071b0e341c6438c07170e2c1c5438a07130e241c44388070f0e1c1c34386070b0e141c2438401770e0e1c183828de20e081c0c38107010e001bfc37f06fd0df81bec37d06f90df01bdc37b06f50de81bcc37906f10de01bbc37706ed0dd81bac37506e90dd01b9cca706e6 else (if page<30 then 0xec21d803af875e0eba1d703ad875a0eb21d603ab87561dd81d543aa07530ea41d443a8074f0e9c1d343a6074b0e941d243a407470e8c1d143a207430e841d043a0073f0e7c1cf439e073b0e741ce439c07370e6c1cd439a07330e641cc4398072f0e5c1cb4396072b0e541ca439407270e4c1c943920723 else 0xf421e803cf879e0f3a1e703cd879a0f321e603cb87960f2a1e503c987920f221e403c7878e0f1a1e303c5878a0f121e203c387860f0a1e103c187820f021e003bf877e0efa1df03bd877a0ef21de03bb87760eea1dd03b987720ee21dc03b7876e0eda1db03b5876a0ed21da03b387660eca1d903b18762))) else (if page<34 then (if page<32 then 0xfc21f803ef87de0fba1f703ed87da0fb21f603eb87d60faa1f503e987d20fa21f403e781e40f9c1f343e607cb0f941f243e407c60f8a1f103e187c20f821f003df87be0f7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d187a2 else (if page<33 then 0x103e207840e881c1036206840c8818102e0c4840b08151028204c40908111020203c407080d1018202c40508091010201c40308051008200c401080110001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd61fa83f4800e0fd01f9c3f301450fca1f903f187e2 else 0x10c62188430886010be217842e885c10b6216842c885810ac215442a085310a42144428084f109c2134426084b109421244240847108c211442208431084210041f883e107a20f041d883a107220e041b8836106a20d04198832106220c0417882e105a20b0415882a105220a04138826104a20904118820)) else (if page<36 then (if page<35 then 0x1148228c45108a11140227c44f089d1138226c44d08991130225c44b08951128224c44908911120223c447088d1118222c44508891110221c44308851108220c4410881110021fc43e887c10f621e843c887810ee21d843a887410e621c8438887010de21b8436886c10d621a8434886810ce21984328864 else 0x11c6238847088e011be237846e88dc11b6236846c88d811ae235846a88d411a6234846888d0119e233846688cc1196232846488c8118e231846288c41186230846088c0117e22f845e88bc117622e845c88b8116e22d845a863d116822cc45908b1116022bc45708ad115822ac45508a91150229c45308a5) else (if page<37 then 0x124a249049189221242248048f091d1238246c48d09191230245c48b09151228244c48909111220243c487090d1218242c48509091210241c48309051208240c4810901120023fc47f08fd11f823ec47d08f911f023dc47a88f411e623c847888f011de23b847688ec11d623a847488e811ce239847288e4 else 0x12cc25944b2096312c425844b0095f12bc25744ae095b12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094b129425244a40947128c25144a189421282250049f893e127a24f049d893a127224e049b8936126a24d04998932126224c0497892e125a24b0495892a125224a04938926)))) else (if page<44 then (if page<41 then (if page<39 then 0x134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44be097b12f425e44bc097712ec25d44ba097312e425c44b8096f12dc25b44b6096b12d425a44b40967 else (if page<40 then 0x13cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7136c26d44da09b3136426c44d809af135c26b44d609ab135426a44d409a7 else 0x144c65045128a24144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10141e28385068a0c141628285048a08140e28185028a04140628085008a0013fe27f84fe09fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc27b44f609eb13d427a44f409e7)) else (if page<42 then 0x14c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a5114a0293c5270a4d1498292c5250a491490291c5230a451488290c19a8a4215ba29045200a3f147c28f451e0a3b147428e451c0a37146c28d451a0a33146428c45180a2f145c28b45160a2b145428a45140a27 else (if page<43 then 0x154c2a945520aa315442a845500a9f153c2a7454e0a9b15342a6454c0a97152c2a5454a0a9115202a3c5470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a81150029fc53f0a7d14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac5350a681aba299c5330a65 else 0x15d02b9c5730ae515c82b8c5710ae115c02b7c56f0adc15b62b6856c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb15942b245640ac715742b185628ac415862b085608ac0157e2af855e8abc15762ae455c0ab7156c2ad455a0ab315642ac45580aaf155c2ab45560aab15542aa45540aa7))) else (if page<47 then (if page<45 then 0x16502c9c5930b2516482c8c5910b2116402c7c58f0b1d16382c6c58d0b1916302c5c58b0b1516282c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b0516082c0c48f8b0216022c0057f8afe15fa2bf057d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae9 else (if page<46 then 0x16d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d3c5a70b4d16982d2c5a50b4916902d1c5a30b4516882d0c5a10b4116802cfc59f0b3d16782cec59d0b3916702cdc59b0b3516682ccc5990b3116602cbc5970b2d16582cac5950b29 else 0x17522ea05d38ba6174a2e905d18ba217422e805cf8b9e173a2e705cd8b9a17322e605cb8b96172a2e505c98b9217222e405c78b8e171a2e305c58b8a17122e205c38b86170a2e105c18b8217022e005bf8b7e16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b69)) else (if page<49 then (if page<48 then 0x17d22fa05f38be617ca2f905f18be217c22f805ef8bde17ba2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6178a2f105e18bc217822f005df8bbe177a2ef05dd8bba17722ee05db8bb6176a2ed05d98bb217622ec05d78bae175a2eb05d58baa else 0x185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf217e22fc05f78bee17da2fb05f58bea) else (if page<50 then 0x18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298de018a431446280c4f189c31346260c4b189431246240c47188c31146220c43188431046200c3f187c30f461e0c3b187430e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a else 0x1950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324cca20c92192232406478c8e191a32306458c8a191232206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a)))))) else (if page<76 then (if page<63 then (if page<57 then (if page<54 then (if page<52 then 0x19cc33946720ce319c433846700cdf19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346660ccb199433246640cc7198c33146620cc319843304660193c197e32f865e8cbc197632e86ea0cb9197032dc65b0cb5196832cc6590cb1196032bc6570cad195832ac6550ca9 else (if page<53 then 0x1a4e34986928d241a4634886908d201a3e347868e8d1c1a36346868c8d181a2e345868a8d141a2634486880d0f1a1c34346860d0b1a1434246840d071a0c34146820d031a0434046800cff19fc33f467e0cfb19f433e467c0cf719ec33d467a0cf319e433c46780cef19dc33b46760ceb19d433a46740ce7 else 0x1ad635a86b48d681ace35986b28d641ac635846af8d5e1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d491a90351c6a30d451a88350c6a10d411a8034fc69f0d3d1a7834e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c1a5634a86948d28)) else (if page<55 then 0x1b5a36b06d58daa1b5236a06d38da61b4a36906d18da21b4236806cf8d9e1b3a36706cd8d9a1b3236606cb8d961b28364c6c90d911b20363c6c70d8d1b18362c6c50d891b10361c6c30d841b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c else (if page<56 then 0x1be437c46f80def1bdc37b46f60deb1bd437a46f40de71bcc37946f20de303b837786ee8ddc1bb437646ec0dd71bac37542408dd11ba0373c6e70dcd1b9865506e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d78dae else 0x1c6038bc7170e2d1c5838ac7150e291c50389c7130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf064fc6fb8df6013237d46fa0df3))) else (if page<60 then (if page<58 then 0x1cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288edc1ca0393c7270e4d1c98392c7248e481c8e35881378e451c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e351c6838cc7190e31 else (if page<59 then 0x1d5e3ab87568eac1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a8e941d263a487488e901d1e3a387468e8c1d163a287448e881d0e3a187428e841d063a087408e801cfe39f873e8e7c1cf639e873c8e781cee39d873a8e741ce639c87388e70 else 0x1ddc3bb47758eea1dd20074773000a32b63b907718ee132803b947700edf1dbc3b74a9488221db2083c76d8ed71dac3b540d688211da63b487688ed01d9e3b387668ecc1d963b287648ec81d8e3b187628ec41d863b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb41d663ac87588eb0)) else (if page<61 then 0x1e5c3cb47960f2b1e543ca47940f271e4c3c947920f231bbe3c847900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c047800eff1dfc3bf477e0efb1df43be477c0ef71dec3bd477a0ef31de43bc47780eef else (if page<62 then 0x1eda3db07b58f6a1ed23da07b38f661eca3d907b18f621ec23d807af8f5e1eba3d707ad8f5a1eb23d607ab8f561eaa3d507a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f421e823d0079f8f3e1e7a3cf079d8ee71e743ce479c0f371e6c3cd479a0f331e643cc47980f2f else 0x1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f921f223e407c78f8e1f1a3e307c58f8a1f123e207c38f861f0a3e107c18f821f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e)))) else (if page<69 then (if page<66 then (if page<64 then 0x1fd63fa87f48fe81fce3f987f28fe41fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e4993e1f903f1c7e30fc51f883f0c7e1013f1f823f007df8fbe1f7a3ef07dd8fba1f723ee07db8fb61f6a3ed07d98fb21f623ec07d78fae else (if page<65 then 0x205440a48141027204c407c8129024204640888109020203c407480e101b2032406080b9016202a4050809901220224040807900e201a4030805900a201240208038d95200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff732763fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec else 0x20ce4198832906420c64188830906020be417882e905c20b6416882c905820ae41580f7105520a8414c829105120a0413c827104d16fa4130825904a209241208239046208a3748822104320844104820103f207c40f481e1105207440e481c1037206c40d481a1033206440c4818102f205c40b4816102b)) else (if page<67 then 0x214a655485210a321444284850109f213c427484e109b2134426484c1097212c425484a1956212642488489090211e4238846908c211642288449088210e4218842908321044204840107f327441f883e907c20f641e883c907820ee41d883a907420e641c8838907020de41b8836906c20d641a88349068 else (if page<68 then 0x21c44384870195121be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e4338ca190cd2198432c86510c92190431c86310c52188430c86110c1218042fc85f10bd217842ec85d10b9217042dc85b10b5216842cc22910b2216242c085790ae215a42b085590aa215242a085390a6 else 0x22444484890111f223c447488e111b2234446488c1117222c445488a111322244444888110f221c4434886110b221444248841107220c441088191022202440087f90fe21fa43f087d90fa21f243e087b90f621ea43d087990f221e243c087790ee21da358087610eb21d443a487410e721cc439487210e3))) else (if page<72 then (if page<70 then 0x22c445848b0115f22bc45748ae115b22b445648ac115722ac45548aa115322a445448a8114f229c45348a6114b229445248a41147228c45148a21143228445048a0113f227c44f489e113b227444e489c1137226c44d489a1133226444c4898112f225c44b4896112b225444a48941127224c44948921123 else (if page<71 then 0x234446848d0119f233c46748ce119b233446648cc1197232c46548ca1193232446448c8118f231c46348c6118b231446248c41187230c46148c21183230446048c0117f22fc45f48be117b22f445e48bc117722ec45d48ba117322e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45948b21163 else 0x23c0477c8ef11dd23b8476c8ed11d9207647608eb91d623aa47508e991d223a247408e791ce239a47308e591ca239247208e391c6238a47108e191c2238247008df91be237a46f08dd91ba237246e08db91b632b246d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3)) else (if page<74 then (if page<73 then 0x2440487c90f121d2438486c90d12192430485c90b12152428484c90912112420483c907120d2418482c90512092410481c90312052408480c9011201240047fc8ff11fd23f847ec8fd11f923f047dc8fb11f523e847cc8f911f123e047bc8f711ed23d847ac8f511e923d0479c8f311e523c8478c8f111e1 else 0x24c0497c92f125d24b8496c92d125924b0495c92b125524a8494c929125124a0493c927124d2498492c92512492490491c92312452488490c9211241248048fc91f123d247848ec91d1239247048dc91b1235246848cc9191231246048bc917122d245848ac91512292450489c91312252448488c9111221) else (if page<75 then 0x25404a7c94f129d25384a6c94d129925304a5c94b129525284a4c949129125204a3c947128d25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b127524e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c9311261 else 0x25be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b3896692cc25964b2896492c8258e4b1896292c425864b0896092c0257e4af895e92bc25764ae895c92b8256e4ad80bb12b525684acc95912b125604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a1))))) else (if page<89 then (if page<82 then (if page<79 then (if page<77 then 0x263e4c7898e931c26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c18982930426064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e0 else (if page<78 then 0x26be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6934c26964d289a49348268e4d189a2934426864d089a09340267e4cf899e933c26764ce899c9338266e4cd899a933426664cc89989330265e4cb8996932c26564ca89949328264e4c98992932426464c889909320 else 0x273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b2936426c64d889b09360)) else (if page<80 then 0x27bc4f749ee13db27b44f649ec13d727ac4f549ea13d327a44f449e813cf279c4f349e613cb27944f249e413c7278c4f149e213c327844f049e013bf277c4ef49de13bb27744ee49dc13b7276c4ed49da13b327644ec49d813af275c4eb49d613ab27544ea49d413a7274c4e949d2194827464e889d093a0 else (if page<81 then 0x283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f293e427c44f849f013df else 0x28be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420))) else (if page<85 then (if page<83 then 0x293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a309460 else (if page<84 then 0x29be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0 else 0x2a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e0)) else (if page<87 then (if page<86 then 0x2ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515282a4e5498a9295242a465488a909520 else 0x2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac603372b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab699422ad855acab515692ad0559cab315652ac8558cab11561) else (if page<88 then 0x2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a20b8a5684ad0159f else 0x2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de)))) else (if page<95 then (if page<92 then (if page<90 then 0x2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e else (if page<91 then 0x2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e else 0x2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a90b5196a22d425a80b4f969e)) else (if page<93 then 0x2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df else (if page<94 then 0x2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f else 0x2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f))) else (if page<98 then (if page<96 then 0x2fbe5f78bee97db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f else (if page<97 then 0x303e6078c0e981c30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e0 else 0x30be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c30966128c249848308e6118c22984430866108c209840307e60f8c1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820)) else (if page<100 then (if page<99 then 0x313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c42988431066208c40988030fe61f8c3e987c30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c309860 else 0x31be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0) else (if page<101 then 0x323e6478c8e991c32366468c8c9918322e6458c8a991432266448c889910321e6438c86990c32166428c849908320e6418c82990432066408c80990031fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e0 else 0x1938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 25, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6489) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6457, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank50816) j)) : ∀ i<6489, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
