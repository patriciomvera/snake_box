import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
    let pair : Nat × Nat := if page<102 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x32dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0603378a010703bc042510030906025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f090102110803110e050c140b0d070302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010130ff02d11078061a4d070101e0100807040201f008040341050131ba1f200908703c070136bb0408250f2533070104b43284380c022806016e0c020424050103ad010503a9010503a038040321050130a303b357201d050101802d13031d181c070133d001801a030102e9019e2e31e1180809372024190b010c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,515) else (if page<2 then (0x19f2138030501c020180708070507013c0102039d300c03240502328c08670303202002021c0102300103101002020c0102380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020d0210010e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12040735b90210010707060301e007090b040401bd01d70713040501d709110a0441060201d7190b04033e060203d92fcc018d305001840c1108052d329c018d3001cf050a12010e11300c0236d703240428250602348467104039050432c302eb7c070e03102f080301c11e11010e050304872f8603b240280504049d2ebc03ee100f071a0719090433df01f808110721060201c030020501af30110f031e060230a102bb01801f10410603318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a40201018090201a50a2608020208070c0903070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d03150702019f182028040301c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090204872f8503b3231d1430070303c4041c190c050230e002cb20510f07290703018732ff38019f09110e082109042f8501eb04400c307f0901030420100d0402e933b40c022c300f0a07020e0b041c0f11030d0f0903050900,562) else (0x3a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605031801870e3304042eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301c11621030401c11f180304018631fe0808041438024e480d0a04050f210807120301e118060303338d03d83803190104070335ea44030e0e350c0308090231881f1c0445572907080201872d02a52d32a8045c35080303c0042510040331863b040801991c0c070301c01b210309050301c11f180705030c070102bc30fe3001c00f30050c10181d0a440d0e0201b430a303a33d0a04053f090b0a012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0101e02f32a5570801910843080201e01008073c05023801022020020218010230010310100202080102308601c01b21070188060333e5091728030185060331c604170918070f79080333e50642030e7706033c01031c01030c01032f8502b301e11e080408070103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b08320807150305070901060101318a018008391f1816070202a101a916320107100313090201b7180828040332c4018040270721060333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c0390610040301c12e09070f050201c0200f10030c06025b019d329b7c11180705050900,577))) else (if page<4 then (0x32fc0180610a054b060230871b028301804e12100146090201e10a0c083c050233fe07020e040501a708020707020f070334b30186020635b20712010e050301e0100b0404032d32cf018060220138070232fc0180611b0c050301d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050233fb300801c7040301af08093f040301e333c620205009112e080301cf210b0420050301c0270a0e040332c701af0f030534ab0186020635aa07083a040401af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d08030418060201bd330f0315050236ff010806190504019d5b30e672020c2f180f0a100b0333b62f091728034620080502bb01af14030602bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af1120011005033190018040150a040528080501c1061910010e060232d05c643e0d050234d6614e0303019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c41030401c01b21030401c0201c03040301e11c020432d001db101204041c0e1b01020c0c050800,555) else (if page<5 then (0x34e240150a04052f070336d7071110012e06032d33fb01b73018050333ac097603020211070301c0011f010e05032d35ae450304039d050a31040436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a03028f33fc61130830060336ef1001070729060301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb0188210704019f22020501b70a200304018e1130030533b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18040436e3380505120106070204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c090335ea470e0e350b04070237820c2c0202050236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a10500c050700,587) else (0x1bd2001b608120807120e090230a402f1017930050302a301af30030401da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050401c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301c01f19030430fc0190085808070321080101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c0c09030536da1104031c2506020c038408020b02151e13090236da28020636fa081904060e060230e0038c01020c091b130a0c1f0b0102e930bd02b10a3503021c082d4b0b022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f181906034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070101bb140c240402038c0441060e07060236da2503350403601f03060b0c21070332a55940241b091803180901039538040612030315080104872eea1c03a90188050233ae028308150f0c103511520a0231b8019f181804030189018734c80206061711080332d458680f04033001cf12120c30060201e0130c032d05022008781f2805022e2d33af01803e061427080201f92f8503ea0921050301c10e12030301e302a42f8502d80192200a070333c6112f0a0707031e08100609081b0204011e1202060a18191705022f8502b301b7092f1014050800,615)))) else (if page<9 then (if page<7 then (0x80802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c06035b34d60702077e0a20080231865b20083d1b060231865b200838061a0702318a0180083817050232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e9404128060232a4200180410f0f050c08022fac6401a8183f18110e321808330c0131b87a060859050201f92f8503b3372a050201b43293441b1205022f33e21a10191106025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f04042f853f02fc26090504030c0903041806032d33a4028408384f010207180a04030c0903150706032d33b12801c80f09100b04190a02319360206711050231f32070082b050101805b150c030917070236da301d0328050103ad30ce3017100801a0070230a502f16011013e060232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c2006021f01402830050332f003a64107142406032f8502b30180030531b87a064017050301b72808180402348512080711050331b80180400116090f07022e33e77606041706042d33f901af05080410010e090401ef08120807120e24050900,621) else (if page<8 then (0x1c030020401e0100e01090501042c040802051d04080101c02010080703060101b1020e020d053c07020291022e020805051c080230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c1304032ef1029544201807030c0d1c0a0235a90838510f050201b534a20102043856070332fa02b00a023c4006042c32fa01b2027c3f1829080d0a03368f381f06040334ac7d4051050a5c070104872f8603a9092d0f060233a3045d0a0557060102b343020402db1b3d41040201b632fc2040180f13070202f63d380952050101b42d5a2f338c08403d06510a0102ba33bd1453245006012e2d30fc03b33806064f080133d1610f0c4b050133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d0202d231d8107e2205022d34aa04018301072107022d34b2042054111f070235a60b010705050336da0c09031c050235a9083860040331924f10150338060333a34c030c1018060232fc0180610a05130602028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d33f25a1c09060333d1220278040f060236de1d020536e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090840050800,622) else (0x300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020a03040506071110050306013b1630140101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101bd4101180402019d020849040301c020100f0402019f213e030301c0201e0109060600,431))) else (if page<10 then (0x1e0180703020c060101d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b02019f28082104042d31fd018e11411e010925410a055b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e08320107071f080201c0011f18040401c02117070403018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05021001e10707090712070130010220200202100102380103180802021e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d06010180311106080a06013801021808070300,503) else (if page<11 then (0x33c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c142106022eea1b02bb166a1f4110080235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a8100a0e050332d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0404019f111001200e10070204872f8503cb3f1110060332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e051306055a03d50807050407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c0380703020c080700,586) else (0x400103200206030120100f077d050240010320040202020204030131b108473f0402201f0202300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060232d301a70821080711070230fe03d20f3a040330df039b2908110503019d31a9724e2e0a060330fe03d20f3204042d31d602a301c0040530a402a301be0230050402a301c0012f0805032d3294038d0742050401c03001070721060101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae297738040433ae29018827040401b70a2618040335ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e09035b34ab0801c0040433df01dd020601a7080623040501af300811040401c030020501c12f0807051c080700,496))))) else (if page<18 then (if page<15 then (if page<13 then (0x39f0105039b01050c0222203005040385012120040c0603300403050222060101c0011e020f0f060201b7091f080a0e0602039b2907090805020187339f380186210811070336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050401c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0101e0130507052b06025b32f5107e3b050333ef0f071208071917080230a403e102380710060201c0012e030432f004b7020536ef380709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060133ef0f07120f191f070201f00807030213060235901d04387f070218080336ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d42030210100202180103080840030120023e03013808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d0701083802026201032018020230010310100202300103100808090400,467) else (if page<14 then (0x398300c0309050202fd31d37e03040809111d110203180d01542b030608030904140901348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040232ae1818100f30031e07121c0a04212b0f0201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049201010180010160010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020003860d010202033030080131f3120e3e3a260601039f290204032119040f24060103af010503aa010503a7010503a2300c02220a0600,474) else (0x1e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e070133d1010532fc0180610f180502027e6010020d0603018060100c03050302bd60120306028e01801f020a020109080232d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d300c0309180c0700,387))) else (if page<16 then (0x4a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a0130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e010504080e0700,426) else (if page<17 then (0x318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb0196193128017709012eef03aa081376050130bd02b1330c11100403121c0a510c012eef02ea404604022eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060132f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e0302019e329f09681805023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070130a20390030710041559060a0e0b0101f831b3500c111007080a1c0a440c0233c80f30050c1018011c0a14300d0d0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b070135ea23160e0e0e0d280f090a012eef02ea40018904022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070118200180470e0a0910170909060c0333c903041d08141721011c4b040302070f0131e120018c0510050001800f0200,584) else (0x3381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030132bd61020c09085a061f0504380c0232bb7010124e1f09013709022f8501eb0180601f0903062f090233946d13601f03150703018060071805132907022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050402a13220071701153a20100a0233fe070920040433fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030101c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e05022f8502bb019f241d17060233af010340010320080202020602020401030201914d030a1202040809012eac03b337400907060101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d101878100900,507)))) else (if page<21 then (if page<19 then (0x368f01010180010131bd1b02db770e050204872f8503cb0f065a060132ee033c28121c060331fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f070310100202339d01020c09100f0d2313250d03400e0120010310023e03012001031004020202023c03011b03cc021c10053b07015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030101ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f020333980104329118370303019d2f8603ad022b400602339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d208160317600803033c28121c0a38070230861b02d801823018060234e90103400103100103019d3397090818110600,440) else (if page<20 then (0x41c027204016001010801020440020128010124010135ad7e0711312206011e0101100101380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b0133ef0140410311270702038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b09022f8502a26977110f10070201e32d34c7071148060360019b042216210603328f201030061d020517070a024028170505180605080101be1d021c010207070201c02018070302140700,464) else (0x38082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901a042018036071809011f01210d014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280901050108090232f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060132d42501b221070502018e301d1f0204031608000180010131d21603071007080a72150a00,470))) else (if page<23 then (if page<22 then (0x2eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f070133d6126e0301121b53030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0180711040201e01f020501f80703020c30060101d8081f060a2006022eea01ce7c4450012c1a29090133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a307700502019d329118106705022eac03a31027040303a310081f40050210081f3010050230a303a211081f310f1908012f85028b43250b370e083f0306080c0230fa5f202009050630b765202003183f0a07180a01018a31d502d2380199050230a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a040340090773040301c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf2907111160070101f82eea1b01fd66011e0316071809011c0e461001200102080102024002011030020104a82802012d32cf01f8071110202108014331d90661040240400202780820170400,527) else (0x1f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a64838060301b70a020401b709011618050210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f850104432eac048a03032eef03bb4f030320200202201808030132d65710461338060202e930a30382420f0d0e0507310a0201c1010501c0010e08210502338c03f301160404318a018d330f080a17070202be2e32cb437a160602019d5a2eac028b01c03f06042f85028b01c0013e111007022f8602a3101c018b1d2b090709016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f230402338c46038c0e0a07061521050a01358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101b90720190602060101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f043030230a3038a02022505022eef03902303022eef02ea20200905022eef01052eac03ad0204018005012ed702f4407f180500,504)) else (if page<24 then (0x38b3c020434d43503091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d403700760060102e9019e2f9f02b13f051c0f0a1c0a0235b2084837065206012d32cf01f80711014e070101fb04110748050101d83f3a1c0b47060101950e4403015a33d7790807090741080134af1301870302028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e030333e767020432f5304f1f040335bf010434e8010433a567070140050120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d84318081f190f0802020e0202040c30030133d010413d232f060130a17201e8093f2246070201ff061220040234c2087803030851271f040234b3770f131628060132be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f0402400102082002010232cf01807807110e2208022f8602b2018040010e111f080134ab087016092a060201ff050d1e121e190700,476) else (0x10300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f030501806f10060338060230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f3c0309181a0600,401)))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then (0x420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c0902038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db018003012ef102d92018077d06012ef102d50438070503308601e0220304308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01f020501fc0303060830060102d22f8501fd0180631704072d090101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f060308351b0800,478) else (if page<27 then (0x35ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d231f080135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd28077305012f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040101c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c01032ef102b13f110f082e0a04400a0103f0010220010304023e030134d66b04030439060136ae12160302200103040838030120010304100202020e0202080830030140201d0300,495) else (0x34eb3f0808317f0603018041023c040334881b023c5f200a0702018040013e040433b301ff212136103007040180411e2005050301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a11090103f031bf3c4749050232e102c90801884105025a30bd02b101020c0910170e1a09091c3b0f025a33a23c2522050330e60180063d0419060235af3c4738110502019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f300905037302018b062d050434b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f050401c1023c030433cd450f0a1312380a080335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e09070132f003e70721171109070801308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c02020808301f0400,540))) else (if page<29 then (0x329c06020402043703032eef03bb020432880105020c0204328c082f0303202020030102b1261909080503019d309101c03f07030770080234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f40110720390901319801e434183f292d1308025f30700504030180601f03020438070132e601800f0838111f0901370a012f85028b01c00f060208103109010180601f03020c060201eb01e01f060b050203d92f8502b21b021c601f0909030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f09010707020180601f0309053007010180601f03060b06020180601f060b01022d080101b543319742021c1f1108032d33e9601f030e07290801018901b532ac4808304e31080232ac01804708302106010180400b34031e0601019d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f060202bf019c31d43c4f3009070232ac01804708350503432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070101f82fcb02f402081c0a2a0802318a01800e290a2017200800,552) else (if page<30 then (0x7131b102032eef03902303032eef02f03f04086f060102f310020d0207086d08016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f043030333ae2802032eef0390230303028f31c1180b2d113707022f850104712dfe03bb03032eef03900204038b052b0303328a01042eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11806052d1111273f0c010180023e0301018001032004020202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040232b80908460402404002022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b3372020210600,401) else (0x3801030801030801f702051a0818080706020b01030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601373e02493e0504018040380601050c070132c401804027110a060101c0032d0807032607000180010150010108010204400201202002011801011401010e010132936e0c090401400102380802013c010238080202040402014002022504002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e0702358230305d3b050301af12020501b70a300707050235aa1237010605060101c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080102d0182a067805012ef01902b12821071709080232b8086f210400,427)))) else (if page<34 then (if page<32 then (0x6080103021c20070132fa310a1307045819080130a302da4071040232911868030201b430a103950d0c045907022e70329f205118060131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030233b209710303370920510612060107051c170a1707080a500f0b0133ad0704057b050230c702b30130070a7a070233b80104329b0e7203023384101a251251060230bd02c94807121c350e080131fe01c828010e090315160a080b0132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002011001020801020240020106020601051c2107012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802270400,424) else (if page<33 then (0x2d34a30711101a070529024f080c02349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030133d9018a2e0b040240010310040429040035b1102001a1040130a102da400302018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010230a302da30100905027132a3020430a3039d020433b4010532970c02040180050101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020333ad070920040231e0370205329007090917050231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717120602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030130a302da40030333ad070946040232a93d02022e338f202604021d20020232c2030c301810121c430901329010043d093f060101f0080703040602060103023c070133c901023c28121c0a3909015a33a026182f1029070101f0080721040201f00f020501f80703021c20280700,487) else (0x33a10291305602060140080110010308023e030110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207073107012d31d701d201f90621060234af020c640707020612090235a3070708040e2f0701039a4812030235a3070f12012e060135e301032d35b8020310010308010301e334dd020434850104358c010533d70186020435b1010503970801200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f182004022d33a901f807051c171808014001020810020133cb04086a061018200f090130ce018f100216093107022d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030334ab010433de4f070908050130e203e7070841050230a402a301af0f211907290800,459))) else (if page<36 then (if page<35 then (0x2f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001012e2d34b103035c018733d70187040202be32f408285f050235b2721d030235d3010334b3771003022d35b0020331d90187020334dd01820203080802022e3584080186040333a75e020334d001045c018734ce030433f601045d34b1020533d701050377020401b633a54f0f040334b3010533cf087e030435aa0708030334d8010433fe010435b20187020435b1010534a901860107040301e334ce09060140290700,406) else (0x30b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad023c7f04034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818020231d50478081205142008011b01d12c047c5010010f040a0109190e01400102300102041002010e010132c90180092d0400,416)) else (if page<37 then (0x400808030134a220204838050301f9328f030204010e03150908201f0a0631100031f3120e78040101f00f030204380601019c319001804718050201ff06030731050132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04025b2d33f82b027c0f07042d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f090712060235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f030535ab027c020d09060435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f062204022ef102a138080f0918070f0326180c0231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f040230e101a857060a20060201ff030607110f060202e833f60810180811070132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0101f730e1019f0838110f092e090231c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f05040180430c300404048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f29071306450308300c00,619) else (0x2eac038b183704022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c030130bd02d90830072e0602308702e73f210709253a080110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac350505174817100801038b18181f310f0601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030232933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800808310400,433))))) else (if page<44 then (if page<41 then (if page<39 then (0x1c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703670e01af11300106080e130a03019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0133b8010371329b4b350401018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490b0a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b0132c304082f3e02090701712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010333ae183740310500,517) else (if page<40 then (0x5c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a0601370b0004b1010133b601023388010232cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c7007016701c03e01060b010a65090132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f51506010f060231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f06016b01f50a0e03010f0c54090102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b06022f5801a60f08200a07070901180c0201c03b03011c050301c03f1105020414070201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a51360b00,534) else (0x1010020235ad01930a030301f80711070a050201f803042101200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d070135b11028561b19060101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e1514040334a50185180a1605023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2004370700,555))) else (if page<42 then (0x1ff03020c0720060201fb041111160906015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e81056050306024003011b0602042c35ac02047815060201fe01060e34050134b30f0840040434b3171030191633070132f102047818050235ad020183030335aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070135aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b072106022d35a4060819050232d67a062d13050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022020370400,489) else (if page<43 then (0x180010171329b0e2f040202f033101f4005013c010108100202020e30030108200202021e20030101fc030c1014140601329b0e67030202f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060101f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050235a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0404018831bd1b02ce2c083818080702100c0234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e0220080131b80180080633050201e332cf01807b04080713080235aa20204811050301f807050c040335802d0183030501fb04080911050201f9020421040334a240480f12050318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060233ef070f10040301885b32cf7a02047807110e110b02019d07030c12050301ff03110d0f05022e348401800870100612010e11380c00,509) else (0x2ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0309092f050101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070101fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a0101fe011110031a0607016a02140504013c01023e0204030101fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050101b432ca02022013060133ac01043381067a030232fb40710302019d309101c0490710055b080231e03709180851063a0800,504)))) else (if page<47 then (if page<45 then (0x31d401c03f030301b40101f62ecf019001cf290711090201e80306081007030e4809012f30a25d3004018c3f090817080a0c021f031d0a07100111070902019d31d1180e200a07091809031f05020a0f070a10010e090b0302cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012b01012ed44302b348282021070133d01107060317071a02033b0b0233c93f111003043907020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050101ff02070b2d050101ff090b0a23050135aa0838470404018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff0504081020060132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d070106080a09061a060101fe0111150219060101fe01090510050301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e0101820501018001015a32910410400501380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c043d0300,554) else (if page<46 then (0x1f90611110e08060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411101703020c07024302a40304053306042f852702b3102009060301020b0109180f0306090301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f851a02b13f09270602019d3091180e01b20e110807110a032e338f0818040230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae1810085005015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c026190703070703061848400c00,549) else (0x33d0180605150a36070335b2050c101d030c110713100b02020e0202040c0202080802025b2d33e0450183030507022d35aa0302033006012f33ff0184067203030e08022f33ff018a7503010d2b080135b2047515040235af01830e2a040135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a06012e33fb08100659110610090234d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101ff05030911050201a00f02070a050234b3010601e332cf018602770f120116090132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c06012d32ab335301ff0513095710250b0c0133d851019304180502019e32a929061f050333cd7c070718050333ef070f1004032c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a050301ff0503190f050203d930d90180030531a8310801990e08410700,548))) else (if page<49 then (if page<48 then (0x18060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c0411050131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a9372907070927490801140d021518101246080101b534a50477040201e333cf086f4005015b34b60864023e060135b2185f04040202023c030132e1038b3e08040202060202040438030131d240330233050134a504771030410600,377) else (0x20204030132cd0180600d0a070601490900018934a8080801a1050132f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b322e0402338c080204339301402130050102db16014021062a07015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b072807091906013393014039090f06011c184815150e060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800103200103100404030110100202100e0202180103080802022d328402a7080642570703180103080103020602470400,428)) else (if page<50 then (0x35db01032d35b0020334dd0182020334bd02730303368237020308010301e33398360108050201e333d70186030333f60f020333cf06027e040435aa010533d50277030532fd284f0708050333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030134a2200180030201f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060101f801061111050201f80712060a050220010308020e03013680361c0d040120010308040c03011b02cc02018c04031b02d1018903031b03cc020c200502081802021b02d1019903031b03cc021c040310100202100103080808030134b3770e030333c637061b0705012001031002060301200103100404490400,365) else (0x2d31cf01db0c090c06070301db0c090c0303017d080102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201f1030c15080403050c300a022d34a30f05100f03011909035b33c7030c090c0606030c1124400d0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330903090c0309020a0304051407180a0d023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d1030218038666030230b71b02ea10572e060130e21b02fa40261f060132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b04000180010130a302a3018f10100e22070103d931e101870302019d31d9503f04025b01b333c6221d050235d301032d35a8020331e1771020490500,545))))))) else (if page<76 then (if page<63 then (if page<57 then (if page<54 then (if page<52 then (0x1e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b09350340080101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030120010310010304400202083840030101e0100b04033e3b070101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d09015b34e60407090501200103040808030131d501e0100f410116200802600103041c020210100202700103100103040c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf01804c0400,421) else (if page<53 then (0x33f83e2f0302602002021b02d10189030333cd025b030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070034aa1028561b050101f00f030204050201f00f060318050133d010081c0d0e06010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101c801f90e01090601090807380b0101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c020738404e0800,372) else (0x1e333cf01800303028f33d279040e14060101f806011110050134cc1c040756050001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3020233f30201800301038d04030c15050104030b0103120601039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a3103e060701359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0233f403041807020b1102030a1023240e0201e134e40f0302329401e01f0908032d013f0a0a0235c601035b34ed020303a6010403a30104039e0104039b01040397010403930104180402621805030804020a040333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a3046710510500,385))) else (if page<55 then (0x2021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c910782105012d5b34a22068040b12080101f807030e10050101ff03050907090601442eab01eb01804808100f1003060b012f2ec1047c040232f3710b071d0458070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d10410401411f02022eef02b33d43081722070106022003011c0101411f0f130401080103021010030118074137040235ad7e06030501fe0105010b0d0a07011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f302022d33f10180030135cd69020235c838020335e818361c560500,397) else (if page<56 then (0x35ca6e080402046007000180010102041c030104041803010210020208081003016020025f040001fe0105040810060135ad01880b0d5e05000180010104021e0301040802020206180301181b02d1018d040204100202020e1003017a1b0e0301602002022d01f931e1280305090b0803041c0403011c03eb0202018001032001032eea1b03cc051902025d080035af7c06030301fc03030e10050132df1a02d92018072e07021d7c15030235af018b060f040135af01042d01042101041d01910203328e484f0821081f0e0a055c0b002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104012eef02ea40103605017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c020121050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e030108041c590400,386) else (0x1e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c24080201e31c0903050f06031404060b0708210702030319090305141c080206070a070504081818090202cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a011f0302043807030e280901071107090305071118190a021f0908010e0a181808021a02b10612070302040f20100b035b33ca2304120c180712090201a001901f090f19100f0a09021f050c010e0a170111070a0231d01f0504082709070f030a025b319702c80e1138090127090134c20103135a26030135ab0d12090803111c241c0a0130fc02d31868040233950161030201885b33ed01035e060235c109373118050134c2010333e76d020234f0066703025a13130301319902be1811380a17070232eb0e3249040301ff0302040810060135d73f0524070a1c0b080135a90f314908050333de09680602060a0701045a1c040204600700,626)))) else (if page<60 then (if page<58 then (0x34df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012201bd2302040811142a09012d018834a5047720060102021c030135ab027b080402020602020404180301280102020e0202040c0202080810030135aa103056040202e932ee3f29070a0e0e080230e101a84f08060a060108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306083040600800,366) else (if page<59 then (0x19e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b57030201e32b33a4304f05030808080301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf0187030334ab0186020435aa070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e010208080202060267030001e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd018d020234bd01042f34bb027e040231d901801202640500,375) else (0x35e301013481010132d0010134a704018d03010188010176010133d010205e040103053756040132fd3007094605017132a3020330a3039d020333b40c0241040132fa02b002010c092728080230a302da192f09072e070102bc2e31d0784705037131e0402026050133e3010232c620020132c7110e02080720180a1c0a0136a4010233e81b020135991504781505011001010840310d040135af7d0b09040108010134b975040187040231fe01c82f08040201ff090306040135c17108050401040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231e82020030331d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd0203018934b102032d358b0204018934af0204018833d502018004023591010435b110400303359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a07000180010101e32b33a408285f0601019d31d93003032e01e033ac28203f06012e01e033bb10291728070132fa2b4f10690500,420))) else (if page<61 then (0x35d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f1026104012ed803914603010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030135ab027b030332ad18039a4b080502020602020404087104002d34e102025b01032d34df02025b010334b301025b34b1020201e333d7018003015b34aa020301e333ce107904015b34ba71030232eb0e122049080601018934b17e030233d70a0272040233ce09074037050231ff01d808100305074101150a0233cf0878030301b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d040036946b0200,392) else (if page<62 then (0x2d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050103852d133f040102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e333ce18070161060101e333e60701035e060130fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e0802319702b0260202021c070234a3030309190b110440090134a60a031817090c3408012d34ba0203018934af094031050133c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d080234b1180a070f0a07180a0f780b00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db730200,500) else (0x33e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d0226040101c0300807040201c038060121050102cb26190908101a070102b41c251f17050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020201807b0400,456))))) else (if page<69 then (if page<66 then (if page<64 then (0x32a101c00206018801b60a3004050199072120040531c40108019d30a901c02e020807070301f10703042105020804030d090204251c09020a3505050707090117090202c910111e040402c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac07180238050401c0013703042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca0418070202021a1a090502d7021e0218050211080207070a100f121e070420010707050b050c08022d2f2d31ff01d709100f080430891b1b02b6120709040b380a032eea1b516a018f1030111f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f090810060401c00f120f0f050302ca4603071001030b0803308d02d70a2004060287010901ff010901e70109018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f38070504180805090902580801d8080305080304082c0d0c030a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e1221080606027901c02e0208071f070302c9102f09070f0603018d0401bc04120a04100b07020101870d00,546) else (if page<65 then (0x200b050703050307080101c020020501af18191004041c140c0309040f070302d90830070805030c140c100309030505090104010131e801e10f2116020f0703019f29110804042d31f202b8030e2a060107071f0b0202c9100f11080710070333c907210f110117070f09027901e702080e050401b60a2e02080718070307090f1907090f07080222070818090f030403090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e70205020902040803550401d20a0410040403410a0231a701e0100b04033e07025f010a019907070a100f11300802010e09010f08071908035b34a1030903090c0c07050a0a280d02319902be1802080720070331f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb01c0300807210101870900,515) else (0x2f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030401913f0a030604060707090f060201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c0404071908051507080c11100604018d01d6030709070307031902b1201f2101020c08022d02e303180404038907030e0a030b070201b60d040f0a1006040e0a07050a0a0709050a0a0201b709013e0403510291100f30050301af121f030431d0281703070717070302ac210137040402b7071107020f29070402d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f070307110604100f3803051220060106050301d70a1a030408019f102021050502ca3f0a170304060302d90804200c04060402ca460307110505019401c0042c010303070302b81f021e040602b423020b131a050208031a1f05010805021001d010080a0706032e070a0203890203051703040305090201ac102908100705030a090138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f030701870800,509))) else (if page<67 then (0x12061a10040302ca0f111f180a060301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b71826030534a3010508010d230a08040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f01090602050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090102be0117020f050302be010a03031506040401ec0405030338070201e019060533050207050309010f020d191f0a0202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c0013703042f8502d911180405081c0c1907050301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090619100f0a01870800,509) else (if page<68 then (0xc12200a18050201c0350a050c050302af2d11010907060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c16080101c020020501d7091e010513060101a31d020502a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040402c9070829040432a101df19030432a101c03008040401c031020501cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030301c0010e29040302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd3102050f3003070e050402c938020502b3013903061001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b7182405071201870700,447) else (0x10100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060107110709010818070202a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b060302c81003050720060201b531d101ff110718060401f709190f0818060232ae01c3080704040804030d0b04110f08024f01b0220e12050301b728080a040302b1070831040402b8081021090e060233c907110e11050402bd100206110e0208071906032001c018070514060301c02b0d030331a402a50106050c30070401c0032d030401a80705020a020e2008042d32fb01df0305338701d002052e2d32f901c01f050501c31c110304030c09030920040808032d32f901df030531c401b60a1f04050a0e020807120604070402a5030801c107073a04057501a9172a0601070708022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e0103060220030102ba0503071e23060208030a100f110f07032d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b7092a0402080106031f0e0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c1801870600,482)))) else (if page<72 then (if page<70 then (0x432eac1b08019001a6290705019801a60a0e0208071118090301bf1001b010200f06041001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b133070a070510090201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e07080201980401980c03101904060207090f03040201881100018419d40201018419d3020101e007090308044201870800,573) else (if page<71 then (0x4004020202020c0301083802022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f10040508040309040305070802328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d070201e3028d432ec70830025e019f300a041b02d1120703021329080331d501b3019f4104042f8501a201b007182206042f850107028f432eac01b301c00505432eac23019001a61a2018071101880b00,493) else (0x3090318090309070301e130f602b00807020f070202b1070831090e060202bb37020402e3070908040202be1e020407240c03040289100807040401fc031503090f041908030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102cf031d031b011507010711200a0e10060202bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c927180403080403210309060401e130be02e80f020f180702029107090f191006030e29080302040f090f090202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b000201f72f8502d32f0502080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e01890400,477))) else (if page<74 then (if page<73 then (0x32ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101bb0c1424040301c01b2103040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d33080130010124010122010102021b030201030830150a01019f1e2a030301bd0327180402019f1e301204020214020132ad01bb0b15240502019f1c25030301bb0520030332ad01bb0b1a1f0502019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f1041030301c719100f040234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e0202333007012701ff07031502190205032d0b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222018a0500,462) else (0x19f1e2003050183019f0d1e1321060401c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d0101c0031d030d0f0602141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101e103111020050401c007191c0311018c0700,389)) else (if page<75 then (0x2ed060a030308060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060130873602c910100b05081007090b0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030102e23e020220200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e20031008018e0800,428) else (0x2023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c0301400103019d31f62a0303100103019d329709080402071101061819060331c401c02e020807060202060202040418030131ef0103433196400302103002022f85038a02032020020220010310101003012f8502e3100305071910080201c03f0505080f0f070140010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f0702101802022f8502f3270810050201fb04030d040240010320010301c0201908040202060202040103019f302d03040301ae0201db120f01040801910900,395)))))) else (if page<89 then (if page<82 then (if page<79 then (if page<77 then (0x7111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad130903080435070102bc010602b9010602b4010602b1010602ad18040311300601030903190308040d28090102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e030120010310043c01910400,379) else (if page<78 then (0x200404030131d708100702031b1f080201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308101003012020020233b501032018080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d0301960b00,460) else (0x2a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f807030528050220010308010333ef010401b53393020402af180110040202b00304071a0f0602020e020204010302b00721030402bc0f0904030c060202af010602a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e020110010232812001c007110719070301a701c106110709171107100a0101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a0240040401990400,424))) else (if page<80 then (0x202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b2023f0201041d070102b7010602b2010602ae010602aa3c02010918019a0700,406) else (if page<81 then (0x2d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020101f90309020c0c042908021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070102b23c0201041802019d0800,417) else (0x2c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c2011050304070928030e070901a00900,449)))) else (if page<85 then (if page<83 then (0x4001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41040301a50500,374) else (if page<84 then (0x34b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060102b007071107042d070134e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817020f20090102a8090309040402bc080403211b06012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e04030f04029d070718060431d101f807110e0220070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007090805015001a8070a07013707022e308d02c91f04032e32cc1804020b06030f0c180419050201f811010609171107080101f00f03020736060240010310020601a90400,439) else (0x10501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b34b0020308084001a90400,406))) else (if page<87 then (if page<86 then (0xa010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e030102020c03010201fc01020403053302010a0b01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020105040503060a0e0802060809010f0820070101f00f03061b0502030309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010309030903090c0c1409010503050410080f07020c09070c080503030c091305030c110801030c0903090c140c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c01af0200,413) else (0x2b007070a10011f070102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b110701328801c10106030513200601b80a000602400301080103021030030102a4021303022501f8030411042d070132ab01f80711040332ab01f807070a10060201f906051309050202b0010631d101f80711040402b007070a0e02210701080103022002021010020201f80705130a20060102130a061d050101fb04030e27050201ff05011b1d050202041805011a060232ab01ff070a0709060301e404180504050302b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a0307080101c1030408090c200702210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202012501f801060502013908020501050c070320060101b70a0003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072701b30800,514)) else (if page<88 then (0x380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c19060102a1030b010b050b0218090101fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850390020102024003010401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101f9060a1719050201ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c05022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a07100602042501f8030601e1010601c1010601a90702055b31cf01f80106110e0703019907070a07070220080101f807050c111f01b80700,468) else (0x200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101ff04081014050201fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e01bd0400,402))))) else (if page<95 then (if page<92 then (if page<90 then (0x101002021808020234a7010433d001045b33ce1f030302b70718030333e8010402ab11070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e010080701c50500,320) else (if page<91 then (0x4040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e030133e804070904012001030408020202a10318090403080701041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb04002d34a8020301e333ce10030202b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff0305101801c90600,345) else (0x200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f806010e13050101f806011110050133cc1c04070401040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b0010502a504031110050133ca1e020302a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c03012008020202060801d10400,336))) else (if page<93 then (0x201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c10030108180801d90400,353) else (if page<94 then (0x1f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020202b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040401e50300,310) else (0x1df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc028d0200,278)))) else (if page<98 then (if page<96 then (0x1c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e402a90200,278) else (if page<97 then (0x19b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c902cf0200,280) else (0x18d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f02f90200,280))) else (if page<100 then (if page<99 then (0x5e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d0200019601010192039b0200,239) else (0x3501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006903c70200,218)) else (if page<101 then (0x2d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a03ef0200,245) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef0200,115)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6489 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6489, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1157,0x8003f418209904381ac0c2011,67,0x1a9487b07e511bc532c5e613e42b22548caa0155b2bf2577cb4e96ae320c6470c8a988d19826448c88190f322803f4ae88d601a123d2c6e80d161bfc2c6458a8bb314163e4c35f8804090a6154bfd99581e343c58ca899493288650425d8e5a119a23d07708ee91e0027c0ac6958a2e502f685998efa2bf85dd877c001b⟩,
⟨1211,0x1ac8cd105c02800f9074030413208703f81c40d6011,24,0x21ac4ea4684137f187012c06a4066b123a24d022f0bbd141664fc77f158a13f227c0b940bda1df4651024d0b33⟩,
⟨2052,0x8003f418209904381ac050011,41,0x139622f05654ad8959a1f2612ec78c95051010443481487df1e00563477c10b02b145ca05ed0b331c9c3934ca1993f1dfc64f8c9908a41c9823d057088cd2fba60d0cac0e49090a3bec77d0eff⟩,
⟨1781,0x8003fc1fa0c104c821c0d6011,55,0x31e461c0f191598477c37a957c266c4d2023818ab30f6389c9ca95952b625668773158d1df040e4858158a1c9a650cc9f8efe3288393845208f4119a227042104be1c982b8476280e40fb8036840217c432b039242428efb1dfe006c4fc89f02e502f6877d0b33⟩,
⟨2056,0x1b23d6469b849423111487f03f40fe07e83e41ec0f107402e814c09004381ac060020,15,0x5518a51913c18705cd837a12052e865ab8a9795df1dfc3bec81c9944⟩,
⟨2056,0x1b23d6469b82000fe07e83d81e20e8060829812c09004381ac060020,20,0x269055f0ac8880832386454c5599123220643cc8a15d12b1a5628b940bda16663be8bbb0ef8⟩,
⟨6489,0x3f219808003f41820bb04c821c0d6011,63,0x6cc8700df62bc257ccc8e1910321e57f0bd515a52e865cd8ad788080e8a2c7077087db0fa6615477487dc01b427e442104be2160562878d04bb1f261bd476280e410085f1000d89f02e502f6859998342fba65607248efb1dfe64c84520e4c11e82b844668e4e1df03c007268485328664fc77f0efa⟩,
⟨6489,0x19808003f41820bb04c821c0d6011,69,0x366012c043033593d60c9a4ef8c8d95e72bc2389cad599592bf85ea853a8a782e865cd8ad788080e8a2c7077087db0fa6615477487dc01b427e442104be2160562878d04bb1f261bd476280e410085f1000d89f02e502f6859998342fba65607248efb1dfe64c84520e4c11e82b844668e4e1df03c007268485328664fc77f0efa⟩,
⟨6490,0xfe060828413206b03000f8078032012008002c005,30,0x6a486b502c4142c35281b327083b847749943327e3bf84fc89f02e502f6859999321148393047a0ae1119a5ea8bd899581c923bec77d0eff⟩,
⟨1211,0x8003f41b80c104c821c0d6011,67,0x656477b987b288a6480aca16222b1a57f053c17432e6c56bc40407dc108412f88580f1a09763b1407218342fba64c84520e4c11e82b844668e4e1df03c007269943327e3bf8cad0b010e8a2c707c98ee10fb6615477486f50fa656283e8853b01b45f10cac0e491df63bfc4fc89f02e502f685998efa02d02010242801b⟩,
⟨1157,0x4001fa0c104c821c0d6011,53,0xc380de84278a09132e0cd603106fb04bb32b42c043a28b1c1f261bd43e987d10fb614ec06d016810842010c2a97c42f5464c8cac08a4328839247260e4e090a12f857088cd11e83b847748efe1df63bfcac509f913e05ca05ed0efa16665dd877c001b⟩,
⟨1211,0x67402000fd06e830414009904381ac0c000d,32,0x1a9034b021f11751fda389cb540cc0013e0ef477d958d1df0006c85810230cd641642221930090a5628b940bda166664c87270e4d328664fc77f0efa⟩,
⟨1781,0x49410007003041780a004f8264122087,12,0x22a8548ca22904420ae50c4ac692c920464164ac51728⟩,
⟨2052,0x67402000fd06e830417c0a004c821c0d6061,36,0x1de63b8878906bf2b30648487198b622e851147e50ee61df66518ca1993f1dfc56347b48ef821605628b9412c920461a9437a8444326064c824295fc17b42ccc77d0e5a⟩,
⟨1211,0x34dc10007e83741820a004c821c0d600d,43,0x330021d99491eb83c48ca886bf14f056684020e5a0976027c7731946328664fc77f09f02b1a3da4bbb0ef800364b2433590592b145ca035286f5088864c0c9904852bf82f685998efa114823d057088cd⟩,
⟨1052,0x34dc10007e83741820a004c821c0d605c,43,0x106c6600f1208383968ca48e4932a26560bd5036e097619b035286f5021819fc335905920464b242221930326422905708ee6119a23d077d8eff328c650cc9f8efe2b145ca05ed0b331df457f000d8485⟩,
⟨1211,0x6eaf3a010007e83741820a004c821c0d6061,10,0x35f86a52b3450c4402158a2e502f685998efa⟩,
⟨2052,0x35939d108003fc1fa0f907883a01820b7050026410e041,21,0xbcb2acc64847ac1034289c643c9db95d12b2a56c4acd158d2bf83da4bbb10392f886560ca89949⟩,
⟨1052,0x10007e83741820a004c821c0d605c,54,0xaa613b703a25a74b5596a828241a8c0f38c3921f64368c46987b322857446848f4b1a2c37f858e0b151766282c7c986bf100812ecc2a979032b03c6878b195132923968ca20e4c328210707708ee91dfa3c004f8158d2b145ca05ed0b331df45dd877c001b⟩,
⟨1211,0x19d108003f41820a004c821c0d605c,43,0x5ab80f3962221b46470c3d9910322857447a58b1c1766282c7c998551008656078d0f1632a2652472d19441c9865044520ae1119a23d07708ee91e0027c0ac6958a2e502f685998efa2eec3be000d841c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨2056,0xdd584001fa0dc06082c0140070035818403e005,16,0x2b283c6878b144603da1afccac0f002b1a5628b940bda16663be8afe0ef8⟩,
⟨1051,0x10007e830414009904381ac0c205c,41,0x43b1de66504a230cc03288565020d99491dc43c48ca888081cb43b98ca31943327e3bf8ac68f691df0006c20e12c9204619ac82c958a2e501a9437a8444326064c824295fc17b42ccc77d04bb⟩,
⟨3827,0x6c8c2000fd07c83c41b80d406682f016e0b0050026412c09104602200d604c,8,0x19564ea4976117526025d5877d8f00⟩,
⟨1051,0x10007f03f41820a004c821c0d605c,61,0x9840cdc1f7c5de86ce1e323bcc6bd8d490d6a3e4c57088cd11e83b847748ef82160107096490230d6e27c07260e4d32865f7430c84c9077a330004f836e2f5465607248efb1dfe043033606a50dea57f033f866b20b21110c9804852b145ca05ed0b33326412ec00d8e4e08363be8c9f8efe⟩,
⟨1051,0x8003f41820a004c821c0d605c,26,0xafb170f3238438cc591065288c566820d92c9088864c0c9904bb08383becac6958a2e502f685998efa2bf85dd877c0485⟩,
⟨1052,0x2000ff07e83041600a004c824410e06b,21,0x15f62e1e647087198b21f945118acd0efb2b1a5628b940bda16663be8afe17761df037d820d9023⟩,
⟨1211,0x7042000fd06c83041600a004c824410e06b,35,0x4540b3212692a5254bc9001048208c579c8ab95f62c446368c37991c30c0438cc5a98b231623becafe1776207237d820d902320b25628b940efa17b42ccc9d48ef8⟩,
⟨3827,0x7c83c01d20ce06403040d6060,12,0x188630e06960f191a1065107268e4e328664fc77f0efa⟩,
⟨492,0xe004001fc0fd078039c1bc0d006603281900c1058028013c09c04c824411808803581740b4005,35,0x19ac34406a31e2c28f835f81ec1cb43bccb2716602e9029b4c8898d230e061b4c3591501dfa3c00c958f692eec3be053c14452bf856344f8158a2e502f685998efa⟩,
⟨6489,0x38010007f03f41e00d106703301900c105802800d605d,25,0xcd1198028f8ca48ef3146e34b0536991131b05990ca1993f1dfc27c0ac6958a2e502f685998efa2bf85dd877c0d48⟩,
⟨492,0x11087f02000fd06c83041600a004c824410e06b,47,0x61b410f914b227c4120cac81ec2e6054b493495292a5e5c34b4b0dda240c5b3cc8b0efb2072007c00d90b02046416437a841c27584eb89d48a71288a12ecac689f02b145ca05ed0b331df45888afb0df6083657f0bbb0ef8⟩,
⟨3827,0xfe04001fa0f006c83041600a004c824410e06b,52,0x2f0202c4aa06a51e2c20200da0e5a1de6412010f166029703bf877d8eff1e00007c00d86f51b864ea453c18f31d8a5d0053699102eec588877c0df60836421499a916d30ee408c858189b03d829c4a2284bb2bf856344f8158a2e502f685998efa⟩,
⟨492,0x7f02000fd06c83041600a004c824410e06b,26,0x902952f2ea43bcc536991003d8588877d89f02eec3be081c8df608364b54ac89445097657f0ac6958a2e502f685998efa⟩,
⟨3827,0x74032018c07e83c01da0e006402c015a0a004e0244110087,6,0x8a81664209049a4a949157⟩,
⟨2622,0x10007f03f41e00e906603041600a004f027013206b03081740b4005,19,0x19ac34406a3147c3c5840401b41cb43bf477d8eff1e0027c0b940bda16663be877c0df6⟩,
⟨492,0x2000fd06c83041600a004c824410e06b,59,0x310461c0d2c1e323300ca20e4d1c9c28f892c12471de64cd4ae90a6d1bb445b4c6c99112d9c4814c32187030f66478c8e991b324007b0ac88a78288a4b5425d93a9275c4eb077d9943327e3bf84f8158d2eec3be081c801b2160106c81190592b145ca037a95fc17b42ccc77d041c⟩,
⟨492,0x10007e83041600a004c824410e06b,16,0x2c3e644c53c187a1f9445dc0f6102313e03be0858158a2e502f685998efa⟩,
⟨492,0x8003f41820b0050026410e06b,36,0x28625114351959410103c5078c995132923968ca20e4c32822290c991930088807b057088cd11e83bf4780158d2b145ca05ed0b331df457f07b48ef8003612146fb041b⟩,
⟨492,0x4001fa0c1050026410e06b,47,0x6444ae90f4b323a646c58c8a0b2c443e4cc2a96ae100865606608f141e32654466c19491cb465107261941114864c8c980444259207b06fb041b15c2233447a0efb1e0027c0ac6958a2e502f685998efa1ed25dd877c0485⟩,
⟨492,0x2000fd060826410e06b,65,0x147523d85908aa4173e2c444f10aaa16ae0cec5578c830cc131023d60c89190f02a84e549db93b92f54565435f99581e283c64ca899491cb465103518e4c328264c045206690888111c9c2137f258a2f305e781ec090a2b8446688f41df63c00c998efd2b1a5628b940bda16663be8afe0f692eec3be081c801b⟩,
⟨1051,0x6f5f3a20c1054026012008a03e01e00e006b0308080032005,32,0x1ac41370c0f853e129e30882ec027f02480218092807b02d4202c57088f41d243a94c998efd2b1427e44f8172817b43be8be2010b01125e741aa0b33⟩,
⟨1052,0x3647ac9cbb84001fa0e806e830414209004381c00d6061,39,0xc903348dc328303d3c893902d083630e4044858706a83becc998efd2b1427e44f817281df43e447b48ef820721e145e6179d114807a06fb01ec32b0654400d8bda166623d057088cd⟩,
⟨1157,0x6a7419806b0308170022005,3,0x12b40ef8cc1⟩,
⟨1051,0x3647ac9d4e84001fa0e806e830414209004381c00d6061,34,0x8938c39083602242ad16a8282412140620444083822900f40df615c2233447a035432663bf45ed0f911ed23be081c801b03d81e145e60b332f3a5ea8cac1951⟩,
⟨1052,0x1bab0fe84001fa0f107403040d6061,21,0xb1914163d2c7c995d12b186444c8e991b1df627c0ac6958a2e502f685998efa2eec3be0c2a9958⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1051,0x1b23d64ea742000fd07883a01820a1048021c0d6061,36,0xd7e557820b99121a901214ae881da19b00550ad78cc12e6c5ab8af9962208363bf477d958d2b145ca05ed0efa2bf85dd877c001b17982ccc79397aa2ff6656020e1951⟩,
⟨488,0xdebe74049410005082600d6005,4,0xbdc16240f41932⟩,
⟨1051,0x6c8c2000fd07883a01820a1048021c0d6061,14,0x20d9944328222900f4195832a22b8446688f417b42ccc00d81ec⟩,
⟨1052,0x36440cc050826012006b030817006e005,17,0x1a62f324ffcbfb866b01fe0328222193032642290ca09944329223d057088cd⟩,
⟨1211,0xdeb66883fa10007e83c41d00c1048021c0d6061,33,0x184f2f2e2c645d18f4b1b863e4805e15d12b945630c88991d32363becca90e861d4a3a48ac6958a2e502f685998efa2eec3be081c801b0b1207b02221930⟩,
⟨1051,0x2000fd07883a01820a1048021c0d6061,52,0x187059ac044955b2f326418bd319120188570033596d428245c2cb0c16222bf212ecb57041c0bdc11102c4993003d064c845219413288652420d8ae1119a23d01aa1943327e3bf84f8158d2b145ca05ed0efa2bf85dd877c001b03d81e145e60b33⟩,
⟨1052,0x9282000a104c01ac0c0005,11,0x7a0cac08a41c92393057088cd11e83bec77f8efa⟩,
⟨1051,0x8003f41e20c1050824010e06b,19,0x22900f4173732b05d04ba48ee208363c9c57088cd11e83da477c041c03d8006c5ed0b33⟩,
⟨1211,0xdeb899c0e20410148080032005,2,0x4240124⟩,
⟨2052,0xce884001fa0c1050824010e06b,43,0x2c645058f4b1f265418aca91ee224e443440584bb0ad63be4c2a983403d4656078c995132926510ca088a415c2233447a0efb13e05628b940efa2eec3be081c8785179e2f3020e01ec00362f68599841b⟩,
⟨1051,0x4001fa0c1050824010e06b,30,0x9ff81b6034c5f70bcc983330602ec02520f1208886560c9801e83264201020d8ee6328c650cc9f8efe13e05ca077d041c03d8006c5ed0b33⟩,
⟨2052,0x6c8b3a024a08c028413008a03581840b4014,14,0x2ec0d5206461c001aa1943327e3bf84f817281df41e142c49932⟩,
⟨491,0x6f582fc17c0a004001f20f006082c0122087035818403e01d,32,0x313e40c80f5894312ca19b85d801b41e242b847730efb1dfe6518ca1993f1dfc27c0ac6958a2e502f685998efa1ed240e400d994132886524ca89958⟩,
⟨491,0x67402000fd060828410e06b,64,0x2b804dccc8898de204a64148a6954c2ab65528baa13012d5c07ac1de8cc006dc0550bed98492f4a1c04c27979b2f305e5c40219490986654433f85ee0d6e656020d05890d4a4af8c991943327e3bf84f8158d2b145ca077d17761df040e43c28bcc08382f6859984be25a6043c968041b003607b0c998efd⟩,
⟨2056,0x34df9a208003e41820a104c024410e06b,37,0x18c432244050ad40dda25f0409477c8cc11b86358061c81540648046c04485ee083416241aa158a13f227c0b940efa0838006c5ed0b33097c5e74bd5195832a26524ca21941⟩,
⟨2622,0x33a210007e83d81d00cd06082c012208a035818407c01d,27,0x3c6433d12ec101664188eb991232285744ac6958a2e502f685998efa2eec3be0bee995832a26524ca21941114823d057088cd⟩,
⟨471,0x19d107c83a40d6005,10,0x61c81d71df26524ca21941114823d057088cd⟩,
⟨2622,0x4001fa0c1050821c0d601d,35,0x330451f015420722f30bd519580d6e27c0ad886bf0d46202077e92d3083610700f6195132926510ca088a411e82b84466958a2e502f685998efa03ae07ac00d8ef8⟩,
⟨491,0x2000fd060828410e06b,47,0x9fc17b052a0ab428f840591d7322857440eb95b10d7e1a8c404179d32b06544ca49944328222900f5810f25a64b4020d841c0f0a2b8446688f406a864cc77e89f913e05634ac5172817b42ccc77d17761df040e400d81ec⟩,
⟨1051,0x19d10fc84001fe0fd060824410e06b,38,0x69d89342cf840945d809131e324bc44c41595288c5668ac6958a2e502f6859995fc03d6075c00d8ef81c983be8c1a195832a26524ca21941114823d057088cd316c6450c621912⟩,
⟨1051,0xce887e42000fd060824410e06b,48,0x5ec0ac82c486a30e7e43ec6b00d091ba034586ff0b151766282c35f8f930836202c8eb988d32280d507708ee91dfa27c0b940bda166640e40f601eb03ae006c77c0e4c1df45e74c2a995832a26524ca21941114823d057088cd⟩,
⟨1855,0x1a6f13383e41ee06b,16,0x1632282c7c995b11e962ccc4f8158a1c983be8c2a995832a26524ca21941⟩,
⟨2056,0x353a24a0cf03f8140098048021c0d6061,33,0x2f308880ac82c499300d4643ec6b00d091ba034586ff0b151766282c35f8f9306a83b8477489f02e503be8bce985532b06544ca499440e7464cc77e8b33⟩,
⟨2323,0xce888743500ff074030412c08703580c0040019,28,0x214a4638816910d101630e4092008906a8563400d8e4c2f3a6560ca899493288650445208f415c22334acd158a2e502f685998efa⟩,
⟨2622,0x2310ff07f02000ff07e83e41ec0f106082f816208a,5,0x12052acc5478a9c95fc⟩,
⟨490,0x33a210007e830410e06b,56,0x205034ec489967c126815ac5d801ea1e3228f84c41595288c5668404073a31886470c9098b6313e623420d99123220643cc8a15d10e7e60d0cac195132926510726194103ae229057088cd11e864cc77e958d2b145ca05ed0b331df457f0bbb0ef82072006c0f601eb⟩,
⟨1051,0x1a6f0fc84001fa0c1048021c0d6061,40,0x147c3c68a2304a42862202022201a61e0027c0ac6958a2bf840e400d81ec03d664c0c9901ea311a62d8c8a1921321e6470c88073f1df05ca05ed0b331df45e74c1a195832a26524ca21941⟩,
⟨2056,0x1ac9ce806781f20d9064830416e098048821c082037,9,0x1077034259f06e1801b2f3a6560ca89949⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨2323,0xd4e87e41d00d8064828012208703881ac0c205c,18,0x83f098803be24d069d8bb01666006cc38191431886448c1a195832a26524ca21025⟩,
⟨1051,0xd3787e42000fd060821c0d6061,36,0x21044bc478d09131010106c77c8c3901125e74cac195132926510ca083541e0027c0ac5172817b42ccc77d0ef8003607ac2f70589326407a80f61870311a6450c621912⟩,
⟨2056,0x9283f210007e83e41e20e0060828012208a,17,0x152f2bbe4818ac89445288c4bc4ac6958a2e5057f0c5b1914322a643cc8e1910⟩,
⟨2323,0x37ada6ece808843801a808003041780b0050024410e0710358184040019,37,0x1851162a0a2817b01680d92250c3ef86a5206650c45948f92288a511857088cd11e80d507708ee932a43a187528e9213f227c0ac6958a2e502f6877d10390216006c5d80b33⟩,
⟨2323,0xfc84001fa0c1048821c0d6061,61,0x115b209033006840ccb1a1e24d048298302fb240941450c3b05ec048c0b40141084026204898bb01e242020ca4995132b017cc25f0ee6119a23d01aa0eff328c650cc9f8efe13f227c0b940bda1df42cccafe0ef8207207ac08585893264006c3bc01ec03d46440c38189f316c6450c9f041b⟩,
⟨2622,0xce809284620a004c024011407103581840b8005,23,0x37f823294310e3e0698bc7181b2f3260c8c1804b2093412905d80b3313e05628b940efa0ef01110c981932⟩,
⟨3827,0x20d0fc84001fa0c104381ac0c2030,60,0x16323e4cc2a95b132b04298789157c0fc447ec88114310a88152c2a607df034c09fc09c979915c23b9846688f41df66518ca1993f1dfc27e44f8158d2b145ca077d15fc1df0042c3bc1911315664f820d82f3088864c01aa0a3e122664502f70589326407a80f581ec003640e45ed0b33⟩,
⟨493,0x10007e83c018207e03801ac0c2005,11,0x7b47c999581e323c487731946328664fc77f0ef8⟩,
⟨3833,0x7e42000fd06082f813e08703f01ac0c2030,42,0x9e20f92279e049077b87e203da233447a19521d0c3a94749193e083628f881c866b01885e9877985ee0b12006c3bc01ec0888244cc98193203d45114afe158d2b145ca05ed0b331df407acc5b1914⟩,
⟨3833,0x7e42000fd06082f813e08704001ac0c2030,45,0xef7096a4f3c87d846521ec37f858a8a0b1df23b84774993f1dfc27c081c988d08366144bc6066b01885e9877985ee0b12006c3bc01ec0888244cc98193203d45114afe158d2b145ca05ed0b331df407acc5b1914⟩,
⟨333,0x3f210007e830417c08704001ac0c2030,46,0xa6941201fe652478b995132b05e740d30ef9288a650cc9f8efe13e05634ac517281df43e44afe0ef8316c6470c880a3e322807ac81c8bda2fee19ac06217a61de617b82c48b3300361de00f60444122664c0c9901ea⟩,
⟨3827,0x67404421fa07e83e41820bf04501c00d6061,18,0xa978f172bbe1afc35292062b225668a189943327e3bf8ac5172817b42ccc77d191c⟩,
⟨333,0xfc84001fa0c104381ac0c2030,45,0x15662b623e480920ef70fc407b45d9814d119a23d0ca90e861d4a3a483bc1921323864f820d94451de628f848985ee0b1264c80f6001b322a643cc8801ea20723be0afe158d2b145ca05ed0b331df407acc5b1914⟩,
⟨333,0x7e42000fd060821c0d6061,27,0x26200a694451de628f84899915316c6440c8799142b1a5628b940bda16663be8afe0ef82072006c0f585ee0b1264c80f501ec⟩,
⟨1051,0x8003f41820be04381ac0c2031,44,0x30aa2c70cac01ed1e245d0c4a195df2b5c1cfcad88f4b12c86470c8a98b6316462c4881144515c23b987708ee91df66518ca1993f1dfc5634ac5172817b457f077c001b03d607a84c409651df425884a90b33⟩,
⟨2323,0x4001fa0c105f821c0d6061,25,0x175403681afcae886a514f05668a188efb1dfe650cc9f8efe13e05634ac5172817b42ccc77d17761df0006c0f5014d⟩,
⟨352,0x8003f41ec0f1060821c0d6061,28,0x2c05cdccac17412ea45d50ba495d11df6650cc9f8efe2b1a5628b940bda16663be8afe17761df0006c0f5877803d807a80a68913⟩,
⟨2622,0x37560fe03b01ac0c2037,9,0xb1c1766282cc2a8f9332b03b847748b33⟩,
⟨1523,0x1bd7d6469bb3a010006082f014009804381ac0b0020,9,0x5f30e482e8cbfd979d166640e42c49932⟩,
⟨313,0x8003f81fa0f1060821c0d6061,54,0x843189f0fbe2e8c39201392f325fd8c2898501632282c7c905f31b865728ca48ee232a228f857088cd11e865487430ea51d245634afe0f692eec40e400d81eb0b1264c83bc01ec03d4053420d89131e4e3d2c53909f02b141cfc0b00ef82e502f685998efa⟩,
⟨313,0x4001fa0f1060821c0d6061,9,0x15b102720580ac5172817b42ccc77d0ef8⟩,
⟨352,0x4001fe0fd060821c0d6061,29,0x1944065830e061c81412b7657440f695b11f280d5077f158d2b145ca05ed0b331df45dd877c001b0b1264c80f501ec029a106c4898139⟩,
⟨493,0x4001fa0f6060821c0d6061,31,0x13002a5979d147c65606e181b42c3e574477d8eff13f227c0ac6958a2e502f685998efa2eec3be008585893264006c3bc01ec03d4053409c8160⟩,
⟨313,0x2000fd060821c0d6061,59,0x24e4400815930626080bcc985230a22c705058f920be6370cae50141176065240da0f1732a228f839f8f4b03da058009c841b122605343bc0ee11dd23bec77f99521d0c3a947491943327e3bf84fc89f02b1a5628b940bda16663be8afe0f692eec3be000d81eb0b1264c80f501ec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨313,0x10007e830410e06b,19,0x2e8c701979d1b8665600a38e4902721624c9901ea03d8006c81c8efb1dfe2ccc77d15fc⟩,
⟨333,0x118830414009104301ac032005,24,0x24810804c40fac097c233447a172817b416a861c808906a8393077d179d32b03bb05998eeb159a48ac7d18ae1⟩,
⟨333,0x2000fd06081ac032005,40,0xa9809fc7d3943105e60698222014d326007a0c990eee24543e8cc8799142b7630e4085808906a827e44f8158d2b145dd839f8ef82e502f68bce99581dd817e02d50e4c1dd604e477d0b33⟩,
⟨22,0x67402000fd06082400d6019,72,0x25185af4b3686bf2ca434243528d6808b04890a0a04f4242c6348c43990f18725358ae885011012174c6e18f161e320ac813f800608a81290179801608883bec780192b13f25634ac515fc2eec37bc39f8ef82f3a5f10c1a19581dd86524ca219410bf016a87260eeb049000000a6835413e05ca05ed0b331df448409170fa4325e64c0c990139⟩,
⟨352,0xd37e68846211806082f014009104581ac032007,21,0x1214084030e412184c809e8621cc3808cd11e827c0b940bda0b54393077d0b33159a48ac57084be⟩,
⟨26,0x35920f907483040d6004,8,0x343c506960f0017b42ccc7b49949⟩,
⟨22,0x10007e83040d6019,30,0xb012be002c64c87770fa33228574400d0000029a17e01aa158d2b1457f0bbb073f1df05ca05ed0b331df45e74cac0eec328865047758139⟩,
⟨26,0x10007e830412206b,33,0x6bf0d4a51187d912c5259257f077618b61ddc3e8cc8a15d11e2c39682bb80161c986524ca219411e005dd8ac6958a0e7e3bac77c172817b42ccc77d0139⟩,
⟨333,0x2000fd06081ac03e007,47,0x5af4b018d091bfc09181e1959a049208e835f86b713e05ec4cac0eec1e326484c87877b08880068c9819321ddc3e8cc8a15d11e2c39682bb80161c986524ca219411e005dd8ac6958a0e7e3bac77c172817b42ccc77d0139⟩,
⟨352,0x33c0c105b827c13208b,2,0x9c2121a⟩,
⟨22,0x8003f418206b,46,0xa680000d4a03100b0044400341998c9819321ddc1dec9078fb31f46621cc46990f3228574478b0e5a0aee0058ca499442f541cfc726194132b037bc7758eec02725dd877c15fc06a83c00ac6958a2e502f685998efa⟩,
⟨26,0x8003f011606b,7,0x37887260def1dd83bbc81c8efa⟩,
⟨313,0x6eac2000c104f02640d6061,30,0x4b910590d5c06d433586a532642290ca099441ac0006c6ba068d1b9c37bcbd50f8c1bc4656057088cd11e827c0ac5172817b42ccc77d0016⟩,
⟨333,0xa001f40c204101f00e0060020,3,0x1b745d90b00⟩,
⟨437,0x37afb22060826411408003e01ac0c205d02d015003e01c,38,0x38a06601b8660348ed979e261c185832686c40bf63548ca1993f1dfc27c0ac6958a2e502f6877d06a8166637d8bd8981d28144dfc997066b32642290ca09944329223d057088cd⟩,
⟨437,0xdebec882000f1060826410e08003e01ac0c205d02a007c038011,41,0x10cd2b341f7c7c280da162a14ec6e6850b036a3b8477499521d0c3a94749158a13f2006800b001b0d6e27c0b940bda1df41aa059997b12f8861549bf866b32642290ca09944329223d057088cd⟩,
⟨490,0x1bd7dd504001820a004c82040d606102e80c003e011,58,0xb0196b932424ed8c4116bd01340270684036307c256c4acd00a71ec23e146998bb117662c04ca90e861d4a3a48ca3158d2b14006800b0f17328664fc77f0e5a00363bb0c9908a432826510ca4995111e82b844668df62f205f100a697dd0d501adc4fc89f02e502f6877d0b33⟩,
⟨491,0xdebeea82000ff06e030414009904001ac0c205802200c003e011,56,0x2c065af4b5c99212b6234209db18821ec2112c04d009c0d9a14ec01480da05e81f7c866959a06a86518ac6958a0034005878b9943327e3bf872d001b1dd864c8452194132886524ca888f415c22334bd897c409f61ea036e89f90d6e27c0b940bda1df45f743540b33⟩,
⟨437,0x6f5f754100060826412006b030817403e01c,47,0x1b2058a8f8503d62fd46b681b503d405344b9137f0cd63b8477499521d0c3a9474909f9002c3bb078b9943327e3bf872d06b713e05ca05ed0efa0d502ccc6fb0444326064c8452194132886524ca888f415c22334bee9855⟩,
⟨490,0x6f5f754100060828013209003581840ba01f,21,0x1ea0cdc25c84f8172817b42ccc77d0444326064c8452194132886524ca888f415c22334bee81b5⟩,
⟨491,0x1baa12507e028011008003f014209c04c82400f806b03080f006001f,37,0x15b127543d847c28c3b17621abc0cd090a1dfe65487430ea51d246518ac509f913e05ca077d0b331e2e650cc9f8efe1cb4006c776193211486504ca2194932a223d057088cd⟩,
⟨437,0x37afbaa080030413209003581840ba01f,56,0x313448287ff14fd205225184b281eb32281a305e601ea2d3a342022585341aa4032834486850d1a19fc34801b52fba5ec4bc80efb2b1a562800d00161e2e650cc9f8efe1cb4006c77606b713e05ca05ed0b331df41110c98193211486504ca2194932a223d057088cd⟩,
⟨437,0x1baa080030413209003581840ba01f,40,0xc2c17ecbcf17ab2fae05344b9137f0cd635486ba068d1b9c3e2c0da99521d0c3a947491943327e3bf84fc801632642290ca099443292654447a0ae1119a1adc4f8172817b43be83540b33⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨437,0x40018209e04c81ac0c205d,61,0x1338015445b4c5a987830de61b4c84115f080010ec98083ca1aa43300bd886890d061a147c5866b1bda41649629023259212f80da99521d0c3a94749158d002c3c5cca1993f1dfc396800d90b01dd85628c9906b713e05ca05ed0efa0d501a94452194132886524ca8813911e82b844668b33⟩,
⟨170,0x1baa080030413209103581840b8020,48,0x267002a88b698b530f061bcc369908087c10ec98083bd19800db80aa010c0cfe19ac82c9023259212f8ac68f17328664fc77f0e5a21605628b940bda1df406cc6f0001600363bb0599993211486504ca2194932a223d057088cd⟩,
⟨490,0xd3705f825010006082c014009d04c822010e07c035818407c011,31,0x2c705d987db1f0a0368a2307df316a3fa0c3d0fe415c2233447a0ee11dd265487430ea51d2427e44f8158d2b145ca05ed0b331df4005800d940a⟩,
⟨490,0x37541f00bf04a022010006683041600a004e82640f806b03080c003e011,46,0x74096bb2aa255506840a370f1a033025380a00fbe30ec1381029205440b018d01ea15c2233447a0e921d4a3bfcca3158a1e2e3968caa1947328664fc77f001b1dd86504ca2194932a21adc4f8172817b43be83540b33⟩,
⟨490,0x37542300bf04a023c11008003341820a004e82640f806b03080c003e011,51,0x44f8a5295b01d025ab0b5f16bd2d3a3e146840b1908961f6c29d87dc1d8a036807207e203d4642046688f432a43a187528e92328c56284fc80161e2e3968caa1947328664fc77f001b1dd864f8ca099443292654435b89f02e502f685998efa⟩,
⟨490,0x1bd7dd5040018209903581840b801f,60,0x24704ed81de878d04e005a0816031a0fbe3f9085c91da23c2621cc3d81ea029a03fcc2a97fb2fba5ec4bc81943327e3bf84fc958d2b14006835b89f01bc225c8b940bda1df406cca05132e0cd6031022200aa3260006c77606a81666378000b193211486504ca2194932a223d057088cd⟩,
⟨170,0x2000c104f02640d6061,40,0x30925f606f3014d17643e2c0f50972015406cc6f001b50d501adc352993211486504ca2001b32923bb0ca8813915c2233447a0ee01dd265487430ea51d2427e44f8172817b43be85998016⟩,
⟨313,0x3757b23d4e69b82000c105002640d605c,55,0x3bdca23157c2afe4d203ee02b300f430e086d07df316c62acc3d90cd322856c4acd06d31f263d243d60f161e322f144b1074515ea378c6f38ae1119a23d07700ee91dfc3c004fc89f02b1a3bf000d90b01dd65628b940bda1df45f10c27195816003e3000b0b33⟩,
⟨437,0x1a9cd3708c425010007f83e41e20c105002640d6030,33,0xef7288c55f0abf93480fb80acc03d0c3821b462d8c55987b1dfc27e44f8158d216056c40b407df219a5668ac5172817b42ccc77d08f415c2233400d8eeb⟩,
⟨490,0xdd5ec8f539a6e080030414009903580f8060020,36,0x2bd0563c85617362e8c56083699395324c6468c8a01b51e2c3c645de0f930dba1b5c77d8f0013f227c077e10b01dd65628b940bda1df45f10bee995816003e3000b0b33⟩,
⟨313,0x800304140099035818006201f,63,0x5118c5b0fda241457488ba15b12b344c0435a8cc01a921a103450f161e3219ac6bd094320b2408c5db0afb130825c84b1096513103b807708ee91e00563400d0efc3264229047a0ae1119a42c0775958a16003e3000b06b713e05ca05ed0b33027265107270e491df63bfc7269943327e3bf87260efa⟩,
⟨313,0x2000c1050027813206b,31,0x19ac82c866c0e9a07a809c958a1c9a650cc9f8efe1c923bec77f99441c9c3bacc9906b70d4a229072600aa11e82b8446689f02e502f685998efa⟩,
⟨491,0x1bd713381d00d603c0148050022005,8,0xfa2137006d016813f227c059997c4⟩,
⟨491,0x6f5f647a6e07f83e41820be058026410207d0358174028011,30,0xac110a629a66298c4f989a2326443481487df03d63c586fa0bbc15c2233447a0efb1e00563400d90b01dd62c00ad8958a2e502f685998efa⟩,
⟨170,0x100060827813206b,59,0x627c8c9910d20523c58a83094608bc2ed833701eb2b621ad46a4868a0d0e0430335844703664dfc9628bcc179e04e435b97dd2f54006c35299321f18656077e0eeb114839247268e4c01542b8446688f41dc23ba477d8eff1e00650cc9f8efe2b1427e44f8172817b43be85998016⟩,
⟨313,0x6f5f4dc24a080028413006b,7,0x6c0f40eeb11482b8446688f4⟩,
⟨488,0x69bc1f806b,7,0x3684ca20b911c9865045998efa⟩,
⟨491,0x100060828413c06b,36,0x98620100d30b0032a2377c7c59958083804e4ca90e861d4a3a4800d07530d6e1a944f8172817b42ccc77d010b00363bac2f70589326422900f4001611e82b8446680aa⟩,
⟨491,0x1bd6080030413c06b,55,0x40c097c039a0fbe5fe03808c1e00fa01c817b184b3090022409581a6052837986ef8bb232923924ca88f8b32b00d507700ee91df63bfcca90e861d4a3a484f8172817b43be800d075316661a94085801b1dd617b82c49932114807a000b08f415c2233405501eb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨170,0x80030413c06b,49,0x14d623dc3d8461d8f52221a39546f104200fbe172c17b030d1b86069814a00b314945e740f585ee0216162435280aa06a83bec77f9946328664fc77f09f02b145ca05ed0b331df40068c9f1932114823d057088cd00363bac0f40016⟩,
⟨491,0x2000f9079030417c0b70548280122087,3,0x41e088112e3⟩,
⟨492,0x6f5c2000c104c02440d6061,53,0x11d10df2370c78b894f12a426200ac84bb02481f7c0f590441df627e44f8001a286242c8055158a2e503be83bc19512d163d846ef181d02722f68ca31943327e3bf861d8de20bdc02242c49932114823d057088cd06a8006c77581e8002c5e745998eff⟩,
⟨492,0x37ae10006082600d6061,58,0x89507df2b8603686ed053b1aa43c5c13f85d81b8612901798ba3088807b0b458f611bbc30ecca8808902561de06f103541dfe6518ca1993f1dfc27e44f8158d2b145ca077d001a326017b808585893264229047a0ae1119a006c775979d2f886074c1a013903d000585ed0b33⟩,
⟨313,0x1bd7080030413006b,37,0x69e20da16a05d1874531c2370c6f385ef028e39240f601392f3a3b807748efb1dfe5628b940bda16663be800d001b1dd61b2c05505ee0b1264c845201e8002c23d057088cd⟩,
⟨492,0x100060826012206b,61,0x94318440a2804302f602d01f7c0f58f611bbc4b4cca31943327e3bf8ac509f9286202a80858de1183c04ac4f8172817b41de0044835400363bac6ef98203094606cc260de617643924cac0efb1df43bfc5998ee01f1604e4ca90e861d4a3a482f70589326422900f4001611e82b844668ee9⟩,
⟨313,0x80030413006b,74,0x8c9902d221a570c3f107df1bb409786a90f6118443b8878b85d81b860bcc05d81ab174611100f617dc30406134c250c1e1bcc02240958ddf1bc21de05d90b001c9265447c59958027217b82c483541dc03ba477d8eff32a43a187528e92328c650cc9f8efe13f227c0ac6958a2e502f685998efa003464f800d8eeb326064c845201e8002c23d057088cd⟩,
⟨492,0x10007c83c81d00c905b8264128087,3,0x3f7c9d4902a⟩,
⟨493,0xcd104001f20f2074036019a0c105b828013a099045004401a005,5,0x13952820478404d158d⟩,
⟨493,0x6ea82000f906082400d605c,72,0x311049d8c4113d024704ed80f68400014e129c61d81ec003450c48590ec501c8502899703bd1980026013806e00fa665487430ea51d241f7006d0de113f227c017a07df217c3c5c72d194306a825c89c200aa0cd603102378de01c923bec77f81392b145ca05ed0b331df4006c7758444326064c845201e8002c23d057088cd32926544c9f8efe⟩,
⟨493,0x375410006082400d605c,74,0x86e0c30281e48e004e188330ee42e4b35832f0f1a3cb00f68cc001300ef413806e0265c50283e987dc1d8a19ac06d00e4018837846f00ee632a665487430ea51d2427e44f8158d2b146524ca88168003625c8b94138408de0bd02221930326422903ef90be1e2e39687248efb1dfe650cc9f8efe02723bac0550bda16663be847a01e8002c2b844668354⟩,
⟨812,0x6df3591a6dcd104401e20dc06c030416e0a004c822810e0610180080022008,15,0x4358b448c381a10129c6a4026e04de0268ca31943327e563400d9944⟩,
⟨867,0x375426708783f00f206b02c00c0052011,27,0x3e2c3668bb701b46124be017852f0c3b80774995332a43a187528e9213f227c000d8eeb03d011bc5d88e491df63be877f8b33⟩,
⟨867,0x375410007c030412006b,60,0x30f042e4c42066b013802580fc0363187021b402e8dc306583ba85d88f2c1dcc654cac5001a003e006c365994732886524ca889722e504e1023782f4088864c0c9908a40fbe42f878b8e5a1c923bec77f9943327e3bf809c8eeb01542f685998efa11e807a000b0ae1119a0d506fb01ed⟩,
⟨156,0xcd103701b60c105f02e013e09904b021c02200d,14,0x811116d24ec61e0c4413d0265c6210c41066b0138025800d9384⟩,
⟨922,0x13384441f806b03080c0052011,17,0xda0fa65f00370178c32a43a187528e922b1427e44f8001b1dd607a02378b33⟩,
⟨493,0x1baa080030412006b,50,0x253826f187602709d493b606580e681b18df603da0bd0237897208880d50ac6801a326064c8452143121645628b941384328e6524ca887df217c3c5c72d0e491df63bfcca1993f1dfc04e477580aa17b42ccc77d08f403d0005857088cd⟩,
⟨812,0x12504001c00c104f8264122087,8,0x2bc4415c37a905925925628b941384⟩,
⟨26,0x80030413806b,58,0x8f213a92a0c30e03ef8bb600ea01d058f81f82b6207a8bc38f931df8651005f80960dae3934727066b0e9807c477d9943327e3bf84f8158a0034007c00d86cb088864c0c9908a411e82b8446689722e504e107c617902fba65600f6832c027202a877581e8002c2f685998efa⟩,
⟨867,0x8003040d6028,26,0x95493cf30f0203084d90c10fbe2b8446688f42b145ca0a189384065802a877581e8002c2f685998efa28144cb800d0139⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨490,0x8003040d6020,37,0x1ea3288393472706e2328664fc77f097227081f4c06d03632f8865600f68444065804e405519303264229047a0ae1119a006c77581e8002c27e44f8158a2e502f685998efa⟩,
⟨22,0x40018206b,64,0x36a3c68c8a091d2ba230e0ad8909e1df865107a48e4d1c9c2bec7c9846f0e8a2c680f507d30fb63b1406d00e406c64cb800d0b0030aa60d0be20f8c32b007b44b9044406584e1009c80aa3260006cc990eeb114807a000b0ae1119a23d07700ee91e00650cc9f8efe13f227c0ac6958a2e502f685998efa⟩,
⟨26,0x6eac1f80c103581800a803e,24,0x1b9a352458a8a171f2658b077e0e4d1dc2650cc9f8efe13e05ca05ed0b331df46154cac0de71dd23b807cc0016⟩,
⟨170,0x6eaf4dc0fc06082640d6021,32,0x1bda408c6b004441b9c11bc00d0d7a15f6379c7c60ee01dd264fc77f0f98002c42c0775958a2e502f6877d19303264229047a0ae1119a1cd03990b33⟩,
⟨313,0x1bab07e830413206b,18,0x7268e5a1ec43c38516962d2c5658a47731943327e3bf84f8172817b42ccc77d0016⟩,
⟨26,0x37560fc06081ac0c0020,23,0x1b6c4a90efc00343934ca1993f1dfc27c0b940bda1df435e857d184e32b02c005998f98002c3ba47700f8c⟩,
⟨26,0x1babd37030413206b,33,0xa171aa458b078d0f0e1b9c395872d001a1af42be858000aa1bce3e305da8139309c65607730ee01dd23c00ca1993f1dfc27c0b940bda16663be87cc0016⟩,
⟨26,0xd37030413206b,24,0x14b86154b15162903d207b878b8e5a1c92006800d8eeb1df63bfcca1993f1dfc27c0b940bda16663be87cc0016⟩,
⟨26,0x30413206b,12,0x1e2e04e4b148e5a03d0393000d1943327e3bf877d0016⟩,
⟨170,0xdd503f418206b,66,0xc0d17f80e460e706688d3c198040c08ae9081208840dc0d08ba3187601c838485e6025404b002605f214ba3cb0789162d2c5658a47730ee01922654cca31943327e3bf84fc89f02b1a5628b940f982ae82f685e80016166640e400d8eec0ef0392477d8efa1dfe1624c9908a432826510ca4995111e82b84466801a⟩,
⟨313,0xcf037817c0b7050027c122087,2,0x8211044⟩,
⟨437,0x1baa07c03c018206b,71,0x606438e17990d84292835281392e4a5c9cc44192a313447b88190ec512da259469509341a1e34208409037088830ec88684a418ce17982f90ee51e58654c4f8158d2b145ca07cc157417b42f645ec0bd0002c2ccc81c8eec0ef0392477d8efa1dfe64c02c4993211486504ca2194932a223d057088cd003402a87890ee6328c650cc9f8efe⟩,
⟨490,0x375411907803040d603e,42,0x5800f8b020a5e74ca90e861d4a3a484fc89f02e502f685998f981c923bec77d0eff02161624c9908a432826510ca4995111e82b84466801a00363bb00550f121dcc6518ca1993f1dfc58b00da8016⟩,
⟨493,0x37540f0060827812206b,66,0xc0d17f80e260e706688cc025f04414687910d1bb434203ef8d52210001c817b05d81b860a500d0812b03d41adc35283541dc032444f8158a2e503e60aba0bda17a01de0085858932642290ca099443292654447a0ae1119a00687890ee6328c650cc9f8efe03682ccc61d81d2036a006c77600161c923bec77d0eff⟩,
⟨867,0x3f81f20e8070036819c0c905f02dc1600a9050027c122087,11,0x5abc09c912b31106450c75989a23dc44208869039⟩,
⟨922,0x37540f006082440d6059,56,0xdca048c49a09430fbe0d8c6878dda1a10354884005db0bb0370cac509f913e05ca07cc157417b42f645e807780b1264c8452194132886524ca888f415c2233400d00aa1e243b98ca31943327e3bf8b1601b4166630ec0e901b500363bb000b0e491df63be877f81ed⟩,
⟨490,0x37540f006082a00d6058,34,0xf5012302b2250c3ef89f913e05ca05ed0b3300363bb03bc0e491df63be877f858932642290ca099443292654447a0ae1119a00687890ee6328c650cc9f8efe⟩,
⟨436,0x1baa078030412206b,39,0xd8c8409144206e07a81cd01ed204a5634ac517282ae82f685ec8bd0207264c0c9908a432826510ca4995111e82b84466962c03682ccc61d81d2036a006c77600161c923bec77d0eff⟩,
⟨436,0xdd503c018206b,45,0x6e4093402f02520444036858b00da8f121dcc65487430ea51d246518ca1993f1dfc27e44f8172817b42ccc7cc001600363bb03bc0e491df63be877f99300b1264c8452194132886524ca888f415c2233400d00aa⟩,
⟨170,0x6ea818206b,20,0x30aa29700f496282c543c9c0da00aa003639247760efb1dfe27c0b940bda16663be87cc0016⟩,
⟨436,0xd9183e018206b,11,0x28b4b168f621df827c0b940bda16663be800b00aa⟩,
⟨437,0xd9103f818206b,43,0x17606a904c01ba0152c58a8a0b147c3e4c7708ee913f23e6000b18550e001de0bce995801543934ca1993f1dfc3bbc4f8172817b42ccc77d010b0b1264c845208f415c2233400d001b1dd66504ca21949⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨437,0x6c8818206b,35,0x35486ba0dce1bce3e30b1681b50e001de0c9908a41dde6504ca20e4d32922b8446688f41dc03ba4ca1993f1dfc27c0b940bda16663be87cc001600345e74cac00aa⟩,
⟨22,0x18206b,46,0x2600daf0ec616246a499321af413f86e6854b11483b9c58a8b1c1416379c7c601e8142e3e4cb15962c036806d4c2a979d32b002a800d0f98002c27e44f8172817b42b8446688f41dc03b847748b33328664fc77f0efa⟩,
⟨26,0x6c8f4dc2660b003e41ec0f407802dc10006b03081780b4031,30,0xadb11ee0bba5410886871c0b12260069c8e5a1e323ba477f0efb1df448749e58eeb32645c483a208a411e82b844669616002c2cccac70988⟩,
⟨170,0x14e03581840bc05d02c815c09e00e,5,0x3d31a5c30387708c91⟩,
⟨170,0xdebec8b3a00f406682dc10e08003581840bc05d02a013c03e00e,32,0x22ec40a82238c38095e1a9c38e00aa216035a40aa8dcb1aa4650cc9f8efe1df45e74c00981d1bec64c8b8907441666006cca20d600c861834b0b0016⟩,
⟨26,0x1bab07e03e40d6061,58,0xc8899052ba25570bab16bd2d3a5d9400d00aa13105ac468583ea0c501b7cad8958e193e33003870abc0d7e26cc4f80d60176c2bec3a20653145235d066b068d0c862ec85800eeb114837887c601e815c2233447a0ee01dd23c00599993f1dfc3be83069616002c5f74c0e9958⟩,
⟨170,0x3647a6e07f83f41f20dc05f027810e06b03080d8038018,33,0x110f240e2778c8e18ab3220643c9ca95d11e2c3c688580e5a281656c4ac705890cd65c484d988a911482b8446688f41df63c0090e93cb2c2c0058bbb177a⟩,
⟨436,0x36460ff07e83e41e20dc067833413c06b,20,0x2798502c9f993e32bea6470c40990432105af8b4e96ae2eac5af478013cb2c2c0058bbb177a⟩,
⟨170,0x1babd9183e40d606102f017407e01f,33,0x71c176034e478c81b42d62330464f864219b06510ca080aa1bde17b8bbd09f00d7e1aa035b86770d963ba45998efa0c1a585800b181d32b000686fb0b29⟩,
⟨437,0x2600d606102e816803c018,16,0x328265104520d6032641a142c4854e15c2233447a0efd0c1a4f2cb0b0016⟩,
⟨489,0x37560f903881ac0c205e02e816807e01e,33,0x18211a9e20042ed85d310901c5438e0d2a126834e45930df72ef417b80da8740176039687730e921d4a3ba477e8b331df4585800b181d306865607b4801a⟩,
⟨490,0x1bab07f03f41f20f107403701b40cd05d02e00d605e,12,0x2d523dbcc8e19153220643cae88f4b1bee3ba4bbb1764⟩,
⟨493,0x34dc0ff07e83e41ec0f107603a01b80be04f826410e06b,27,0x580caa413db1dea4284a9313382bea6470c90987b3220643cc8a15d11df64f2cbbb176427305c4845208f415c22334b0b0016⟩,
⟨867,0x1babd91eb201f20f107402f813206b03081780ba01e,42,0xb5193ac2d9c6410c8196be2d3a5af4b588c9f2e6c5628b7b974e2b6207b40f516ae19801a0c35286532e2457a8452194132882b8446688f41dd23becc9f8efe1df4585800b0df61bde5d9000d1398⟩,
⟨170,0x1babd9183e40d606102f01740b403f,56,0x26a040b89ed93cc22dc4284a0593382dee57d40f516ae310261ec66090b11eb0643cc8a19412daa4edc9dc88a40c24194c3428d7b2732358066c0363273006d46f785ee2ec83c5878d01e901542b8446688f41dfa3bec780060d2796585800b0f692eec00686fb0b29⟩,
⟨489,0x2000ff07e83e41ec0f107603a01bc0dc05f02e817008a,12,0x240a5498aa415f52c066470c909910321e6450ae89776⟩,
⟨490,0x10e84001fe0fd07c83c81d00e506d035819a099,8,0x3220572c99213ac26605b38bbb1398⟩,
⟨922,0xd9185002000ff07e83e41ee0f107403701b40cd04c82000d6020,25,0x9882ac41b64bb089b311485aa47a8191b321e640c0f517362dee5d38ad88ae1119a23d077d8b332c2c00587b496ae⟩,
⟨1051,0x10007f83f41f20f607883b01d00de06e02f817009b,7,0x64709f1991003d2574490e9776⟩,
⟨922,0xd9185002000ff07e83e41bc0cd05f026410006b030817404001e,24,0x193e5ac434181b40c2450f4ac5039a2b62106cb570ee91dfa3be830693cb2c2c00586fb13981e343c5872d0f00⟩,
⟨1052,0x10007f83f41dc0ec06f036c17c09b,5,0x19212c08646cb8793f3⟩,
⟨1083,0x35900cc03581840ba01e,13,0x65311481a0cca08cc032882b8446688f4327e3bf8b0b0016⟩,
⟨1448,0x19806b03081740b401e,13,0x8a40ca665043428cc11ac0336021d8ae1119a23d0b0b0016⟩,
⟨1519,0xfe06b030817c0ba03f,17,0x1944328233604520ca01bd0342c4f80d1614162b8446688f41dd22cccb0b0016⟩,
⟨170,0xdd5ec8c1f206b03081740b403f,19,0x6d42f7039a2ef43e4c2f785a80c501d8c6f48dfe01542ca43069616002c5f74cac001a⟩,
⟨1522,0xd9185c01fe0fd07c82600d606102f81740b4031,48,0x43a643c812110d209057004a1056b216a563878c958a0368327c660913d1b08336068499443282075c68588a91b9864c836106c40d9616182c481b515c2233447a0ee91dfa2ccc77d1616002c5dd86fb05ee003e006c6f7977a⟩,
⟨922,0xd9185001fe0fd07c833417c09903581840be05d,28,0x19403360ac50d082b62342c0da041b0d841b2cb57039a1dd264fc77f13cb2c2c00586fb177a1bfc37a43b193981e343c5872d0f00⟩,
⟨489,0x1b230a003fc1fa0f905f02e813206b030817c0ba05a,29,0x160332425cf8c8797432ba207a4ad8958a1ee2342c36105a807343ba477d921d2796585800b17761bec5de86ff13981e343c5872d0f00⟩,
⟨922,0x5001fe0fd07c83c41d00cc05f82e00d606102f81740b403e,27,0x64709039910321e2c1cae887032b6227e4ac509f01ed83dc468586c20b503ba4599921d2796585800b17761bec5de86f48763⟩,
⟨1523,0x3f210007f83f41e20e806e033417e0b0,8,0x2c185588b54990632386448c8816ae⟩,
⟨489,0x6f5f6460ff07e83e40d606102f81740b403e,30,0xc83191e2aa85c58b05960e2ba217ccb57039a03d23c5878d0e5a273017c84b309880de01d8c6f48f001666585800b17dd30685dd86fb177a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨922,0x6c8c3f00ff07e83e41e20e806e02fc13206b,29,0x153828385588a1e99062d9c62c0c8f191b32405c58ba197362758582cba7160e2b365700ae515d11df65dd8bbd139827c44f2cb0b0016⟩,
⟨1522,0x21d0fe07c02000ff07e83d01e20ec074037017e09b,6,0x9ef95622a4c5830afa9716⟩,
⟨922,0x6c8c1fe0fd07c83c41d00dc05f826410e06b,29,0x113e2d62528cba714ad1ed85cf8b9b12052d5c5d0ca9785f2320c6470c891910321e64501cd13e21dd23bec90e93cb2c2c0058bbb177a⟩,
⟨1523,0x6c8c3f20ff07e83e41da09903581840ba05a,39,0x508489f913e2c061b2ca5191102e9c4f9c2d4173e2e6c4814b5717432a5e3bec77d121d07343c5878d0e5a1e0037bcc8a191231ce6484c8793e3323864409e59616002c37d8bbb177a⟩,
⟨1523,0x3757b230fc83fc1f209903581840ba05a,44,0x1b083684b7b83632c06552036593db240a4f30850952628164ce06e615f527e617cc9f1991c32426204c3d9910321e645077d921d2796585800b177603d202a8cac039a1e2c3c6872d0f001bde5de86fb001a⟩,
⟨867,0xdd5ec8c3f010007c82f813e09903581840bc05d,12,0x27720d8ca1e86cb2c2c0058bbb001a1e343c5872d0f00⟩,
⟨1671,0xcd04001fa0f107283701b40d606a02e813c06b,8,0x283464749e616d01df64f2cb0b0016⟩,
⟨1052,0x8003fc1fa0ee076036c17c09b,2,0x20e13f1⟩,
⟨1671,0x8003f41f20f107283701b40d906b027813206b,12,0x27c61a1cc8e98812da04ed477d93cb2c2c0058bbb13ac⟩,
⟨867,0x1babd9183fc1f209903581840ba05a,42,0x66c0ca032885ac4ca096bd11481070b89068706c65d0cb9b158a2e9c56c4ae015ca2ba217cc1cd0f161e3439689cc0ae1119a23d07748efb1e004f2cb0b00162eec37d86f7977a03d202a800d1958⟩,
⟨1523,0x1b2307f83f41f20f607883a01b80cd05e02780d604c,15,0x5638ae8958a32223280c8e96b12bea06d0b570ee92c2c0058bbb177a⟩,
⟨471,0xdd5ec8c1fe0f903581840ba05a,50,0x8938c391284262062406f00e382ec078c85f32dee33046c2064219b03684ca2140b3282075c2c10dcc115264c836585860b1206d43a0036303d2006c6f785ee2ef42b8446688f41dfa2ccc77d060d2c2c0058bee981d32b000686fb00aa⟩,
⟨489,0xd9184001fc0fd07c83d817406b03081740b401e,23,0x3dbc9f9971632386454c88190f2ba25ab878b0f1a1cb44e600da85ee1dd23c009e59616002c5dd86fb05a8⟩,
⟨170,0x6eaf6460f903581840ba05a,47,0x608440097a105ee183c147067f09f61c0c2e201b5109034a872d0f192ec807a44b306f01a6436bc3b18f4b162a2c705d986bf1f26075c0550ae11d240d507528ee11dd22ccc3069616002c5e74bee983430aa65607b4801a⟩,
⟨437,0x1b2308c03e41ec0f403881ac0c203100f0070032010,30,0xadb0c39313e022481914dd2a0800707d2094211481110c9786120ca6184c57088cd11e80d5077e8efb0c1a48749e5898812cc2cccb0b0016⟩,
⟨471,0xb001fc0ee07103581840b803f,13,0x71f1a722c845930ee91df42ecc3a00e5a1666585800b0efd⟩,
⟨17,0x6f5f6460f907b03d00fe07c03881ac0c205c02d00c403c019,36,0x140004426d0d65132e35306a80d510bb6176037e036e064813c433f81b50b882b8477308cd1d240d50bce97aa2fba3da45d984a430681d0072d1616002c3bf44240b33⟩,
⟨437,0x6f5c20207f03c01c40d606102e016803c018,29,0xd6f1ac01c68ca20d39328227c045206fc326419fc2c4854e15c2233447a0ee91df418349e597dd303a2ecc3a00e5a1666585800b0efd⟩,
⟨489,0x37ae07f03881ac0c2030,16,0x13e0282c69c86f012683ba477d17dd30682ecc3a00e5a1666585800b0efd⟩,
⟨437,0xdd5ec8c2020fe07c81ac0c205a,41,0x181f100235342e985d80e3434a869c89f01b1a28f86fb8f4b002221200f481b50e80396878c97641dcc3a487528ee91dfa3be8b0b0016303a60d0cac0f691f225dd800d00aa0d7e2ecc7c98b33⟩,
⟨867,0x7803581a40c205a02c8158050019,8,0x303e20046a685d30bb03b987490ea5⟩,
⟨1523,0x1bab07f01e00ec07103581840b805a,34,0xaa001b0a9c15dc1b1871a1a54327c69c8d0b13e034586c68a3e1bee3ba477d060d27965ea8c0e98340d7e2ecc3a00e5a2c2c005877e884803d23e4ccac0b33⟩,
⟨17,0xdd5ec8c1fc0f903881ac0c205a,39,0x27c065006fc02a8342c33f801b1a2c15382bb8b150022075c7a585f30e8007a472d0ee11dd23bf430693cb2c2c0058bd517dd303a6154cac0f691f225dd800d00aa0d7e2ecc7c98b33⟩,
⟨489,0x47013006b030813403c018,10,0xaa001b0a9c15dc77e8b330c1a4f2cb0b0016⟩,
⟨1523,0x8e04001fa0f907b03c41d00de03581840b405602700d803c018,42,0x9aa913d276e36108580d09328826c8ca08acd114819483298dcc02a84fcc00d991c1f46644cc8819142ba24e600f496ae1ee2327c4f80ae1119a23d07748efd16663be890e93cb2c2c0058bbb0d0b⟩,
⟨1523,0x6f5c2000fd07c83d81e20e803f81ac0c205f02d008003c018,41,0x1350216244f49db8d841af63424ca20d4e32823e90bd00dcc114864bc2a7060f0c24194c309867f0df817cc5708ee6119a23d077e8efb0c1a48749e59616002c5ea8bee8bb3166637f86c68d16⟩,
⟨1671,0x7c83dc0d605a02b00d803c01c,19,0x3610ad29944136465046e60acd11481848329065315c2233447a0efd0c1a4f2cb0b0016⟩,
⟨1523,0xdd584001fc0f907883a00d606102f8168040018,33,0x15ca276a64507de8fa300360550343939803d2327c4f80a3e1e9617cc6858d161b1a3ba477e8efb1df448749e59616002c5ea8cac177600343e4c35f8b33⟩,
⟨1671,0x8c43900e806d034013206b02400d8050010,12,0x88e1fb04520c2c15c2233447a0fa3243a4f2cb0b0016⟩,
⟨1676,0x3500f1074026010e06b01b00a0030010,14,0x84609b21016111056699320b0e16102c48ae132663bf4b0b0016⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨1523,0xdd584001fc0f907883a00d606102e0168040018,62,0x8fe89b210165c44b8906870d18217026b00a006dc19fc0620d70021c183c00d8d50132e5e8cc620fa3313e60d4c1c983a322464504d696fa14163d2c6230d8b1b86352058a8df70e441c7c2f98ae11dcc3a947708ee91dfa3be8306921d2796585800b17aa303a6154cac0f690d7e2ecc7c98b33⟩,
⟨1671,0x6f5c0fe07c03c01ac0c205c02d008003a019,28,0x363bac050194109b435944cb99441aa035442ef05d80bb60db837e032409e219fc5708ee61d240d5000b17aa2fba2ecc2e20b33⟩,
⟨1523,0x6eac2000fe07c83c41d006b03081700b4020,35,0x202c09294e22cf8177861c99440112650400e08a4325e184832986130d0e17cc57088cd11e80d5077e860d243a4f2cb0b00162f3a65607b48f9100343e4c35f8b33⟩,
⟨17,0x6eaf6460fe07c81ac0c205a,37,0xfe032284edc9dc902332883e90ca0992f11484e6031887420e861cf43a207400f0a17cc78b0f1a002206d457088cd11e83bf47800b330c1a48749e59616002c5dd800d00aa⟩,
⟨437,0x8003fc1f20f403581840b4021,29,0xfe32dee4edc6c20da1204665107d219411b9864bc45206310e841d0c39e87440e801e1457088cd11e83bf4599860d243a4f2cb0b0016⟩,
⟨1523,0x11883e41b40d805d026c132091,5,0x1055258862047d1921d⟩,
⟨1676,0x2000ff07c83d81e80e806d03601a80ba050026412c06b,17,0x143826a04f3081711e11fc63becc8818811f466450b7d121d2796585800b1398⟩,
⟨1765,0xd37e5d82900ff07e83e41e20e806d036017409903581840b805a,44,0x5c80bd42538c5a182a30e49aa90f328704abc9e9868c17ee5ab824284440be60d5077d8efa2eec643cc89989332386440c621912003642c47d199142df45bdcb6a8d7b1ac06510ca0977a243a4f2cb0b0016⟩,
⟨1765,0x6c8f4df9760a403fc1fa0f907403681b009903581840b805a,27,0x3d549fd13e10c904f909cc86e51e3439689cc0f001df418349e59616002c3da4c7199102df45bdcb6a8d7b1ac06510ca0977a⟩,
⟨1781,0x11084001fa0f406d035017606b,14,0xb5595f927f44f8432413e327c83be830693cb2c2c0058c71991c⟩,
⟨1785,0xdebe9bc45a22107f83d81b00d704f826010e06b03081700aa020,34,0x39036e05c815385828c42037a02240e40d09187236ec89e913b182a4d5485994380d960d5077e8efb166618349e59616002c5e74bd517ee328235ec087001b⟩,
⟨1792,0x6c8f4de1f908003f41ae0c704e81ac0c205c,17,0x15ee28245cd80f3913f22763becc8e191000363e8cc8a121d2796585800b140b⟩,
⟨1828,0xd91e90b3a221d0fe04001fe0fd07b03d01d00cd063029813a06b,10,0xaa38ef6293e5cd8a9495ee2bea504877d940b⟩,
⟨1891,0xd91ea774859d110e87f02000ff07e83d81e80e806b831813a09704381ac0c205c,13,0xcc51a16077c6608f710e48562885a90b41dd2585800b001b⟩,
⟨1933,0x6a7419806b030817009e005,3,0x33140ef8cc1⟩,
⟨1792,0x1b23d37e90b3a21f908003fc1fa0f607a03a01b00d704e81ac0c205c,28,0x22203bd8b9b15292bdc57d439214120f1a3424b5b93550ec61c00a058efb3282643cc89991c3220006c7d19914243a4f2cb0b0016⟩,
⟨1781,0x37afb23d37e7441fe0fd07c83a01b40d803581840b805a,45,0x2e400f431084058d09037a31687fb913d205c305461c935521e61be4859943827981c0056686f500363e8cc4099133220643cc8a16fa15c23bec90e93cb2c2c0058bf701b52ef45dd8b7b96d51af63580ca21941⟩,
⟨1785,0x1bd7d91e7441fe0fd07c83d81d00cd04c01ac0c205c02c013c09204401e0080028005,45,0x158e2b14574464f99121822557817213011de001c8222036e018807a42a70f1a0d842ec038c871a18843ba477d8f001df418349e597aa2fdc6074bbb177a0b0e64cc566858401125e741aa0b332c2c005877e8ae1⟩,
⟨1792,0x6f5f6479d113f03fc1fa0f906783341720980358184092005,25,0x141203681568365815403d23c6865001852b14202cac714dd1dd23c00c998efd2c2c0058bd517c401125e741aa0b33⟩,
⟨489,0xdebec8c1fe0fd07c833c19a09803581840b80580268124040005,20,0x3683c68a090bb00ab41c683658154188007a478019331dfa3be8bd5181d01125e741aa0b33⟩,
⟨1828,0x1b23d21674443a1fc08003fc1fa0f607a03a019a0c605b827410e06b,7,0x5cd888895ee0e485048a058efb⟩,
⟨489,0xdebec8f4df9d107f83f41f20e806f03681900c604c021c0d606102e01600aa020,63,0x20a8844018511ba481478c95452d7a1110b0180c4285c15689e607242b14327c0f4991c3242627cc409910321e6450ae007001a12342c37c8acd160a161c2c201c8037a02240f3810e00362b8447a03541dd22cccc998efd1df448749e59616002c5e74bd517c42eec5de8b7b96d5328865046bd8c39⟩,
⟨489,0x1bd7d91e9bf3a20ff07e83e41d00da03581840b805a,24,0x5ee0a3827985c40aee07a461c96ed2cba59f09d70dc30dea0d50599979d036a5de8bbb16d51af63580ca21941⟩,
⟨1781,0xd37e7402300f906d03641ae06b,15,0x30e40d7967c275c2cccca21941003864bcc981932243a4f2cb0b0016⟩,
⟨489,0xdebec8f4de0ff07e83e41d00da03581840b805a,36,0x736404089d807d00e40c6861c98c4056406bcc8906e52df41bd400e0fa4325e64c0c9901e92dee5b54599921d2796585800b179d2fdc06d4bbd17761af63580ca21941⟩,
⟨923,0x1bd7d64e7442000fd07c837010e06b0308168040019,21,0x40210160c6803f012509800a3808d85de0b880d50599921d2796585800b179d1af6043800d8d60⟩,
⟨436,0x6f5f647a6f07f83f41f20e803581840b805a,47,0x18480aa06c219861c6439f8c4208363424b5896ae0368079c61c93a91b860e687a88f1a1cb44e602c3039b00364fc49f8170f287a5c487de81e93288650477e8f0016663be830693cb2c2c0058bd5181d1ed206d4bbd1776⟩,
⟨489,0x6c8f5939d008e03fc1fa0f907883a013208703581700b4020,44,0x236c40a48151736241c45b8af993d227a64cb8a05866b0188111c2f9987b0d183d60c889912322842c4b7b8d7b276e4ee46c20d601b423bec599921d27963da4bbb177a326457a800d8dcc2e24585800b1398⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨922,0x3647ac8cbb05302000fd07c83a01b80da06c02f017409903581840b8005,17,0xff08885ab82f995f532283d60ae513cb2c2c00587b4977627303c6872d0f00⟩,
⟨922,0x1b23d6465d829810007e83e41d00dc06d02f017409903581840b8005,15,0x57d4b57191d039e5b4061913ae27580e6877f0efb2eec3c6872d0f00⟩,
⟨922,0xd91eb232ec14c08003f41f20e806d02e813a09904381ac0c205c,15,0x30e084f01cf27a450481cd132e28163bf89e59616002c5dd800d9944⟩,
⟨489,0x6f5f6460ff07e83e41d009903581840b805a,44,0x229a5ab898090442046229c1de8cc008881a941b701540188043033f86770cd60e680f48f1a1cb43c00599993f1dfc5ea8bfd81b52ef45dd8b89001b1dd664c0c990acc2bd4229047a08cd2c2c00580da0ae1⟩,
⟨922,0xd6469033a011c08003f41e20e8064821c0d606102e008003a014,27,0x4534b5713012088229c1de8cc008821110352836e02a8031033f8677119a23d0599993f1dfc48749e59616002c006cc981932⟩,
⟨923,0xd9184001fe0fd07a03c41d00cd06482e813a06b,20,0x28ea58e48f6173e2a745af8aaf1906323c646cafa94122d5c59ac77d921d2796585800b140b⟩,
⟨1026,0x1bd7d91eb234819d007f83f41f20f1074032410e06b0308170040014,36,0x2b1856287b68f713224640c685955e2abe331497d88a703b4111066000ff073619ac1cd08cd11e83ba477d8f00327e3bf8bd517fb2eec5de8af51616002c006cc981932⟩,
⟨1676,0xd64053019807103581840b8005,5,0xccb03b43300c9f8efe⟩,
⟨867,0x6f5c0f007103581840b805a02b0140040019,10,0x1b188481a5424d038d0efa303a60d05d80b33⟩,
⟨867,0x1bd7d3704001f20e804e82600e206b03081700b4020,42,0x81915c31b8620283ef958e149412ecac509f01a720d8c0aa86530c8e1a407748efb1df4183490e93cb2f3a3da4b89001b1dd62b30af51616002c162422204a430682cccc981932114823d057088cd⟩,
⟨437,0x6f5f647ac807f83f41f20e803581840b805a,45,0xeed1300370c2c903240cd60d8c97c068c088812905d80f19080430e0ca20efe2fba5fecc1a01b52ef45dd8b891930159857a8b0b00160b88042c044858903d264c845208f415c22334bce835400363bac0da0b33⟩,
⟨436,0x37afb2307f83f41f20e803581840b805a,38,0x88689da2a0c20283ef90b51746061c4d996f70bbc06946c20da1036a16240f48dcc1598006cb8915ea32643bac45201b415c2233447a0efb166648749e59616002c5e74bbb177a⟩,
⟨437,0x364617007c83a40d6061,23,0x173cca2058918906504c990d2b130022b45d80e5a1272541478a0ec515c223347700ee11e002ccc00b0f69⟩,
⟨17,0x3757b2307c81ac0c205a,7,0x6d000880aa003406d4c1a1958⟩,
⟨170,0x1b23ce8e5d82000ff07e83d01e20e806d03601920ba04e81ac0c205c,25,0x1907318a557c80c0ef01a90110422201df090a0e6c7801941114823d04668fa4003864bc90e93cb2c2c00585668ae1⟩,
⟨436,0x37afb2307f83f41f209d03581840b6019,48,0x32266314ad40d3b2b14110438f872609482ec078c80aa2cf830e404485aa06a82ccc77d179d303a5dd80da98341bb4190c32206520c5418343458fa4003864bc6ed8efd243a4f2cca2194111483770b0b001611e82b84466977a⟩,
⟨170,0x1bd7d91e6881fe0fd07c81ac0c205b,42,0xb5713d303ce19a07ac00aa32283c689db93b91cb44e602b981b40cd63c007b49776036a60d06ed06430ca418a8306868b003864bc6ed8efd243a4f2cca2194111483770b0b001611e82b84466977a⟩,
⟨436,0x87429c0ff07c83781b00d704b01ac0b6050,24,0x1a122ffc89e8c1526a25bdc7708c910c881834ca088a41bb823d057088cd1f4864bc6ed8efd243a4f2cb0b0016⟩,
⟨436,0x6c8c29c0ff07e83e41e20e806c033414209f04c81ac0b6050,33,0x174e08365cd8b5281ea2daa06d09ed13db1df65ab89cc10af1f4864bc6ed8efd243a4f2cc8793b9328865044520ddc2c2c005847a0ae1119a3768bbd1776⟩,
⟨436,0x6f5f6460ff07e83e41e20d806401ac0c205b,53,0x135128745bdc81710e01fc006d025384440be661ecc879914215e4ee49cc05730112079c61c83541df62cccbce98012eec06d4c1a0dda0c8619483458fa4003864bc6ed921d328865044520ddc11e82b84466977a0d4602a877e862a0c1a4f2cb0b0016⟩,
⟨489,0x4001fa0f907883a01b00c904c81ac0c205b,35,0x59ac24290f2087263107f01912274840a89dc93981df65dd86ed06430ca418a8306868b1f480070c978ddb1dfa48749e59944328222906ee1616002c23d057088cd⟩,
⟨867,0x1bd7ce884001fe0fd07883a01920a805082600d606102e0064022005,29,0x16bd2d7c5ac4c830ca03122035819416ae2cd64ab42478485097c0d507748efa2f20650445208f415c2233440587401666585800b0efd⟩,
⟨1026,0x1b23d2167472ec0ff07e83c41d00da06c03240d6010,19,0x641cc62955d20304bec778044108883bec45208f415c223347d2192f243a4f2cb0b0016⟩,
⟨436,0x37afb2307f83f41f20f106c01ac0c205b,81,0x160e2bf25be893e991c32226234c82190532105af8b5e94371a525ac46980b0719401bc036f00d6040c0ca0b57166b06c6123c24284020a9809fc09282f6021e15cc3a001e910b805a840594e203680d507748b3332665e40bce97dd2eec06d4c1a0dda0c8619107d20acd0ca41a2cca219411148377047a0ae1119a007c00e192f1bb64874bbd06470d4602a877e862a27961834b0b0016⟩,
⟨489,0x2300f906c81ac0c205b,23,0x2242b98c39276e59f01aa0b331bb40070c978ddb1dfa48749e59944328222906ee1616002c23d057088cd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨170,0xdebec8c1fe0fd07c81ac0c205b,54,0x113910d3226342440590b22b5036ec68784bb2b1418bc222071f0e4c15cc3a004a41760396878c81b40d4602a8bbd0b331df460740da98341bb4190c322062a0c1a3e90ca219411148377047a0ae1119a007c00e192f1bb63bf490e93cb2c2c00580f4979d⟩,
⟨17,0x1babd9183e40d6061,82,0x89e116b03ce5cd82220f552bf00368abf8f6f10b827404de98c4322a202cc5582143224643c89495a72f763d60ae897643070563878d09ad1364075c5058b291e962c545d98df71f2602a80f4801f159a00707d20652325e229031506440c86376c6ee068b1b18376800881b515c2233447a0ea51dc23ba477e8efb1e002ccc306921d2796585800b179d2f886074c1a185532b03da4bbb001a⟩,
⟨170,0x37afaf4d3708c41ec0d805c02580fe07c03c01ac0c201d,48,0x5200bd8343885c0b121f7c8b7110d266c27784e809bd315661ec1aa1943327e3bf8bce99321bb804304d98b29162a34586858ca013e01bf033f97dd0e88229047a0ae1119a0550bd5001b1dd6585800b0bb3166661547708ee9⟩,
⟨170,0x1bd7d9103f81f20f607a036012c07f03e01ac0c201d,48,0xc42312862c8c382d143dbcae4991a322802a877d9943327e3bf877d060d303a3da4af50dcb2e243770ac709b31a2c342c65009f00df819fc5d997dd0e88229047a0ae1119a055059997aa00363bacca0994432923ba4b0b0016⟩,
⟨436,0x364411807c83640d6020,22,0x9805892cf64ed85999943327e3bf8c990ddc2e24229047a0ae1119a585800b001b1dd66504ca21949⟩,
⟨170,0x1bab07f03e40d6061,40,0x1bee3d2c68b00aa1a1642c865009b313e01bf00aa067f0d4a194c5d986bf1f263ba4bd517dd1f225dd800d001b1dd606d03a208a432826510ca488f415c22334b0b001616660044bce9958⟩,
⟨437,0x1b220b002000d606102f013c09201d,18,0x3108c4218b2650cc9f8efe1df418346ee08a432826510ca488f415c22334b0b0016⟩,
⟨471,0x6a833c19a0c905c026412c087,3,0x428c89d1669⟩,
⟨487,0x1bd7d9103fc1fa0f907b81ac0c201d,54,0xf5172f321e572876281c51802310862c8c3803ae5ac468590af1940330035281540cee3ba477d97aa2fdc5dd80da074416665de8ba7158a2b625b506c1939803ea5bdc6e597121bb8229047a0ae1119a585800b179d00363bacca099443292650cc9f8efe⟩,
⟨489,0x37afb22d36e7404fe10007c83d013209404381d80c205a02b807c02c00f,14,0x61c0c59213c14a022383f807c25ac46859943327e6510ca486c4⟩,
⟨490,0x33a00fd06c033417009d04c8250114010,6,0x96091db088e1110c981932⟩,
⟨487,0xdebec881fe0fd07c83dc0d6061,65,0xc38007047e417f049803d4327c7b881e90dbc1e984d084f80a340f2829a06b70d9619ac32981e71b3e4e6099809f91b0607d4b6a09b32b145bdcad88f4b1dd2650cc9f8efe1df448749e597b12fa25f74bbb19322bd4006c7758dcb2e2437700da074411486504ca2194911e82b844669616002c2cccbce977a⟩,
⟨489,0x27e11888b41fa0d806a832413206b,10,0xac50f7123be4c889980ee9243a4f2cb0b0016⟩,
⟨489,0x364427e07f83f41f20f606c032413206b,36,0x27984cb8a1d116e26a244ec85896d403d2644cc87988130f6573881513a427303becca1993f1dfc4f2cbbb0eeb2bd45c4845219413288652447a0ae1119a585800b177a⟩,
⟨489,0x1bd7d9109f81fe0fd07c83240d6061,49,0x14ec23dc4434a8309b310141f7c0968ba305ec17601590d692dbc07d42c481e906a83becca1993f1dfc3be890e93cb2eec64c800d8eeb159857a86e597121bb806d03a208a432826510ca488f415c22334b0b001616665e74bbd01e7⟩,
⟨867,0x37afaf4d6408741fe0f606c035c13206b02c0140092011,31,0xf8435283da1a1050e8b5b8dfe26a2305417201bd1ad242c4b6f0ee11922650cc9f8efe2fdc600445208f415c2233400d8eeb3282651017a8354⟩,
⟨1051,0xdebec881fe0fd07c83200d6061,70,0x8b710b4205e527c76282e917fc5af089f131c2e5e30f8b5293242660360cb6a036305ea129c07b84440be661ecc891910321e6450ae7139818b2162461c013006a83b807708c911df6650cc9f8efe27965fb8bfd98012eec57a800d8eeb326064c86e597121bb806d03a208a432826510ca488f415c22334b0b001616665e74bbd01e7⟩,
⟨1487,0xd9108b422010007e83e41b00d606482640d6061,39,0x35825087df198047e49910d9f2660360cb6a1943327e3bf890e87441666006c7758acc1b96377022205f327483becaf517122796585800b193032642290ca09944329223d057088cd⟩,
⟨1487,0xd9104401fe0fd07c83d81b00cf06482640d6061,13,0x16b721e6173cc89990f2b9c4e60bbb0eeb32826510ca4977a⟩,
⟨17,0xdd583e40d6061,57,0x14ec23dc4434a8309b310141f7c0968ba305ec17601590d692dbc07d42c485cf2d6207a420d81e72ef402a80da0dcb1598006c3a217122bd43770c990eeb11486504ca2194900225dd800d0ae1119a23d01aa0efb1666650cc9f8efe1df448749e59616002c5e40bce9958⟩,
⟨26,0x11807c82600d6060,27,0x30e0b3b812e0b9607d42c487571666650cc9f8efe32883938c99001b1dd63714b890ddc1148393047a0ae1119a585800b0efa⟩,
⟨170,0x10e83fc1ec0d806b833c12c087,3,0x4d44b5b913d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨487,0x1bd7d7a6b234dc0ff07e83e41b00d704c81ac092020,45,0x102922dc251899700cc0cd6194c0620d6d06c6129868400aa088817ccc3d990f32285738b7b977a16664f2cbc817aa2bd45c48b0b0016003664c0c9908a411e82b84466939821623bac6b496de328664fc77f1776⟩,
⟨489,0x33a024b088013c0920300100044010005,4,0x12c194c13700cc⟩,
⟨867,0x6c8f4dc1f908803e41b0099035813c092020,30,0x7e11504205225184c401e905ea11102f9989f322064501aa0efb166648749e595ea2e24585800b001b1dd664c0c9908a411e82b844669398⟩,
⟨1051,0xd91e9b82200f907b03d01b0099035813c092020,9,0xc441886541478a15c906c63c007b49398⟩,
⟨1487,0xd91eb232ec14c07f03f41f20f606d03601ae0cf06302e813209603801ac092005,32,0x2d52504807b8f6f27981110c8a94340be66204c8793502b7e57447ac17641e2c3c687700ee919223bec780193f1dfc4f2cb0b00161ed24e60b6f1776⟩,
⟨1051,0x6f5f647ac8d3703f81fa0f907b03601ae09903f81ac092020,34,0x7f104472a0840a425e07df177a06142e7913d1a10106c77d8b33327e3bf89e597902f885fecaf517122c2c005800d99303264229047a0ae1119a42c47759776⟩,
⟨487,0x6eac1fa0f906b81ac092020,63,0x26203799551193e3dc46840d0b320c17cc1b199122b7e572878b0f1a177a3e6058e0a0b2e6c26ccac516f42b4a3d2c20d8f9303ce5dd87708ee91df63c00599921d27965e40c2a8e4e1c9a57a8c9819321b8a37709cc0e2700345e74cac17121148393077d08f415c22334b0b0016328664fc77f0011⟩,
⟨487,0x37560f906b81ac092020,45,0xd0801540d8cc8796fa2dee3c587c98f981dc63b9c57c8d7a16003e300f38f0016665e40c270e4e1c9a389c858801a2f3a65607758d692dbc650cc9f8efe1b8a5c486ee08a41c9823d057088cd2c2c00580088efa⟩,
⟨1051,0x7c83d81e80e806d03601ae0c905d026410e06b,18,0x9e6132e27b645b8879988130f6643c7f115b62b923bec9e59616002c4e60858902a⟩,
⟨1487,0x6eac1f20f706b83380d6020,40,0x13e0db8340867f0ca63280361958a1bee3e4cad296f71e963ba459997aa32b004386b496de32863714b890ddc114823d057088cd2c2c005800d8eeb1c985ac46840e4e00223be8c9f8efe⟩,
⟨1671,0x1b2307c83c81d20c9,3,0x5cd8b421682⟩,
⟨1765,0xf907a83c81d00d806b8324132087,3,0x43d0810902a⟩,
⟨487,0x1bab07c835c0d6020,52,0x23506310b3699121e3457285de8f981638282c4d98f930b9e5694b7b8f4b08361b94343902a227630e00f38ee11dd23bec7800b3330aa3934ca20e4e1dd657a89cc0e2700345e74cac17121148393077d08f415c22334b0b0016328664fc77f0011⟩,
⟨1487,0x1b230cc83e41b40d806b83241740a004c824410e06b,17,0x158a2b4a3dc420d96b125f040847e490dc0d0e3ba477d9616002c4e608589023⟩,
⟨1781,0x1bab07c83a01ae06b,45,0xa0b163826cc7c995a52dee3d2c7f10bb61f3056fc7708ee91df661549cc078520463bac2f9844408e4079c5999930326457a8713801a2f3a6560ca1993f1dfc5c484520e4c00223be847a0ae1119a4f2cb0b0016⟩,
⟨487,0xdd583e41ae06b,43,0x1f7c0c295051e281bd461c05cf2304408c22204720f0a079c7800b332f883da472699441c9c57a800d8eeb326064c89cc0e2700345e74cac17121148393077d08f415c22334b0b0016328664fc77f0011⟩,
⟨1487,0x6c8f539a6e09403e41d206b,16,0x30a30e03ef86872a0a3c5057088cd11e83bf877d8f0016663da400d8eeb⟩,
⟨1781,0x6f5f4dc0f907a03a01b00b004c81c40d6049,30,0xc880fc22b94570c7cc04bc088e478881487df030a3bec599921d27965f10af517122c2c005800d8eeb325e64c0c9908a411e82b844669398⟩,
⟨1785,0x10007c83d01d00da06c02e81700b00548228110087,4,0x32203f08ae515c3⟩,
⟨1792,0x1bab07c83c415206b,53,0xb290e1c26dc57d0b0013663e3037f97641f301be43c28ef220523b807748b33243a4f2cbee984e1dd657a89cc0e2700345e74b7316d71b3e360c0f38dc52e24377045208f415c22334b0b00160b9e65107270e4d328664fc77f0e4c00223be8be21958⟩,
⟨1828,0x6eac2020f904402000d6049,70,0x36286531bee0eb07a580292b922ff8c89931c30f461dc8b710b009fc26cc6fb0afa1600285c7c98de71f185d94bb20ee01dd22ccc306984e27304cc00b4007a0fbe1c0078d06f50b9e651072717c41b3e360cb7316d703ce37146ee0e272e242290b0b001600345e74cac0f001c9a650cc9f8efe11e82b84466801b1dd639300088efa⟩,
⟨1828,0x37560f904402000d6049,60,0x13e0327c36c86f31a1612841b185f3088e1e14c8a109f2b941c907748b33243a4f2cbc817dd1dd664c0c990acc2bd44e6099807001e341bd42e799441c9c5f106cf8d832dcc5b5c0f38dc51bb8389cb8908a411e82b844669616002c0068bce8e4c32b03c007268011328664fc77f0efa⟩,
⟨867,0x1bab07c82200d6049,61,0x158a193e42c03798d0b22dc12841b185f330f6111c3c29914213e57287cc07241dd248749e597901dd664c0c990acc2bd44e6099807001e341bd42e799441c9c5f106cf8d832dcc5b5c0f38dc51bb8389cb8908a411e82b844669616002c0068bce8e4c32b03c007268011328664fc77f0efa⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨867,0xdd583e40d6049,72,0x2e6c4824aa899063224643cad586ff2b1427c0b4e8c9f1a10342c0f486f301ee11c84a3044420460d8c03d07df0e003c6837a8ee01dd2324477d8f00166648749e597902fba5fecaf5001b1dd664c0c990e2700345e74b7316d71b3e360c0f38dc52e24377045208f415c22334b0b00160b9e65107270e4d328664fc77f0e4c00223be8be21958⟩,
⟨1781,0xd64674029810007c83a01b00d5064826410e06b,20,0x1ec3520b1c0bfe23504690c6210b6088e64488b7109e2b94403877d801b27304cc0b73102a⟩,
⟨1792,0xd3708c42800f907403601920b004c825010006b,22,0x36c89b30f0a251881a91df1fc017cc599921d279657a8b8908a411e82b844669616002c4e608150eeb⟩,
⟨17,0x6eac1f206b,57,0x11a722743dc46840d0b1a2627c06fb8a171f265de07a595b6318c1c007cc06f5205430e01b185cf1b3e5b989980d832dae079c713939800343714b890ddc1dd62290ca20e4d1c9839380088ae1119a23d07748efb1666650cc9f8efe1df4585800b179d2f885f74bfd9958⟩,
⟨26,0xd91e9b82e010107e83a01b00c905c02c013209404401e40d6036,33,0x169a1ede5ac4b3597662cda3c687720fc2313a61e4c3b916e202e646885811df136627c07748efb1e0048749e58eeb2bd45c4845208f415c22334b0b0016⟩,
⟨487,0x1babd91e9b82020e806c032417009904a02200d6057,30,0x8f104471dc812f078c9766142e00686cf8efb166648749e5983432b057a8b891616002c64bcc981932114823d057088cd1f303bf07b10011⟩,
⟨487,0xdd5ec8f4dc10107403601aa0c905c026411006b,32,0xcfa2620329801a0d7e28b4bb30f1a1cb435240f393301af63c005999943327e3bf877d17dd306865606ee08a411e82b844669616002c3bf07b10011⟩,
⟨26,0x6c8f4dc17008083f41d00d806482e013209404401e40d6036,21,0xf19126855b86a410171310477c00d09b31df648749e58eeb2e24229047a0ae1119a585800b0f98⟩,
⟨867,0x1bd7d3703a01b009904001e40e206b,22,0x8f108a6088e111077204bc1df648749e598342e242b30af51616002c64bcc981932114823d057088cd⟩,
⟨1487,0x34dc0f1074036015209f04c82200d6036,8,0x27b426dc77913cb2c2c005877589b3⟩,
⟨1781,0x1a6e0a002a014209904001ac078038,13,0x4a10dbe111c3c28b33159857a845208f4119a585800b0ae1⟩,
⟨26,0x6eaf647a6e08083a01b00c905c026411006b,50,0xb5896471ede59b4a3b991a203a43707f011820dea173c352867f0cee19ac9971335267800680f38ee91df64f2cbee98341dd664c8af51712114823d057088cd2c2c0058559975b13e028b4bb30f1a06c63e60cac0f001df83d880088b33⟩,
⟨26,0x3757b23d3704041d00d8064826411006b,14,0x9c9801a136628b4bb30f1a06c63d8877e0f00166665600088f98⟩,
⟨487,0x1babd6469b81fc0f1074036019209904402000d6061,33,0x6f510b843703ef93932cd6173c4d98cc00df4055033f86a50ca61afc7c98efb327e3bf8bd517dd32b05c4800d8eeb0e88585800b0b33114823d057088cd⟩,
⟨487,0x3757a6e08083c41d00d8064826411006b,39,0x59ac87b8d69198019ac7a48d7419ac1a3457d0b001bc43e30bb301e71dc03ba4599984e32b03bacc990f9832923934ca1993f1dfc3be86e5801a2e24377045208f415c22334b0b0016⟩,
⟨1792,0x37afac8d3703a01b00c904c822010006b030816007e01c,35,0x63188098cc023be0f7438a0722136627c01f506280d6e3b84774993f1dfc3be8306921d27966004c0e8eeb0e882ccc3299616002c4cb83359932114823d057088cd⟩,
⟨1828,0x69b81d00d8066832413209404401ac098036,13,0x1013318c5ac48ef8ca0136627c0774921d2796585800b0eeb⟩,
⟨1855,0x4600f207403681b00cd0648318110087,4,0x2c6e469080b98c6⟩,
⟨1891,0x69b81d00d806b833419209904a02200d6031,21,0x94627244b108b710de310261ec39f913b21623bec5998eeb2bd45c4845208f415c22334b0b0016⟩,
⟨1933,0xd9169b82c00fd074036019a0c904e8264110080035816006201f,26,0x38e0d480d8843dcb738d832da81d8c7758dcb2e2437703a20e4d328664fc77f0efa2c2c005859988a411e82b84466932e⟩,
⟨1792,0x1bd7d9169b81fa0e806c032413208804001e40d601c,35,0x36386a9071403b833003c68aa70e1c1bc0380066b0ca65f74c0e98413264006c77599490e8839345598b331b5c377045208f415c22334b0b0016328664fc77f0efa⟩,
⟨1933,0x69b82800fd07403601aa0cd064826412c08804001ac078038,12,0x23483fdc37a98c4264045d8b52939d2c705b9c9980eeb⟩,
⟨26,0x1babd3704041d00d8064826411006b,47,0x2881b704ec0d0a35e46b4878d215e33003528154021819fc33b87001b5c2ed45598f0e03ce39683a20dcb1c9a652400d0ee61666650cc9f8efe1df45ea8bee995800223770b8908a411e82b844669616002c006c7758f98⟩,
⟨487,0xdeb81e40c205802a812403a005,2,0x34281c9⟩,
⟨2028,0x5801f408003b81ac0c205802b812407e020,7,0x1c706250d8e164c3be8b0b0016⟩,
⟨2028,0xdd5ec8b4dc101074036013208803c81ac09201d,54,0xc4e8fc230f261dc8b713920fbe21b46d307ec2ef636409980d521ad2079c4c407030cfa1d1062c8dcb1c9a3b847749943327e3bf877d121d27965f74c0e984132b03770af5171200363e6033f90af0d4a19dcb0b0016114823d057088cd1dd62acc5da8b33⟩,
⟨2052,0xdd5e9b82020e806c033413208803c81ac09201d,37,0x13011fae26207f6884a02fa1bd43ef93930b9e26cc51697661e341fb01b18bb515663bec78017c42fba6560b89001b1dd63e6033f8b330d4a19dcb0b0016114823d057088cd⟩,
⟨2057,0x37afb2204001fc0d6061026012404001d,13,0xd16036a342c65009f00df43ba4b0b00162fba607433f8b33⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨2052,0x6eaf4dc101074036019a09904401ac09201d,34,0x3468de21f185d987c988091e36055072d07441e543d8870708041dcc3bec77f8b33328664fc77f0efa2c2c0058bd519580022229047a0ae1119a006c7758f98⟩,
⟨2060,0xdd5e74020209903c01ac09201f,33,0xc9f13e033585148de21f18342cbb30f1b0d4e1afc62b8e5a0e883ca87070ee61dd23bec77f8b33328664fc77f0efa2fba6074cac00111bb8585800b0f98⟩,
⟨2221,0x1bd7d37099c1d00d804c825011008003c81ac0c2049,22,0xc4e987921d245b84c407df272642c047c818e2b1427c05999616002c5f7445208f415c2233400d8eeb⟩,
⟨2323,0x37afa6e08083fc1fa0e806c026412808803c81ac09201f,31,0x3344362071a0e28312865008ad1a161a9c3a20c591c9a3c64bbd97661dd22cccca1993f1dfc3be8c0e8ddc114823d057088cd2c2c00581b18f98⟩,
⟨2052,0x3757a6e08083a01b00cd04c82200d6049,42,0x4e604a113103d2c8b701ea0abe2c709c990b00d7c26cc7c98a2d12262ed4559880c265c19ac32988041dc23ba4599921d27965f74c2a99581dd664c856615ea114823d04669616002c2b842fc0f98⟩,
⟨2323,0x6eaf4dc101074036013208803c81ac09201f,27,0x1b0c6858b151ee21af84f80f93145a244c997066b0cee3b847749616002c6154cac1932114823d057088cd1f3020105da8b33⟩,
⟨1487,0x3757a6e08083a01b009904401e40d6049,44,0x22be4c0c4c4104b1fda21280be96b10dea1f7c9c98f710b9e26cc4f80a2d2ecc3c683f6067f0d4a194c4898363176a2acc7748efb1e002cccbe217dd32b05c4845208f415c22334b0b001600363bac7cc0804⟩,
⟨1487,0x1babd3704041d00d804c82200d6049,24,0x39e65242d4080c1ec438382e78804328664fc77f0efa2ff665600088ddc114823d057088cd2c2c005800d8eeb⟩,
⟨26,0xdd5e9b82020e806c026411006b,51,0x1a143910653193227c035f8f9314c05d980ee0aa715663c746b70d791cb41d107b10efc1d0a65406b00e4e3292651061c05cf00343e607490ea51df63c005999943327e3bf877d181d308265600088ddc114823d057088cd2c2c005800d8eeb⟩,
⟨1487,0x1bd703a01840b0055020808003a005,7,0x2881b704ec0d0a19fcbd5010e⟩,
⟨2028,0x6a774dc14008003fc1ec0f107603a01b009604001ac0be01f,26,0xc819562131002a8b5e890f1a1218a03610b330c1a3bac7270efa1b083730b890ddc114823d057088cd2c2c00586d09944⟩,
⟨2052,0x2000ff07e83c41d00d806b83501a00cd06402c013a099044021c0d604c,13,0x125d1fe032acc3c955a2abc3bec9e59616002c5ab8a059412⟩,
⟨2028,0x3757a9dd3703a01b00c804c82200f206b,60,0x8880334453898810083520391071c0fd81afc33586530b9e3d2cb5701dc154e3c7485881e11af235ec5d88e5a0e883a146d68d841ac039386d0994932883a487528f001df45f74c0e984132b0006c775993032642b30af50dcc2e24377045208f415c22334b0b001600342acc5da8b33⟩,
⟨2052,0x6eaf4dc0e806c0264110079035818409201f,57,0x75083e21b401417c615481ea027d8d511a9a1c38381890f0778333c31406c40e341c500de0c4019403dc468588ad0d4e2ec462b8e5a0e883b987749943327e3bf877d060d2fba6074c2099580022377000d8eeb15662ccc997066b0cee585800b1932114823d057088cd⟩,
⟨2060,0x6c8f4dc10007e83c41d00dc06c035419a0bc04a02200d6031,20,0x23262518a5a173625d85550b221906263a627cc8f191d324057d4b738ae11df62cccb570988⟩,
⟨2323,0xd91e9b82000fd07883a01b80d805e02c015209904b025011006b,17,0x110e228a5cd88b7111b27243bec90e93cb1dd657a845208f415c22334b0b0016⟩,
⟨2060,0x3647af4d3704001fa0f1074036019a09d04c82200d6031,19,0x40e892b13012584251848990b12dae20304c40ae11666650cc9f8efe1dd64cb8a059412⟩,
⟨2060,0xdebec8f5e9a6e08003f41e20e806c033413a09904401e40d6049,37,0xc9f1a16562837981e905ea42c0961078503d4244c7791392101a1f7c0be880c28240d507748efa243a4f2cb0b00162f205f1000d8eeb326064c845208f415c22334997140b⟩,
⟨2060,0x6eaf4dc0f1074036013208803c81ac09201f,59,0x28b48af09f020903dc46a40d081a160ba4173886d00f41f7c8f108a7088e11100de00f7198020307700ee919223bec90e93cb2fdc5feccac001b1dd62b30af5192f326000685da8b330cd619dcc990e4e1c9a3714b890c561008650cc9f8efe1df4377045208f415c22334b0b0016⟩,
⟨867,0xdebe9b81d00d804c81e40e206b,3,0xd8c5dd8b33⟩,
⟨437,0x3757b22d3703a01b009904401e40d6049,35,0x34480da8d0b193e22b49980d691aa4079c0aa065310082ec462c8dcb1c9a3ba45999943327e3bf877d17aa303a65606ee1712114823d057088cd2c2c005800d8eeb⟩,
⟨2052,0x6f5f5e808003c81ac0c2058027812403a005,13,0xd121aba18840f38c42328664fc77f0efa0c1a585800b181d⟩,
⟨2323,0x1af408003f41e20e806c034019a09904b02200d6054,20,0x2ba657d48b7191c30f66410c84155b2d4a5b9c9980d9f1ad23574ca1993f1dfc585800b16ae⟩,
⟨2361,0x1a6e0bc03c41d00de06c035c18c09904b022010007903a01ac0b0049,23,0x3f089c9189f101a1f7c9ab13521e9621b45538aa4243a4f2c77595ea114823d057088cd2c2c00585598b33⟩,
⟨2418,0x1af4d3705e02000fd07883a01b00cf066827c13208804001e40d6049,14,0x6280939227a50d0b6b8d791af6244cb4e9943327e3bf88578eeb⟩,
⟨2583,0x1bd713382000f206b02a812403a005,15,0x1c0c593061c154e07246280d790c1a585800b17dd30822acc33f8b33⟩,
⟨2583,0x37afaf4d37099c1d00d804c825811008003c81ac09201d,30,0x7ff189d0fbe61ecc3c886d22dc36989980a4018a6367c6b48d5d142e4e4cac509f015c2233447a0efb328664fc77f1616002c610400d8eeb⟩,
⟨2615,0x1af4d3709982f010007e83c41d00d804f826411008003c81ac098049,9,0x16b112e4327c6600ee9327e3bf877d1948⟩,
⟨2622,0x9fc29806b026812408800c,6,0x1c98c3f19dc342c7700c91⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨2634,0x35e9a6e0a404001fa0f1074036019a09904b02200f206b02a013c092044,20,0xea11101720c01260235204898c531aba650cc9f8efe00363bacc981932114823d057088cd⟩,
⟨2615,0xdebebd34dc10007e83c41d00d804f826411008003c81ac09201d,34,0x34081c918ac292868409721ee228f804f81bc02a828dc50b99481dd22cccca1993f1dfc3be8bd517ee2ff661046ee08a411e82b844669616002c006c8578eeb⟩,
⟨2652,0x6eaf4dc267074036013208804001e40d6049,46,0xad311712da644347fb13300fbe28b4456818e2b1427c077d801b215e3bac4c4067d16521c0c3a20dc5146e1a945da801a1bb85c4877d0ab30cfe194c4060f1a036a3c001b188a411e82b844669616002c2cccbee9958⟩,
⟨2419,0x3757a6e074036013208804001e40d6049,60,0x4d20bd4223897332100eb01ff955b0e341884b4e8c422d62342c64f8a5c2d5c33006b0098803ce19f40aa0c570e88371451b83541dd2650cc9f8efe1df41834bc817aa2fba60740088ddc2e24006c775801a176a2ccc3299616002c1a944060f1a036a3c001b19958114823d057088cd⟩,
⟨2615,0x6f5f647af4d3709fc2000ff07e83a01b00cd04c8258110079035816009201d,49,0x1123131057b825081e905ea5cd822396f51fe002a8c8e189f30f618706fb16d73208640cc8401c91af65af848996bd2d3a5ac468583541df6650cc9f8efe0c1a5e4000d8eeb159857a845208f4119a585800b0ae12d5c3c687800363⟩,
⟨2652,0xd3708c42500d805b82c013e09904401e40d6049,19,0x21280be92c30fbe3f807f98b33279657a8b8908a411e82b844669616002c006c7759393⟩,
⟨2653,0x37afb23d3704001fe0fd074036019a0b7058027c13208803c81ac09201d,35,0x57d46fb152601883bd0ba3874c08885520b9f12ec2aa86480c840a5c1df62cccbd517c42bd4585800b001b1dd664c0c9908a411e82b8446686902d5c3c687800363⟩,
⟨2809,0x69b82500f105881e40d6049,7,0x5f440689882c2c005800d8eeb⟩,
⟨2652,0x1bd7d91eb234dc10007f83f41d00d805b827c13208803c81ac09201d,22,0x6a403932aba027c0de19081980297052e8ee019223becc9f8efe2ff6006c7758af91e343c001b197c4⟩,
⟨2653,0x4cc14c07f83f419806b030012403a005,9,0xa3e013e06f07238cc0327e3bf87270efa⟩,
⟨2634,0x6f5f5e9ac8d3704001fa0f107403601a20cd04c8258110079035813409201d,16,0x14941a0468403912d3a35207700c91327e3bf8bf717fb0378027c00d8eeb⟩,
⟨437,0x1babd3703a01b00c804c82200f206b,46,0x34081c9122629286500a3714ba562852e0f9318ac37147270bc3176225cc85786a50ca6203078d01b506c630e03f60bb51dd23c005999943327e3bf877d17fb32b03770b8908a411e82b844669616002c006c775801a⟩,
⟨2028,0xd9169b823810007f83f41e20e806c033c19a09904401ac0c201d,32,0x1fe0111cc3d80c42da864203428d7b2d7c244cb5e969d328664fc77f001b0e882ccc6e597121bb85ab885786a50cee585800b08a411e82b844668eeb⟩,
⟨2060,0xdebec8b4dc10007f83f41e20e806c0334132088035818409201d,41,0x115e2088229c9808447088803103428d5d187c310868407ec1dc2324477d9943327e3bf8bd5180100363bacc981932159857a83a20b333292372cb890ddc0d4a19dcb0b0016114823d057088cd⟩,
⟨2060,0x6eaf4dc0fd074036019a0c804c82200d601d,35,0x20245d98f9310180550bd5195800363bac00d07441666229047a0ae1119a3c6c7950ee61df639687071616002c3be8ca1993f1dfe30e0ca219491ec406d40088efe⟩,
⟨2419,0x6b202000ff07883b01d00d8066826412808804381ac09c04c,17,0x187b22dc64209c990b02d7c5628b5e969d194034206858ee9327e3bf8b0b0016⟩,
⟨2615,0xf884001fa0f106c034019a0c804e826c13204c,12,0x24ba32ac8f396e72bea6470c821908243a5ab8a059412⟩,
⟨2634,0x1a6e08803c416206b027812404001f,16,0x8880330453898800363bacc981932159857a845208f4119a585800b0ae1⟩,
⟨2652,0x10007e83c41d00d806803341900b004e826c13204c,3,0x556c51b96ae⟩,
⟨2419,0x37afac8d3704001fe0fd07883a01b00cd0640274132088035818409801f,31,0xf841ed04442d3a4c0452e0a4a18841b084b98ee119224f2cbc818011dd664c0c9907442c2c005859988a411e82b844668c3832883bf8b57132e⟩,
⟨2634,0x6f5f645a6e078834419a06b030813409201c,18,0x7e865e08885a749809616002c5fecc00801b1dd664c0c9908a411e82b844668c40⟩,
⟨2842,0x1bd7d7a69b82000ff07e83c41d80e806e034017806b0308134092011,29,0x191e2bea5578b7389881ad21bcc07e84be1df6650cc9f8efe243a4f2cbc817fb00363bacc9819320e88585800b0b33114823d057088cd⟩,
⟨2060,0x3757a6e07e83a01b00cd064026411006b,50,0x81d1256114e111c2220b1a149425cca09140b265c1afc335865310185ab859999581dd664c0c990acc2bd400686e597121bb8229047a0ae1119a3c6c7950ee61df639687071616002c3be8ca1993f1dfe30e0ca219491ec406d40088efe⟩,
⟨2419,0x37579d007e01ac0c2049,26,0x68586a7193e194c4f80cd60d1a28a45d90de21f183ba477d17dd303a65603a20b3318ae0044ca1993f1dfc3770b0b0016⟩,
⟨437,0xdd5e9b81d00d8064026411006b,54,0x8af104826061afc453865e0b50333c2238444188005500e780f7198020304b98c3832883c6cca48e5a1e543d8870701b51dcc3b806488efb1dfe2cccca1993f1dfc3be8bd517fb300265600088ddc00363bacc981932159857a845208f4119a585800b0ae1⟩,
⟨1630,0x6d402000ff07e83c41d00dc06c03401920bc058022010e06b,9,0xe812a9240347490ea5328c650cc9f8efe⟩,
⟨1630,0x36a1b22d3705382000ff07e83c41d00d806482f011006b030817409a01f,27,0xf8422203da1a104becb36865e0d88367c6688cc81bec3b846489943327e3bf8b0b00161dd664c0c9908a411e82b844669949⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1630,0x3757a6e07e83a01b00cc05e0264110078035818409a01f,41,0x1062114e42606a404470888076807f865e32a865247870f2a1ec43b9877d9943327e3bf8bfd980132b00044b89001b1dd664c0c990acc2bd4229047a08cd2c2c0058570801a036a396835f8b33⟩,
⟨2060,0x69b81e20e806c032413208803581840a204d,20,0x20c4229c2238444202e12b46a40efb1dd65c48c981932159857a845208f4119a585800b0ae1⟩,
⟨2634,0xd91e9b82800ff07e83a01b00d0066032413209404402000d6061,27,0x461caaf913a13105ac447c8f71136656288ef90171dd23bec599921d27963bacb8908a411e82b844669616002c3c687800e5a⟩,
⟨1630,0xdd5e9b81fa0e806c0330132088035818409a01c,42,0x1ed03e10d84111068412fb2cda292866c01da10183c683800bb10cbc1afc72d0ee119223c00599993f1dfc5f74bfd980132b0006c7759930036a194cb0b0016265c502c3359932114823d057088cd⟩,
⟨246,0x37afac8d3703c41a20cc06481ac09a01f,25,0x26900fa0f8404c00f60e50111068412fb2cda3520c9f8efe002c5e40bfd801b1dd664c0c9908a411e82b8446686cb⟩,
⟨246,0x6eaf4dc0fd074036019809904401ac09a01c,62,0xb5b928a209a360cb4712051b3e6348c63952a2aba63048c391a82d7a44e8b588a2d1ee226ccac511df202e03d878e83631d0a37147070e4d1c9c19787490ea51dd23bec7800b33328664fc77f0efa243a4f2ccac00111dd63770af51712003406d43299616002c4cb83359932114823d057088cd⟩,
⟨1630,0xdd583f00d604d,13,0xde219ac38387c60bb51666650cc9f8efe1df4585800b0011⟩,
⟨1832,0x1bd7d3703c41d00d80660324132088035817009a01d,28,0x20c4229c80b874c0f0a35201b701da1df65ea8bfd99322e242b30af508a411e82334b0b001615c21a4033f8b330218027c00d8eeb⟩,
⟨2842,0x6eaf647a6e07e83a01b80d806802c013209604a02200f206b,31,0x5cd88069549145a574c4d9916e23be61ec80b8efb166648749e58eeb2e24229047a0ae1119a585800b001a036a3c747428ea51d243c001b19958⟩,
⟨246,0x1babd3703a01b00cc04c82200d604d,59,0x477cac513201ee22ff8b5883932cda352058d16e72660367c6b48d490d0237d83940f1d06c63a148578dc51c1c3934352809f02a819dc07b065e1d243a947700ee919223c005999943327e3bf877d121d27965ea8bfd995800223770b8908a411e82b844669616002c006c77581b5⟩,
⟨246,0xdd5e9b81d00d8066026411006b,47,0x1b0864a871c2cda3520525132e0d7e19ac32985cf17623c746b70d791cb41d107b10efc1d0a35807271949198003d87490ea51e002cccc9f8efe1df45f74c0e9958002264c86ee08a411e82b844669616002c006c77581b5⟩,
⟨922,0x1af4d6469b823810007e83c41d00c904c82540d6061,22,0x1cd06850cd635a499713300a02650cc9f8efe1dd664c856615ea0e88585800b0b33114823d057088cd⟩,
⟨1832,0x1a6e08003f41e20e806c03341920b604c82200d604c,38,0x11194a62162347caa216d1273a5324b4f155b2d7c6310c609187202644e8b588d0b193e56287748efa2bd4007c00d96ae3132405cb358efb2e24229047a0ae1119a585800b0eeb⟩,
⟨2634,0x1bd7d3704001fa0f1074036019a0c904c82200d604c,43,0x276c3e987dc0dbc4f6833f80da10b812609e6066b0fbe111c3c2932e266c3fd88f211df272642c039418813156405cb358efb166648749e597c42fba64c8af51712114823d057088cd2c2c005800d8eeb⟩,
⟨2842,0x6eaf4dc0f005402400d605d01e008002200c,30,0x69982741c9a1b7c03a00e810b812603ef8b33328664fc77f0efa2f205f10bee9958002257a8b0b001600363bacc981932114823d057088cd⟩,
⟨2842,0x6eaf4dc23107803a01b009904a82200d604c,50,0xb9998c51ff2404ca9116b11de8327ca56110e2b14463881a8ff61634025806212c4088e1e147f0189f31023ba477d8efa243a4f2cbd519582bd45c48b0b001600363bac0da80f6266e4cf099a867f0cd64cb8c9908a411e82b844668b33⟩,
⟨2961,0x4600f207403681b00d40668324110087,3,0x44ecb69873f⟩,
⟨2842,0x1babd3703c01d00d804c825411006b,37,0x6811a9203100aa04470f0a2c687f00b910cd636749971330266e3bec5999943327e3bf877d13cb2f546560c990ddc2bd45c4845208f415c22334b0b001600363bac0da80f6⟩,
⟨867,0xdd5e9b81e00e806c02640d6060,12,0x6c63c647070e4d328664fc77f0efa2c2c0058cac0011⟩,
⟨867,0x1babd3703f41e00e806c026411006b,35,0x1e34b6a10af0ec61a9433e867f0cee1c005d88ab31e1c3c6872d036316343b987800b33328664fc77f17dd32b000447759712114823d057088cd2c2c00580da80f6⟩,
⟨1792,0xd37066833011c08003f41e20e806c034019a09904401ac09a01d,27,0xdb8340878512263f988578dc52798027c0aa010c0cfe1a405998efa27963770af51712114823d057088cd2c2c005800d8eeb⟩,
⟨923,0x1babd3703f41d00d804c82200d6060,44,0x2dae43d0b73839b145a37147070e4d1666650cc9f8efe1df400446ee15ea1366477c997066b0e006204c3d8a4a00345ea8cac1932202e59ac1b180f61df65c4845208f415c2233477581b5243a4f2cb0b0016⟩,
⟨1891,0xd3704401e20b1035814009a020,17,0x44401aa229c406898800363bacc981932159857a845208f4119a585800b0ae1⟩,
⟨26,0xdd5e9b81fa0e806c026411006b,39,0x6410b98100d2ab655243b186bf10181d101cd940b282419ac3298700310261ec80b8a4a2d5c59ac1b18efb16665e40bd519581dd664c8b8908a411e82b844669616002c00680da80f6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨26,0x6eaf4dc0e806c026411006b,37,0x13300e4835a45148d7a1bc4372c57d0bb21600383832f0efc1f182ed400d00f6036a3b807748b33328664fc77f0efa2fba6138cac00111bb85c4845208f415c22334b0b0016⟩,
⟨246,0x6eac1f806b03080e0060020,5,0xbb20dd03e305998016⟩,
⟨246,0x1babd3703a01b00cd04c82040d6061,49,0x16be146e5af4b4e8d08033407a461c19442d5c65247c98f0e1ec42ecc5d88f981dcc650cc9f8efe2796004418d102a1cb4035800d979032b003d842e07df08e41110c9819322c2c005845208f4119a2518814902300343bac5998ae1⟩,
⟨437,0x1bd7d3702000d606102600e0060011,26,0x5384af07d4342c3298c9f0cfe27c036f890f11f23ba477d060d2f205f7400d8eeb08e4585800b0b33114823d057088cd⟩,
⟨246,0x6eaf4dc0e806c02640d6061,31,0x65246600f6201ec2ec40da80d6327e3bf8bc819580022006c4a304720888408cc9819322c2c0058452085c0fbe40a400d0eeb11e82b844668b33⟩,
⟨26,0x3757a6e074036013206b,18,0x61c0c863288383872700f620540068ca1993f1dfc3be8b0b00162f8865600088eeb⟩,
⟨246,0xdebec8f591a6e07f83f41e20e805802a413206b02480c0040011,35,0x627cc8410e92abe5628b4e8ca01a10342c0f486f301ee0bd425f03541dc03ba46488f00327e3bf890e93cb2c2c0058bc817fb00363bacc981932114823d057088cd⟩,
⟨246,0x6f5f647ac8d3704001fe0fd07883a01320790358124060020,49,0x66b07584cb81c9909b037856280ed0cc026123520976187a1f986420c4f10cb219840c8223844401ec4e483ef817d1dc0324477d993f1dfc183490e93cb2ff657a8b89001b1dd664c0c9908a411e82b844668c862c2c005857c97c4⟩,
⟨437,0x69b82980ff07e83c41d00cc05802a41320880358134088010,35,0x4cb8335909b075856281c981da26123520c3d0fcc313c432c81913921dc0324477d860d243a4f2caf517122c2c005800d8eeb088864c0c990447114823d057088cd⟩,
⟨437,0x37afac8d3703fc1fa0f107403301320790358160092010,32,0x22bc41206a40d0805d20b9c436807a0fbe06d40de0cc01df664fc77f17ee2ff6006c7758c862c2c005857c97c4088864c0c990447114823d057088cd⟩,
⟨474,0x37afac8d3704001fe0fd07883a01320790358160092010,19,0x64207ec92ec260206d422384441dd664c0c9908a411e82b844668c862c2c005857c97c4⟩,
⟨867,0x1f107402e81700b00548228110087,4,0x1f84627cc821908⟩,
⟨923,0x1b23d3704001fe0fd07883a019a0b0054826411006b,26,0x922152624d6627077a148423e24484aa4173e2aa855741b193921df648749e58eeb2bd4229047a0ae1119a585800b16ae⟩,
⟨1630,0xdd5e9b81d009904081ac0c0049,39,0x3d84a30472073603dc25f01da15f23c647c98bbb17863e607700c9116665fec45208f415c2233400d8eeb1b8600687270efc1c9a321870700111df4650cc9f8efe2c2c0058be21958⟩,
⟨246,0x1bd7d91eb234dc0ff07e83c41d009903c81ac092011,25,0x4a1073603d8bb30acc2bd432182391616002c2ccc45208f415c2233407b801b1dd63244770193f1dfc5fec57c97c4⟩,
⟨923,0x69b82500a803c81ac092011,13,0x2c202d025183ef8ae1119a23d0599801b1dd612f817a8354⟩,
⟨1792,0x1bd7d6469b84cc0ce0358124048011,26,0x1f0865304d2013c04c0c9f1a105ac4c9f8efe1df45e4000d8eeb08e42ccc45208f415c2233417a835409523ba4b0b0016⟩,
⟨1828,0x69b84602240fe07c01fa0fa07883a019e0cd05c02c015206b,24,0x24d857d092215261de852108f897472a885cd0aac95522d3a3bec90e93cb2bd4229047a0ae1119a585800b16ae⟩,
⟨1792,0xdd5e9b81d00990358180092011,67,0x27787a58b29154e1c0c3d607a80e001c907b7991c322a6298c4f989c313662681b1910d21d20e6c9c990b0136627c051680f615f23c6425e00f708e43b807748c91243a4f2cbee97fb308257a8b8908a411e82b84466801b1dd6370c00d0e4e1df839345598b33190c38380088efa328664fc77f1616002c5f10cac065e⟩,
⟨1630,0x1babd3703c41d00cd04c81ac0c0049,61,0xd79154835a443693300fbe45b48639393215e26cc9e60a2d25825574c3c188330f86420c36986c30d63f647eb93011df64f2cc208eeb2bd4370c00d0dc51bb85c4877e0e4d15662ccc643065e088864c0c9904470e00229047a0ae1119a2be470700112c2c005877d1943327e3bf8be21958⟩,
⟨437,0xdd5e9b81e20e804c81ac0c0049,48,0x265c19ac8a7809f077a4c0c51f16b11ee226cc4f80a2d037806d4660065e15f23ba459993cb2ff6006c7758dc30034393877e0e4d190c38380088efa328664fc77f1616002c5f10cac0444326064c82238700114823d057088cd⟩,
⟨437,0x6eaf4dc0e804c81ac0c0049,43,0x62707e61032272420286a40ee4030a311478d01b5088e11103800c861df63c00599921d27965f10c1a19582e24006c775993032642b30af508a411e823345708e4d1c1c0044b0b00161df4650cc9f8efe⟩,
⟨437,0x3757a6e07402640d6060,21,0xd832746307c61c01b5328837147271943327e3bf877d0ddc2e24229047a0ae1119a585800b001a⟩,
⟨1630,0xdd5e9b81d00c904c81ac0aa048,47,0x5cf8b5f15ee2ecc502ca0906bf2cd65ab833586531980173c0ee0d79327e6560c99001b1dd6370c3a20b33184c3bf00088f1918663bf872d01b5274e64109d2991b2d9c4e88b8908a411e82b844669616002c4e8c00d0efb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨1630,0x6eaf4dc0e806482640d6048,45,0xd121a101c70b368d482abe36406cf8d4b0cbc64109d293a227464e9c7730ee11dd23bec780193f1df46074cac0ddc1b861d1077e00111e3230cc72d0bb1184c5c4845208f415c22334b0b001600343bf80da8b33⟩,
⟨1792,0x6a742c00f1070034419a080030816004001f,5,0x6c21a121c70b4e8d48⟩,
⟨1828,0x6c8f53ba6e0a003fc1fa0f607883a01b80d006302f010006b030817c09801f,29,0x1111293e5cbcc81958a2a92557cb5e8c9f13103424685890f0d8418a07748efb1e002ccc77d060d2c2c005845208f415c223347759766⟩,
⟨1891,0x69b83e210007e83d81e20e806a034019a0c806302740d604c,24,0x22645cbc90295ee24c864706559904320a640cc840efb243a4f2c77595ea114823d057088cd2c2c0058a09140b⟩,
⟨1630,0x3757a6e07402640d6048,61,0x444019a229c4c4155d0ec61c8839207002ecc502ca0906bf0cd6194c2e781dc2cba5bbc0f08d791af636106b00da1328830e032f0bb11e323bf06130c331dfc3bec77d17dd303a6560008801b1dd664c0c990acc2bd43730b890ddc1b8600683a21616002c2ccc45208f415c2233472d01b5⟩,
⟨1828,0x3757b23d3703c41d00d004c81e40d6055,34,0x1b193922abe1f7c35f886d0ca62a200f38f00243a4f2cc2095ea00363bac6e1801a12e6229047a0ae1119a2acc5d881b516663218b0b001615f21978be21958⟩,
⟨246,0x1bd7d91eb234dc0ff07e83c41d009903c81ac0b0049,3,0x76807b1766⟩,
⟨1933,0xdd5e9b81fc07903581840b0049,27,0x1c7068b0c421a1632800aa065313e01afc7c98a2d1dd23be8bd5181d32b0006c77587442c2c005845208f415c223345d88b33⟩,
⟨1828,0x1babd91e9b81e20e806802640f206b,17,0xd6001ec1c90cac0ddc2c2c00584b988a411e82b84466878d0cbc06d46e1801a⟩,
⟨1828,0xdd5e9b81e20e806802640f206b,36,0x2ab40d8c9c916ae073603dc0ed19490e483b80648993f1dfc48749e597fb2bd4006c7758c862c2c005857c97c432b05d983c68dc3003425cc32f01b5114823d057088cd⟩,
⟨474,0x37afb22d3703fc1fa0f1074034413207903581840b0049,32,0x1aa411a861f0d082d3a03dc0ed19491dc03b846489943327e3bf877d17fb300260746ee001b1dd61d10b0b0016114823d057088cd17622cccbb30d48⟩,
⟨246,0x6eaf4dc0f107402640f206b,61,0x110d293e5cf8ac5189a2236328087513921a161f7ca0586a710da19ac329965d2dde2a200f38cd81b0835806d080f603b437d838d0d480e485d983c68af917622acc7748efb1df45f10c0e984132b064c800d8eeb1b985c486ee0dc300341d10b0b0016166625cc32f01b5114823d057088cd⟩,
⟨474,0x6b233a0160078834410006b03081600aa049,16,0x1a101a9cb4e865319801a14667871a327e3bf877d07442c2c00585998d48⟩,
⟨1828,0xd6469b82980f1068833c0d6049,16,0x1ee1110b4e93031dc03244c9f8efe00363bacc981932114823d057088cd⟩,
⟨2060,0xd64053019806b0308154092005,5,0xccf039e3300c9f8efe⟩,
⟨2323,0x37afb22d3704001fe0f107403641a209903581840aa049,57,0x10c225324a68947821d30ca5520c4d155421d244341b19029272456284a30988194007a407e82f508884c04406165d21625bbcb6a0d7b06a83ba4ca1921d27965e40af51712326064c800f801b1dd61d10b0b00161666229047a0ae1119a5ac468407242ff66524c9f8efe⟩,
⟨2323,0x1bd7d9169b82000ff07883a01b20d104c81ac0c2049,20,0x1aa430f848987241a903b846489943327e3bf8bfd98011bb8229047a0ae1119a585800b1949⟩,
⟨2615,0x6b2029c0ce03581840ae049,7,0x310861f0d081dc23244c9f8efe⟩,
⟨2622,0x3591a6e0c8034016009903581840a2049,18,0x7eb90231980111c2220c40094e64fc77f1616002c3bacc981932114823d057088cd⟩,
⟨2634,0x46221d0cd03fc1fa0ee073836819e0bd05d02c0136087,9,0x1284222050ac825920527985498a05921d⟩,
⟨2634,0x36a1b22d3705381fe0fd07883a01b20d003581840a8049,48,0x2c1c4a1082691102264481cafb0a4a227c28dcc82990332105570ba58e8130fe6478aa6955e2c905b84b6f8d9f1ad235487490ea51df66518ca1993f1dfc48749e58eeb2bd465246e597121bb8229047a0ae1119a585800b1766⟩,
⟨2842,0x7f02000fd078839419a09d,2,0xa0d1412⟩,
⟨2961,0x1a6e11888743f819a08e04001fa0f607883b81d00cf066831814c09904b01ac0c2055,27,0x408c22202220188412c34293cc0cd62c68a4f8efb279657a8b8919303264007c00d8eeb0e88585800b0b33114823d057088cd⟩,
⟨2961,0xd6469b82380ff07e83d81e20e806f034019e0cd064031816009904b01ac0c2055,46,0x222115d01884f6834293cc0cd61d8c6770d271a0440b08260b912c065af4c9f8efe279657a8b89001b1dd664c0c9907442c2c005859988a411e82b8446697661af66478c3f99242abc3becc38190831a4640caad16ae⟩,
⟨2998,0x10007e83c41d00d006682c015a09d,3,0x49209321412⟩,
⟨3102,0xd3707c433416008003f41ec0f1074034019a0c806302780d606102c01540a004f,19,0x333c38c87630d844f303528efa279657a8b8907442c2c005859988a411e82b844668d7b⟩,
⟨2961,0x6f5f591a6e07f83f41ec0f107403781a00c6058026412c06b03081600aa049,42,0x81f044708880ef4062036e0d0a19fc32986cb183c34205c88a3e30e06420c3f955a2abc3becc9f8efe2f546074c9819320e88585800b0b33114823d057088cd190e5d9808716ae1018006c77597fb⟩,
⟨1891,0x1bd7da86c8b4dc0ff07e83c41d00d904c81ac0c2049,50,0xb5e96be1a101d8c0f4819a088801e837988a7101a26205c896ed2cba42c4b7796ae2da820306bd8a4a12265d98ca1993f1dfc48749e597902ff66004b89001b1dd664c0c990acc2bd4370c3a21616002c2ccc45208f415c223346439949⟩,
⟨246,0x3757a6e07883a013206b,30,0x40481540ca62ecc35f8f930ec665507950f6201ec3b9877d97aa32b0004400d8eeb00341d10b0b0016166625cc32f01b5114823d057088cd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨1891,0x1bd7d3703f41e00e806c82640f206b030813009201e,54,0x89f021d1e22626888691f121d21f7c9c9818e2b14412c65016481a10342c6b48988215e20100f3867d0d4a194c7730ee9328648749e597dd003e006c7758dc317622ccc64317c41b965c486ee08a411e82b844669616002c3300ca48f1a1e003968c9f8efe⟩,
⟨1891,0x1bd7d3703fc1fa0f007403641320790358184098049,75,0x491077a11ec2d5a4134b9a021d293859746c18a4024ba627cc4e189a154e236c88690e90e1c26203ef90b00d6e23e40c7158a13e03280a05932e1a10342c33586a70cee1d8c6600ee91df6650cc9f8efe1df448749e597dd303a6104c990acc2bd4007c00d8eeb1b861d105598bb116663218be219491b963c687800e5a2e24377045208f415c22334b0b0016⟩,
⟨26,0x1babd3703a013206b,39,0x334438d06c40ca6310038a01540ec61e345d88f1a1e1c03d84b9865e1cb41d100da8dc300343b987800b33328664fc77f0efa2c2c0058bd5181d32b0004445208f415c2233400d8eeb⟩,
⟨246,0xf807802040d6061,8,0x1e1c2ec05d88ee61666650cc9f8efe⟩,
⟨437,0x37af9d004001ac0c2058026808002e005,11,0x14c8329871402a82ccc77d060d2c2c0058bd5181d⟩,
⟨1630,0x1babd3703f41d00d904001ac0c205f,75,0x3290b1c97361e921524553913a0a7e5ac41068c38193e5e4864e99440a8816a06fb0d4d1ac01c0c192011b0cfe194c7b10532022a3b987748efb328664fc77f060d2fba6004c208ddc2e24007c04483541b22004477d070810142e8c90e93cb159857a83ef8187036a13002e2179d02161624c990dc30eae00685999616002c006c77588a411e82b844669958⟩,
⟨1891,0x1bd707802000d606102d01580a202000e806402e005,16,0x1a723c642a20d520e06046c33f8ee9328664fc77f0efa002c5f742e20b33⟩,
⟨1630,0xdd5e9b81fa0f007403640d6061,49,0xd3d1e1c27c0bbd84030a541afc32987630bdc1c8838e065e0a6a13000c380f01b22370c7731943327e3bf877d17dd303a61046ee07572c2c00582e2010b01125e74cac035400363bac2c4801a3264229047a0ae1119a2ccc07b0011⟩,
⟨2052,0x6eac2020fd07801ac0c2058028812006202800f806402e010,19,0x34f478709f02ef6100c29506bf1dcc2cccca1993f1dfc585800b17dd303a6104cac0011⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<101 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x3d20104020003f007c00f401e003b007400e401c0037006c00d401a0033006400c4018002f005c00b4016002b005400a40140027004c0094012002300440084010001f003c007400e001b0032006000b80150028004c0090010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0x102020003f807e00fa01f003d807a00f201e003b807600ea01d0039807200e201c0037806e00da01b0035806a00d201a0033806600ca0190031806200c2018002f805e00ba017002d805a00b2016002b805600aa0150029805200a20140027804e009a0130025804a009201200238046008a01100218042 else 0x186030806080c0017e02f805e80bc017602e805c80b8016e02d805a80b4016602c805880b0015e02b805680ac015602a405400a7014c029405200a301440284050009f013c027404d809a0132026004b8096012a0250049809201220240047808e011a0230045808a011202200438086010a02100418082)) else (if page<4 then 0x20604080808100090a03fc07f00fd01f803ec07d00f901f003dc07a80f401e603c807880f001de03b807680ec01d603a807480e801ce039807280e401c6038807080e001be037806e80dc01b6036806c80d801ae035806a80d401a6034806880d0019e033806680cc0196032806480c8018e031806280c4 else (if page<5 then 0x282050009f813e027a04f009d813a027004dc09b0135026804cc0990131026004bc097012d025804ac09501290250049c09301250976049009181220242048008f811e023a047008d811a0232046008b8116036a04543b18114022604480888110021e0438086810c021604280848108020e04180828104 else 0x30005fc0bf017d02f805ec0bd017902f005dc0bb017502e805cc0b9017102e005bc0b7016d02d805ac0b5016902d0059c0b3016502c8058c0b1016102be05780ae815c02b605680ac815802ae05580aa8a5d03ce05500a981520b9e05440a8014f029c05300a5814a029205200a38146028a05100a18142))) else (if page<9 then (if page<7 then 0x38407040e001bf037c06f40de01bb037406e40dc01b7036c06cc0d901b1036006bc0d701ad035806ac0d501a90350069c0d301a50348068c0d101a10340067c0cf019d0338066c0cd01990330065c0cb01950328064c0c901910320063c0c7018d0318062c0c501890310061c0c301850308060c0c10181 else (if page<8 then 0x41208201038206040a08101018202040208000ff81fe03fa07f00fd81fa03f207e00fb81f603ea07d00f981f203e207c00f781ee0d1807980f281e403c607880f081e003be07780ee81dc03b607640ec01d603aa07500e981d203a207400e781ce039a07300e581ca101807240e401c7038c07140e201c3 else 0x49209201238246048a091012182420482090011f823e047a08f011d823a047208e011b8236046a08d01198232046208c0117822e045a08b0115822a045208a01138226044a089011182220442088010f821e043a087010d821a0432086010b8216042a0850109821204220840107820e041a0830105820a)) else (if page<10 then 0x5120a201438286050a0a10141828205020a0013f827e04fa09f013d827a04f209e013b827604ea09d0139827204e209c0137826e04da09b0135826a04d209a0133826604ca0990131826204c2098012f825e04ba097012d825a04b2096012b825604aa0950129825204a20940127824e049a0930125824a else (if page<11 then 0x5920b2016382c6058a0b1016182c205820b0015f82be057a0af015d82ba05720ae015b82b6056a0ad015982b205620ac015782ae055a0ab015582aa05520aa015382a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a50149829205220a40147828e051a0a30145828a else 0x6120c201838306060a0c10181830206020c0017f82fe05fa0bf017d82fa05f20be017b82f605ea0bd017982f205e20bc017782ee05da0bb017582ea05d20ba017382e605ca0b9017182e205c20b8016f82de05ba0b7016d82da05b20b6016b82d605aa0b5016982d205a20b4016782ce059a0b3016582ca)))) else (if page<18 then (if page<15 then (if page<13 then 0x6940d241a40347068c0d141a2034306840d041a0033f067c0cf419e033b06740ce419c0337066c0cd419a033306640cc4198032f065c0cb4195832a06520ca01938326064a0c90191832206420c8018f831e063a0c7018d831a06320c6018b8316062a0c50189831206220c40187830e061a0c30185830a else (if page<14 then 0x7160e281c48388070e0e181c2838407060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b8837006de0db81b6836c06d60da81b4836806ce0d981b2836406c40d841b0035f06bc0d741ae035b06b40d641ac035706ac0d541aa035306a40d441a8034f069c0d341a6034b else 0x7980f2c1e503c907900f1c1e303c507880f0c1e103c107800efc1df03bd07780eec1dd03b907700edc1db03b507680ecc1d903b107600ebc1d703ad07580eac1d503a901380ea01d383a6074a0e901d183a207420e801cf839e073a0e701cc8398072e0e581ca839407260e481c88390071e0e381c6838c)) else (if page<16 then 0x818102c20504090810101c20304050808100c402040108000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e107c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd else (if page<17 then 0x89a1130225844a089211202238446088a1110221844203d41104220043f087c10f421e0402087410e421c0437086c10d421a0433086410c4218042f085c10b4216042b085410a42140427084c1094212042308441084210041f083c107420d04190830105c20b04150828104c20904110820103c207040d else 0x91c1234246048b091412242440487090c121024184820902120023f847e08fa11f023d847a08f211e023b847608ea11d0239847208e211c0237846e08da11b0235846a08d211a0233846608ca1190231846208c2118022f845e08ba117022d845a08b2116022b845608aa1150229845208a21140227844e))) else (if page<21 then (if page<19 then 0x99c133426604cb0994132426404c7098c131426204c30984130426004bf097c12f425e04ba097212e025b84b6096a12d025984b2096212c025784ae095a12b0255839b095412a425404a7094c129425204a309441284250049f093c127424e049b0934126424c0497092c125424a049309241244248048f else (if page<20 then 0xa1c1434286050b0a14142428405070a0c141428205030a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135426a04d309a4134426804cf else 0xa9c15342a6054b0a9415242a405470a8c15142a205430a8415042a0053f0a7c14f429e053b0a7414e429c05370a6c14d429a05330a6414c4298052f0a5c14b4296052b0a5414a429405270a4c149429205230a441484290051f0a3c147428e051b0a34146428c05170a2c145428a05130a241444288050f)) else (if page<23 then (if page<22 then 0xb1c16342c6058b0b1416242c405870b0c16142c205830b0416042c0057f0afc15f42be057b0af415e42bc05770aec15d42ba05730ae415c42b8056f0adc15b42b6056b0ad415a42b405670acc15942b205630ac415842b0055f0abc15742ae055b0ab415642ac05570aac15542aa05530aa415442a8054f else 0xba017382e685cc0b9617282e485c80b8e17182e285c40b8617082e085c00b7e16f82de85bc0b7616e82dc85b80b6e16d82da85b40b6616c82d885b00b5e16b82d685ac0b5616a82d485a70b4c16942d205a30b4416842d0059f0b3c16742ce059b0b3416642cc05970b2c16542ca05930b2416442c8058f) else (if page<24 then 0xc26184830886100c1e1838306860c0c16182830486080c0e181830286040c06180830086000bfe17f82fe85fc0bf617e82fc85f80bee17d82fa85f40be217c02f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dd0bb8176c2ed05d90bb0175c2eb05d50ba8174c2e905d1 else 0xca6194832886500c9e1938326864c0c96192832486480c8e191832286440c86190832086400c7e18f831e863c0c7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c36186830c86180c2e185830a8614))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then 0xd281a4c34906910d201fb0347868e0d1a1a2c34506890d101a1834286840d061a083408a170d0019fc33f067d0cf819ec33d06790cf019dc33b06750ce819cc33906710ce019bc337066d0cd819ac33506690cd0199c33306650cc8198c33106610cc0197c32e865c0cb6196832c86580cae195832a8654 else (if page<27 then 0xda21b4036786ce0d9a1b3036586ca0d921b2036386c60d8a1b1036186c20d821b0035f86be0d7a1af035d86ba0d721ae035b86b60d6a1ad035986b20d621ac035786ae0d5a1ab035586aa0d521aa038006a70d4c1a9435206a30d441a84350069f0d3c1a7434e069b0d341a6421d85a80d301a5c34b0695 else 0xe281c4c38907110e201c3c387070d0e181c2c38507090e101c1c38307050e081c0c38107010dfe1bf837e86fc0df61be837c06f70dec1bd037986f20de21bc037786ee0dda1bb037586ea0dd21ba037386e60dc81b8c37106e10dc0053436f86de0dba1b7036d86da0db21b6036b86d60daa1b5036986d2)) else (if page<29 then 0xeac1d543aa07530ea41d443a8074f0e9c1d343a6074b0e941d243a407470e8c1d143a207430e841d043a0073e0e7a1cf039d873a0e721ce039b87360e6a1cd039987320e621cc0397872e0e5a1cb0395872a0e521c9c0da07260e4a1c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b0715 else (if page<30 then 0xf301e5c3cb07950f281e4c3c907910f201e3c3c7078c0f161e283c487880f0e1e183c287840f061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b287640ec41d843b0075f0ebc1d743ae075b0eb41d643ac0757 else 0xfb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c3e107c10f801efc3df07bd0f781eec3dd07b90f701edc3db07b50f681ecc3d907b10f601ebc3d707ad0f581eac3d507a90f501e9c3d307a50f481e8c3d107a10f401e7c3cf079d0f381e6c3cd0799))) else (if page<34 then (if page<32 then 0x103a207040d881a1032206040b8816102a2050409881210222040407880e101a202c4050807100c20144018802100220003ff87fe0ffa1ff03fd87fa0ff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee0fda1fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d9 else (if page<33 then 0x10ba217042d885a10b2216042b885610aa2150429885210a22140427884e109a2130425884a109221204238846108a211042188421082210041f883e107a20f041d883a107220e041b8836106a20d04198832106220c0417882e105a20b0415882a105220a04138826104a209041188221042208040f881e else 0x113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a221044188821102220043f887e10fa21f043d887a10f221e043b887610ea21d0439887210e221c0437886e10da21b0435886a10d221a0433886610ca2190431886210c2218042f885e)) else (if page<35 then 0x11bc237446e08db11b4236446c08d711ac235446a08d311a4234446808cf119c233446608cb1194232446408c7118c231446208c31184230446008bf117c22f445e08bb117422e445c08b7116c22d445a08b3116422c445808af115c22b045588aa115222a045388a6114a229045188a21142228044f889e else (if page<36 then 0x123e247848e891c1236246848c8918122e245848a891412242444488090f121c2434486090b121424244840907120c241448209031204240448008ff11fc23f447e08fb11f423e447c08f711ec23d447a08f311e423c447808ef11dc23b447608eb11d423a447408e711cc239447208e311c4238447008df else 0x12c0257c4af095d12b8256c4ad095912b0255c4ab095512a8254c4a9095112a0253c4a7094d1298252c4a509491290251c4a309451288250c4a10941128024fc49f093d127824ec49d0938126e24d849a8934126624c84988930125e24b8496892c125624a84948928124e24984928924124624884908920)))) else (if page<43 then (if page<40 then (if page<38 then 0x134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44be097b12f425e44bc097712ec25d44ba097112e025bc4b7096d12d825ac4b5096912d0259c4b3096512c8258c4b10961 else (if page<39 then 0x13c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7136c26d44da09b3136426c44d809af135c26b44d609ab135426a44d409a7134c26944d209a3 else 0x144628885108a20143e287850e8a1c1436286850c8a18142c285450a0a13142428445080a0f141c28345060a0b141428245040a07140c28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc27b44f609eb13d427a44f409e713cc27944f209e3)) else (if page<41 then 0x14d0299c5330a6514c8298c5310a6114c0297c52f0a5b14b4296452c0a5714ac295452a0a5314a429445280a4f149c29345260a4b149229205238a46148a29105218a421482290051f8a3d147828ec51d0a39147028d851a8a34146628c85188a30145e28b85168a2c145628a85148a28144e28985128a24 else (if page<42 then 0x154e2a985528aa415462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a90151e2a385468a8c15162a285448a88150e2a185428a8415062a085408a8014fe29f853e8a7c0dea29ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac5350a69 else 0x15ce2b985728ae415c62b885708ae015be2b7856e8adc15b62b6856c8ad815ae2b5856a8ad415a62b485688ad0159e2b385668acc15962b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8))) else (if page<46 then (if page<44 then 0x16502c9c5930b2516482c8c5910b210bde2c8058f8b1e163a2c7058d8b1916302c5c58b0b1516282c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc57f0afd15f82bec57d0af815ee2bd857a8af415e62bc85788af015de2bb85768aec15d62ba85748ae8 else (if page<45 then 0x16d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d3c5a70b4d16982d2c5a50b4916902d1c5a30b4516882d0c5a10b4116802cfc59f0b3d16782cec59d0b3916702cdc59b0b3516682ccc5990b3116602cbc5970b2d16582cac5950b29 else 0x17522ea05d38ba6174a2e905d18ba217422e805cf8b9e173a2e705cd8b9a17322e605cb8b96172a2e505c98b9217202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b69)) else (if page<48 then (if page<47 then 0x17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ef45de0bbb17742ee45dc0bb7176a2ed05d98bb217622ec05d78bae175a2eb05d58baa else 0x185630a86148c28184e30986128c24184630886108c20183e307460e0c1b1834306460c0c17182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb) else (if page<49 then 0x115a319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b09390f1a315451b8c5418a631486288c50189e07686270c4d1898312c6250c49189028f86238c46188a310c6210c41188030fc61f0c3d187830ec61d0c39187030dc61b0c35186830cc6190c31185e30b86168c2c else 0x194432846500c9f193c32743940c9c1936326864c8c98192e325864a8c94192632486488c90191e32386468c8c191632286448c88190e1c9057c8c8612e432146420c83190432046400c7f18fc31f463e0c7b18f431e463c0c7718ec31d463a0c7318e431c46380c6f18dc31b46360c6b18d431a46340973)))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then 0x19c433846700cdf19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346660ccb199433246638cc6198a33106618cc21982330065f8cbe197a32f065d8cba1972297065c0cb7196c32d465a0cb3196432c46580caf195c32b46560cab195432a46540ca7194c32946520ca3 else (if page<52 then 0x1a4434846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a0d131a2434446880d0f1a1c34346860d0b1a1434246840d071a0c34146820d031a0434046800cff19fc33f467e0cfb19f433e467c0cf719ec33d467a0cf319e433c46780cef19dc33b46760ceb19d433a46740ce719cc33946720ce3 else 0x1aca35906b18d621ac235806af8d5e1aba35706ad8d5a1ab235606ab8d561aaa35506a98d521aa235406a78d4e1a9a35306a58d4a1a9235206a38d461a8a35106a18d421a82350069f8d3e1a7a34f069d0d391a7034dc69b0d351a6834cc6990d311a6034bc6970d2d1a5634a86940d271a4c34946920d23)) else (if page<54 then 0x1b4e36986d28da41b4636886d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d8f1b1c36346c60d8b1b1436246c40d871b0c36146c20d831b0436046c00d7f1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d731ae435c46b80d6e1ada35b06b58d6a1ad235a06b38d66 else (if page<55 then 0x1bd437a46f40de71bcc37946f20de21bc0377c6ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc01b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da8 else 0x1c5638a87148e281c4e38987128e241c4638887108e201c3e387870e8e1c1c36386870c8e181c2e385870a8e141c2638487088e101c1e38387068e0c1c1638287048e081c0e38187028e041c0438047000dff1bfc37f46fe0dfb1bf437e46fc0df71bec37d46fa0df31be437c46f80def1bdc37b46f60deb))) else (if page<59 then (if page<57 then 0x1cd439a47340e671ccc39947320e631cc439847300e5f1cbc397472e0e5b1cb4396472c0e570cbc0e6807b0e541ca639487288e501c9e39387268e4c1c9639287248e481c8e39187228e441c8639087208e401c7e38f871e8e3c1c7638e871c8e381c6e38d871a8e341c6638c87188e301c5e38b87168e2c else (if page<58 then 0x1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e931d243a447480e8f1d1c3a347460e8b1d143a247440e871d0c3a147420e831d043a047400e7f1cfc39f473e0e7b1cf439e473c0e771cec39d473a0e731ce439c47380e6f1cdc39b47360e6b else 0x83607b47760eeb1dd23ba07730ee41dc43b847700edf1dbc3b7476e0edb1db43b6476c0ed71dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb1d943b247640ec71d8c3b147620ec31d843b047600ebf1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d643ac47580eaf1d5c3ab47560eab)) else (if page<60 then 0x1e683ccc7990f311e603cbc7970f2d1e563ca87948f281e4e3c987928f241e463c887908f201e3e3c7878e0f1a1e323c6078b8f161e2a3c507898f121e223c407878f0e1e1a3c307858f0a1e123c207838f061e0a3c107818f021e023c0077f8efe1dfa07a00088efc1df63be800b0ef61de800687788ef0 else (if page<61 then 0x1ee83dcc7b90f711ee03dbc7b70f6d1ed83dac7b50f691ed03d9c7b30f651ec83d8c7b10f611ec03d7c7af0f5d1eb83d6c7ad0f591eb03d5c7ab0f551ea83d4c7a90f511ea03d3c7a70f4d1e983d2c7a50f491e903d1c7a30f451e883d0c7a10f411e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f35 else 0x1f683ecc7d90fb11f603ebc7d70fad1f583eac7d50fa91f503e9c7d30fa51f483e8c7d10fa11f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f911f203e3c7c70f8d1f183e2c7c50f891f103e1c7c30f851f083e0c7c10f811f003dfc7bf0f7d1ef83dec7bd0f791ef03ddc7bb0f75)))) else (if page<68 then (if page<65 then (if page<63 then 0x1fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe81fce3f987f28fe41fc63f887f08fe01fbc3f747ee0fdb1fb43f647ec0fd71fac3f547ea0fd31fa43f447e80fcf1f9c3f347e60fcb1f943f247e40fc71f8c3f147e20fc306c63f0837c8fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb5 else (if page<64 then 0x206440c4818102f205c40b4816102b205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1017202c405480a101320244044808073f201e4038806900c201640288049008200e401880290042006400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff4 else 0x20e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f0658417882e905c20b6416882c905820ae415882a105320a44144828104f209c4134826104b209441248241047208c4114822104320844104820103f207c40f481e103b207440e481c1037206c40d481a1033)) else (if page<66 then 0x215e02a885710ad215642a885490a8214e429885290a403ae428c85101ec2142428084f909d2138426c84d10992130425c84b10952128424c84910912120423c847108d2118422c84510892110421c84310852108420c8411081210041fc83f107d20f841ec83d01eb20f241e083b907620ea04e483a1073 else (if page<67 then 0x21de43b887690ec21d643a887490e821ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c885890b0 else 0x225e44b8896912c225644a88949128224c4494892112322444484890111f223c447488e111b2234446488c1117222c445488a111322244444888110f221c4434886110b221444248841107220c441488211032204440488010ff21fc43f487e10fb21f443e487c10f721ec43d487a06e521e643c887890f0))) else (if page<71 then (if page<69 then 0x22de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130 else (if page<70 then 0x235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0233e46788ce919c233646688cc9198232e46588ca9194232646488c89190231e46388c6918c231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b89170 else 0x23dc47b48f611eb23d447a48f411e723cc47948f211e323c447848f011df23bc47748ee11db23b447648ec11d723ac475440411d423a647488e891d0239e47388e691cc239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c88d891b0)) else (if page<73 then (if page<72 then 0x245e48b8916922c245648a89149228244e48989129224244648889109220243e487890e921c02c0486c90c9218242e485490a121324244844908120f241c4834906120b241448249041207240c481490212032404480490011ff23fc47f48fe11fb23f447e48fc11f723ec47d48fa11f323e447c48f811ef else 0x24de49b8936926c24d649a8934926824ce4998932926424c64988930926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c249649289249248248e49189229244248649089209240247e48f891e923c247648e891c9238246e48d891a9234246648c89189230) else (if page<74 then 0x255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0253e4a7894e929c25364a6894c9298252e4a5894a929425264a489489290251e4a38946928c25164a289449288250e4a18942928425064a08940928024fe49f893e927c24f649e893c927824ee49d893a927424e649c89389270 else 0x25dc4bb497612eb25d44ba497412e725cc4b9497212e325c44b8497012df25bc4b7496e12db25b44b6496c12d725ac4b5496a12d325a44b4496812cf259c4b3496612cb25944b2496412c7258c4b1496212c325844b0496012bf0be64af895e92bc25764ae895c92b8256e4ad895a92b425664ac895892b0))))) else (if page<88 then (if page<81 then (if page<78 then (if page<76 then 0x265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f263c4c7498e131b26344c6498c1317262c4c5498a131326244c44988130f261c4c34986130b26144c249841307260c4c14982130326044c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd497a12f325e44bc497812ef else (if page<77 then 0x26dc4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f else 0x275e4eb89d693ac27564ea49d413a7274c4e949d213a327444e849d0139f273c4e749ce139b27344e649cc1397272c4e549ca139327244e449c8138f271c4e349c6138b27144e249c41387270c4e149c2138327044e049c0137f26fc4df49be137b26f44de49bc137726ec4dd49ba137326e44dc49b8136f)) else (if page<79 then 0x27da4fb09f585f227d44fa49f4041c27ce4f989f293e427c64f889f093e027be4f789ee93dc27b64f689ec93d827ae4f589ea93d427a64f489e893d0279e4f389e693cc27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b427664ec89d893b0 else (if page<80 then 0x285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428262c68a0914112820503ca07140d2818502ca05140928102ed8a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee else 0x28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c))) else (if page<84 then (if page<82 then 0x295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c else (if page<83 then 0x29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac else 0x2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec)) else (if page<86 then (if page<85 then 0x2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c else 0x2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c) else (if page<87 then 0x2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac else 0x2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec)))) else (if page<94 then (if page<91 then (if page<89 then 0x2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c else (if page<90 then 0x2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b0d0e5a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c else 0x2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab)) else (if page<92 then 0x2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb else (if page<93 then 0x2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b else 0x2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b))) else (if page<97 then (if page<95 then 0x2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab else (if page<96 then 0x305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb else 0x30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b30946124c241847308c6114c22184330846104c20183f307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b)) else (if page<99 then (if page<98 then 0x315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b else 0x31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab) else (if page<100 then 0x325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb else 0x195832ae6558caa995332a46544ca8194f329c6534ca6194b32946524ca41947328c6514ca2194332846504ca0193f327c64f4c9e193b327464e4c9c1937326c64d4c9a1933326464c4c98192f325c64b4c96192b))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 45, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6445) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6489, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank51319) j)) : ∀ i<6445, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
