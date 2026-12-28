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
    let pair : Nat × Nat := if page<101 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2f8502bb01c1061910060402e933b40c022c300f0a07020e0b041c0f11030d0f060332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0603378a010703bc042510030906025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f090102110803110e050c140b0d070302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050131ba1f200908703c070104b43284380c022806016e0c020424050103ad010503a938040321050130a303b357201d050101802d13031d181c070133d001801a030102e9019e2e31e1180809372024190b010c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,524) else (if page<2 then (0x1c0200f10030c06025b019d329b7c11180603019f2138030501c020180708070507013c0102039d300c03240502328c08670303202002021c0102300103101002020c0102380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020d0210010e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12040735b90210010707060301e007090b040401bd01d70713040501d709110a0441060201d7190b04033e060203d92fcc018d305001840c1108052d329c018d3001cf050a12010e11300c0236d703240428250602348467104039050432c302eb7c070e03102f080301c11e11010e050304872f8603b240280504049d2ebc03ee100f071a0719090433df01f808110721060201c030020501af30110f031e060230a102bb01801f10410603318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a40201018090201a50a2608020208070c0903070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d03150702019f182028040301c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090204872f8503b3231d1430070303c4041c190c050230e002cb20510f07290703018732ff38019f09110e082109042f8501eb04400c307f0901030420100f0903051100,559) else (0x1c0201c03040301e11c020432d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605031801870e3304042eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301c11621030401c11f180304018631fe0808041438024e480d0a04050f210807120301e118060303338d03d83803190104070335ea44030e0e350c0308090231881f1c0445572907080201872d02a52d32a8045c35080303c0042510040331863b040801991c0c070301c01b210309050301c11f180705030c070101b430a303a33d0a04053f090b0a012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0101e02f32a5570801910843080201e01008073c0502380102202002021801023001031010020208010233e5091728030185060331c604170918070f79080333e50642030e7706033c01031c01030c01032f8502b301e11e080408070103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b08320807150305070901060101318a018008391f1816070202a101a916320107100313090201b7180828040332c4018040270721060333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c0390610040301c12e09070f05050700,554))) else (if page<4 then (0x30b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050233d1010632fc0180610a054b060230871b028301804e12100146090201e10a0c083c050233fe07020e040501a708020707020f070334b30186020635b20712010e050301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050233fb300801c7040301af08093f040301e333c620205009112e080301cf210b0420050301c0270a0e040332c701af0f030534ab0186020635aa07083a040401af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d08030418060201bd330f0315050236ff010806190504019d5b30e672020c2f180f0a100b0333b62f091728034620080502bb01af14030602bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af1120011005033190018040150a040528080501c1061910010e060232d05c643e0d050234d6614e0303019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c41030401c01b21030c0c050700,572) else (if page<5 then (0x60a18191705022f8502b301b709040434e240150a04052f070336d7071110012e06032d33fb01b73018050333ac097603020211070301c0011f010e05032d35ae45030436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a03028f33fc61130830060336ef1001070729060301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb0188210704019f22020501b70a200304018e1130030533b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18040436e3380505120106070204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c090335ea470e0e350b04070237820c2c0202050236ff20180303011407012f9002f8041f14240f1a130901048732d0150a090b2d09080201b55b01f72f8502eb018146070335e770150a07040531030402120c012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150f050c00,581) else (0x1ef010801bd2001b608120807120e090230a402f1017930050302a301af30030401da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050401c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301c01f19030430fc0190085808070321080101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c0c09030536da1104031c2506020c038408020b02151e13090236da28020636fa081904060e060230e0038c01020c091b130a0c1f0b012d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f181906034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a0701029a4d0231610b17070336de1809030c2c060201bb140c240402038c0441060e07060236da250335040336e3130903140504601f03060b0c21070332a55940241b091803180901039538040612030315080104872eea1c03a90188050231b8019f181804030189018734c80206061711080332d458680f04033001cf12120c30060201e0130c032d05022008781f2805022e2d33af01803e061427080201f92f8503ea0921050301c10e12030301e302a42f8502d80192200a070333c6112f0a0707031e08100609081b0204011e14051400,598)))) else (if page<9 then (if page<7 then (0x1010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20083d1b060231865b200838061a0702318a0180083817050232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e9404128060232a4200180410f0f050c08022fac6401a8183f18110e321808330c0131b87a060859050201f92f8503b3372a050201b43293441b1205022f33e21a10191106025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f04042f853f02fc26090504030c0903041806032d33a4028408384f010207180a04030c0903150706032d33b12801c80f09100b04190a02319360206711050231f32070082b050101805b150c030917070236da301d0328050103ad30ce3017100801a0070230a502f16011013e060232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c2006021f01402830050332f003a64107142406032f8502b30180030531b87a064017050301b72808180402348512080711050331b80180400116090f07022e33e77606041706042d33f901af05080410010e120e24050d00,607) else (if page<8 then (0x1c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101bd4101180402019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060101b1020e020d053c07020291022e020805051c080230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c1304032ef1029544201807030c0d1c0a0235a90838510f5c060132fc01805b060a0557070102b343020402db1b3d41040201b632fc2040180f13070202f63d380952050101b42d5a2f338c08403d06510a0102ba33bd1453245006012e2d30fc03b33806064f080133d1610f0c4b050133a31812025a18040849090136da150318040236e31309030805020708030603150307025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d022d34aa04018301072107022d34b2042054111f070235a60b010705050336da0c09031c050235a9083860040331924f10150338060333a34c030c1018060232fc0180610a05130602028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d33f25a1c09060333d1220278040f060232fc0180610a0c050336de1d020536e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432140050700,625) else (0x180802021e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d06010180311106080a0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020a03040506071110050306013b1630140101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c020020401cf111e0111060600,403))) else (if page<10 then (0x1b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b02019f28082104042d31fd018e11411e010925410a055b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e08320107071f080201c0011f18040401c02117070403018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05021001e10707090712070130010220200202100102380810070400,529) else (if page<11 then (0x35ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e09035b34ab0801c0040433df01dd020601a7080623040501af300811040401c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c142106022eea1b02bb166a1f4110080235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a8100a0e050332d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0404019f111001200e10070204872f8503cb3f1110060332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e051306055a03d50807050407050c080a00,574) else (0x40020e030136cc4d031c0207060236cc4d1f0203040d07010838020262010320180202300103101002023001031008080301400103200206030120100f077d050240010320040202020204030131b108473f0402201f0202300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060232d301a70821080711070230fe03d20f3a040330df039b2908110503019d31a9724e2e0a060330fe03d20f3204042d31d602a301c0040530a402a301be0230050402a301c0012f0805032d3294038d0742050401c03001070721060101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae297738040433ae29018827040401b70a2618051c080700,471))))) else (if page<18 then (if page<15 then (if page<13 then (0x20100f060401040101020b020003860d010202033030080131f3120e3e3a260601039f290204032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c0222203005040385012120040c0603300403050222060101c0011e020f0f060201b7091f080a0e0602039b2907090805020187339f380186210811070336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050401c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0101e0130507052b060233ef0f071208071917080230a403e102380710060201c0012e030432f004b7020536ef380709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060133ef0f07120f191f070201f00807030213060235901d04387f070218080336ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d42030210100202180103080840030120023e03013808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810090400,471) else (if page<14 then (0x34b875018b030536da0106038f0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c0309050202fd31d37e03040809111d110203180d01542b030608030904140901348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049201010180010160010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc0309090b0500,449) else (0x39e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e0301400808030131c6011a03061906030f760a02043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e0701027e6010020d0603018060100c03050302bd60120306028e01801f020a020109080232d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c1409180c0700,439))) else (if page<16 then (0x30a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070118200180470e0a0910080735aa040d01850a0907091709090602070e0131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a0130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a3300e0109180e0700,421) else (if page<17 then (0x201914d030a1202040809012eac03b337400907060101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f050231d3250b151b04050a7a090131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb0196193128017709012eef03aa081376050101e1715b30f7020c090e020f5e5b0c012eef02ea404604022eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060132f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e0302019e329f09681805023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b070135ea23160e0e0e0d280f090a012eef02ea40018904022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b6e08100600,572) else (0x1f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090230861b02d801823018060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030132bd61020c09085a061f0504380c0232bb7010124e1f09013709022f8501eb0180601f0903062f090233946d13601f03150703018060071805132907022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050402a13220071701153a20100a0233fe070920040433fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030101c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e05022f8502bb019f241d17060233af01034001032008020202060202040408110400,486)))) else (if page<21 then (if page<19 then (0x33a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b09022f8502a26977110f10070201e32d34c7071148060360019b042216210603328f201030061d020517070a024028170505180605080101be1d021c010207070201c02018070302140700368f01010180010131bd1b02db770e050204872f8503cb0f065a060131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f070310100202339d01020c09100f0d2313250d03400e0120010310023e03012001031004020202023c03011b03cc021c10053b070132c601802f0e2205025b01f730f00180600102250f09021b03d12903032001031008020202060202040438030101ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f020333980104329118370303019d2f8603ad022b400602339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920110600,488) else (if page<20 then (0x36f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060132d42501b221070502018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e0101100101380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b0133ef0140410311270702038c0441060e07060236fc1d0309120309140800,433) else (0x329f010631dc037a0201031807000180010103f0010201b201cf2907111160070101f82eea1b01fd66011e0316071809011c0e461001200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901a042018036071809011f01210d014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280901050108090232f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10160800,448))) else (if page<23 then (if page<22 then (0x1c021180204050101b90720190602060101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f043030230a3038a02022505022eef03902303022eef02ea20200905022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f070133d6126e0301121b53030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0180711040201e01f020501f80703020c30060101d8081f060a2006022eea01ce7c4450012c1a29090133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a307700502019d329118106705022eac03a31027040303a310081f40050210081f3010050230a303a211081f310f1908012f85028b43250b370e083f0306080c0230fa5f202009050630b765202003183f0a07180a01018a31d502d2380199050230a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a040340090773040301c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d020103180c00,538) else (0x40c30030130a17201e8093f2246070201ff061220040234c2087803030851271f040234b3770f131628060132be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f0402400102082002010232cf01807807110e2208022f8602b2018040010e111f080134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a64838060301b70a020401b709011618050210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f850104432eac048a03032eef03bb4f030320200202201808030102e930a30382420f0d0e0507310a0201c1010501c0010e08210502338c03f301160404318a018d330f080a17070202be2e32cb437a160602019d5a2eac028b01c03f06042f85028b01c0013e111007022f8602a3101c018b1d2b090709016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f230402338c46038c0e0a07061521050a01358f022e200a1a06020180403f111305024001032004020233b101b70426170304190800,518)) else (if page<24 then (0x4331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c020434d43503091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb04110748050101950e4403015a33d7790807090741080134af1301870302028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e030333e767020432f5304f1f040335bf010434e8010433a567070140050120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d84318081f190f0802020e30190400,409) else (0x2f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f030501806f10060338060230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f10011b0700,418)))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then (0x1c03f020501fe0105040810060134ae03100f0401039023084f20031e07000180010101b432d21c01020c0910090234111d0a440f012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b040304390601200103040838030120010304100202020e0202080830030101e30186308702ff103f030e08070e222c0d014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c0902038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db018003012ef102d92018077d06012ef102d50438070503308601e0220304308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e101c0600,484) else (if page<27 then (0x19d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e09070132f003e70721171109070801308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d231f080135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f0303202002030132bd6f110f044d1f093809020180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd28077305012f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060133fc610a043f0501610a04033c050101e01e01050438060101e01f020501fe0105040830060133ac067d1f1e0500,519) else (0x180601f03060b06020180601f060b01022d080101b543319742021c1f1108032d33e9601f030e07290801018901b532ac4808304e31080232ac01804708302106010180400b34031e0601019d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f060202bf019c31d43c4f3009070232ac01804708350503432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070101f82fcb02f402081c0a2a080234eb3f0808317f0603018041023c040334881b023c5f200a0702018040013e040433b301ff212136103007040180411e20050517070135f7630c10061d030a11090103f031bf3c4749050232e102c90801884105025a33a23c2522050330e60180063d0419060235af3c4738110502019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f3009050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030601c31c20030605030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f050401c1023c030433cd450f0a1312380a080335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f200800,592))) else (if page<29 then (0x2eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040232b80908460402404002022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b3020402043703032eef03bb020432880105020c0204328c082f0303202020030102b1261909080503019d309101c03f07030770080234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c020208081003011338107007210600348a1f206e4b050102860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070132e601800f0838111f0901370a012f85028b01c00f060208103109010180601f03020c060201eb01e01f060b050203d92f8502b21b021c601f0909030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f09010707020180601f03090530200800,434) else (if page<30 then (0x3a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020501b70a300707050235aa1237010605060101c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080102d0182a067805012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f060102f310020d0207086d08016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f043030333ae2802032eef0390230303028f31c1180b2d113707022f850104712dfe03bb03032eef03900204038b052b0303328a01042eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11806052d1111273f0c010180023e03010180010320043c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b35720210500,455) else (0x240020106020601051c2107012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a0818080706020b01030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601373e02493e0504018040380601050c070132c401804027110a060101c0032d0807032607000180010150010108010204400201202002011801011401010e010132936e0c090401400102380802013c010238080202040402014002022504002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a40804032120240700,359)))) else (if page<34 then (if page<32 then (0x329007090917050231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717120602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030130a302da4046040232a93d02022e338f2026430501329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080130a302da4071040232911868030201b430a103950d0c045907022e70329f205118060131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030233b209710303370920510612060107051c170a1707080a500f0b0133ad0704057b050230c702b30130070a7a070233b80104329b0e7203023384101a2512510e070131fe01c828010e090315160a080b0132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002011001020840270300,500) else (if page<33 then (0x4001020810020133cb04086a061018200f090130ce018f100216093107022d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030334ab010433de4f070908050130e203e7070841050230a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030133d9018a2e0b040240010310040429040035b1102001a1040130a102da400302018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010230a302da30100905027132a3020430a3039d020433b4010532970c02040180050101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020333ad070920040231e03709091769280700,453) else (0x2e2ff503957c0408022c0800018001012e2d34b103035c018733d70187040202be32f408285f050235b2721d030235d3010334b3771003022d35b0020331d90187020334dd01820203080802022e3584080186040333a75e020334d001045c018734ce030433f601045d34b1020533d701050377020401b633a54f0f040334b3010533cf087e030435aa0708030334d8010433fe010435b20187020435b1010534a901860107040301e334ce09030433a10291305602060140080110010308023e030110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207073107012d31d701d201f90621060234af020c640707020612090235a3070708040e2f0701039a4812030235a3070f12012e060135e301032d35b8020310010308010301e334dd020434850104358c010533d70186020435b1010503970801200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f182004022d33a901f807051c1718290900,419))) else (if page<35 then (0x32d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818020231d50478081205142008011b01d12c047c5010010f040a0109190e01400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5108022c0a00,413) else (if page<36 then (0x35aa08187022050301f0030c031f021d070101f00f062204022ef102a138080f0918070f0326180c0231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f040201ff030607110f060202e833f60810180811070132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0101f730e1019f0838110f092e090231c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f05040180430c300404048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad023c7f04034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a2006022f0800339001802e0300,544) else (0x2eac02f06a03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac350505174817100801038b18181f310f0601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030232933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100031f3120e78040101f00f030204380601019c31900180471831060132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04025b2d33f82b027c0f07042d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f090712060235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f030535ab027c020d09060435a3010d01070218070301f00f090315031d300800,497))))) else (if page<43 then (if page<40 then (if page<38 then (0x4001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010333ae01042eac038b183704022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da3010310600,406) else (if page<39 then (0x1c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f51506010f060231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f06016b01f50a0e03010f0c54090102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b06022f5801a60f08200a07070901180c0201c03b03011c050301c03f1105020414070201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703670e01af11300106080e130a03019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0133b8010371329b4b350401018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490b0a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b0132c304082f3e02090701712fb2019501f5030c0c105c04360b000180010142330200,630) else (0x199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080234a50185180a1605023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a0601370b0004b1010133b601023388010232cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c7007016701c03e01060b010a65090132f91b1e0a071063360800,503))) else (if page<41 then (0x1010600301348d402056040233a538020332fc5110030332fc5a0706540501029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030101fe01060e34050134b30f0840040434b3171030191633070132f102047818050235ad020183030335aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070135aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b072106022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d070101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f12170a370900,533) else (if page<42 then (0x1f80703021c050235a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0404018831bd1b02ce2c083818080702100c0234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e0220080131b80180080633050201e332cf01807b04080713080235aa20204811050301f807050c040335802d0183030501fb04080911050201f9020421040334a240480f12050318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060233ef070f10040301885b32cf7a02047807110e110b02019d07030c12050301ff03110d0f05022e348401800870100612010e110b0101ff03020c0720060201fb041111160906015b33ae22132d37280703010605060709061a06090132ae0198070819152f043809002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c60370400,539) else (0x2eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a0101fe011110031a0607016a02140504013c01023e0204030101fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050101b432ca02022013060133ac01043381067a030232fb40710302019d309101c0490710055b080231e03709180851063a08000180010171329b0e2f040202f033101f4005013c010108100202020e30030108200202021e20030101fc030c1014140601329b0e67030202f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060101f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f482120380800,481)))) else (if page<46 then (if page<44 then (0x32e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c02020818200301140a02021e050130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050101ff090b0a23050135aa0838470404018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff0504081020060132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d070106080a09061a060101fe0111150219060101fe01090510050301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e0101820501018001015a32910410400501380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070101fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a303ad02613b0500,483) else (if page<45 then (0x30c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f851a02b13f09270602019d3091180e01b20e110807110a032e338f0818040230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae1810085005015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf019001cf290711090201e80306081007030e4809012f30a25d3004018c3f090817080a0c021f031d0a07100111070902019d31d1180e200a07091809031f05020a0f070a10010e090b0302cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012b01012ed44302b348282021070133d01107060317071a02033b0b0233c93f111003043907020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c10200601039a0206010508040408040a020565021440050001803f0200,625) else (0x1ff0c0c0a040201ff110704061a06012e33fb08100659110610090234d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101ff05030911050201a00f02070a050234b3010601e332cf018602770f120116090103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c06012d32ab335301ff0513095710250b0c0133d851019304180502019e32a929061f050333cd7c070718050333ef070f1004032c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a050301ff0503190f050203d930d90180030531a831080199040301f90611110e08060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411101703020c07024302a40304053306042f852702b3102009060301020b0109180f0306090301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108151b07021860400b00,542))) else (if page<48 then (if page<47 then (0x100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a9372907070927490801140d021518101246080101b534a50477040201e333cf086f4005015b34b60864023e060135b2185f04040202023c030132e1038b3e08040202060202040438030131d240330233050134a50477030333d0180605150a36070335b2050c101d030c110713100b02020e0202040c0202080802025b2d33e0450183030507022d35aa0302033006012f33ff0184067203030e08022f33ff018a7503010d2b080135af01830e2a040135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b410700,424) else (0x32f91b2103031b10113f040235b70a4031040232f91b322e0402338c080204339301402130050102db16014021062a07015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b072807091906013393014039090f060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800103200103100404030110100202100e0202180103080802022d328402a7080642570703180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c0411050131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d10110602101004450400,387)) else (if page<49 then (0x2e9308702ff103f050c08070e0a0301f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060131f60187090a0601112d030e08070509130f0202bd32f001850e0a090f070101f801061111050232fa0180630a040301f80712060a050220010308020e03013680361c0d04012001030804020201f830f06f2051150a09030c0a011b02cc02018c04031b02d1018903031b03cc020c200502081802021b02d1019903031b03cc021c04031001035a31de01c020172e0a100802100103080808030134b3770e1b070501200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f480800,443) else (0x1ad100f04433a060132ad181b03cd02300601181b03d1030218038666030230b71b02ea10572e060130e21b02fa4026050232ee030c09100b04131d111d1f0c0132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b0400018001015a32a25b200264060232c6374038040330a302a3018f10100503018631f678030c091009022e061108070e22100103d931e101870302019d31d9503f04025b01b333c6221d050235d301032d35a8020331e17710030235db01032d35b0020334dd0182020334bd02730303368237020308010301e33398360108050201e333d70186030333f60f020333cf06027e040435aa010533d50277030532fd284f0708050333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030134a2200180030203db31d401910a18490600,432))))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then (0x4400202083840030101e0100b04033e3b070101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d09015b34e60407090501200103040808030131d501e0100f410116200802600103041c020210100202700103100c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090c0303017d080102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f0801030c0910080305181302024d0c0101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201f1030c15080403050c300a022d34a30f05100f03011909035b33c7030c090c0606030c1124400d0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330903090c0309020a0304051407180a0d023201ae0b070d031009160a02083b4c0e00,520) else (if page<52 then (0x20010310010302087803012001030240020201bd23100e0140060101c801f90e01090601090807380b0101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b09350340080101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e030120010310010304087803012001031040404d0400,415) else (0x39801050394010503910105038d0105038804031110050134ef01022e2d30fc03a3103e060701359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0233f403041807020b1102030a1023240e0201e134e40f0302329401e01f0908032d013f0a0a0235c601035b34ed020303a6010403a30104039e0104039b01040397010403930104180402621805030804020a040333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030333cd025b0303100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c4f0400,378))) else (if page<54 then (0x2d5b34a22068040b12080101f807030e10050101ff03050907090601442eab01eb01804808100f1003060b012f2ec1047c040232f3710b071d0458070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d10410401411f02022eef02b33d43081722070106022003011c0101411f0f130401080103021010030118074137040201fe0105010b0d0a07011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050134cc1c040756050001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f30201800301038d04030c15050104030b010312540700,398) else (if page<55 then (0x18001032001032eea1b03cc051902025d080035af7c06030301fc03030e10050132df1a02d92018072e07021d7c150f040135af01042101041d01910a055c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104012eef02ea40103605017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c020121050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c9107821580600,375) else (0x1e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a011f0302043807030e280901071107090305071118190a021f0908010e0a181808021a02b10612070302040f20100b035b33ca2304120c180712090201a001901f090f19100f0a09021f050c010e0a170111070a0231d01f0504082709070f030a025b319702c80e1138090127090134c20103135a26030135ab0d12090803111c241c0a0130fc02d31868040233950161030201885b33ed01035e060235c109373118050134c2010333e76d020234f0066703025a13130301319902be1811380a17070232eb0e3249040301ff0302040810060135a90f314908050333de09680602060a0701045a1c030435ca6e080402046007000180010102041c030104041803010210020208081003016020025f040001fe0105040810060135ad01880b0d5e05000180010104021e0301040802020206180301181b02d1018d040204100202020e1003017a1b0e0301602002022d01f931e1280305090b0803041c0403011c03eb025d0400,526)))) else (if page<59 then (if page<57 then (0x2060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012201bd2302040811142a09012d018834a5047720060102021c030135ab027b080402020602020404180301280102020e0202040c0202080810030102bd32f10d080f6e06022c5a32d21c030c091f30042a0b02086f16030230e101a84f08060a060108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c24080201e31c0903050f06031404060b0708210702030319090305141c080206070a070504081818090202cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a053b600c00,476) else (if page<58 then (0xc010133d90180020234a90878080905010801020e020803010401010e010208080202060267030001e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c0301200878610400,350) else (0x3020c0e02010e0f21090332ef0204030505040c1e1f06121c0d0136a4010233e81b02011001010840310d040108010131fe01c82f0806050135c17108050401040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231e82020030331d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd0203018934b102032d358b0204018934af0204018833d502018004023591010435b110400303359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a07000180010101e32b33a408285f0601019d31d93003032e01e033ac28203f06012e01e033bb10291728070132fa2b4f0302019e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b57030201e32b33a4304f05030808080301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf0187030334ab0186020435aa070107016906006f2ee50202592ee3018068040001b733d4018c030101800101060210670400,423))) else (if page<60 then (0x2f33f1026104012ed803914603010801010401010273020001e134d50201358d01022d358b0180030101b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030135ab027b030332ad18039a4b080502020602020404087104005b34df02025b010334b301025b34b1020201e333d7018003015b34aa020301e333ce107904015b34ba71030232eb0e122049080601018934b17e030233d70a0272040233ce09074037050231ff01d808100305074101150a0233cf0878030301b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04003694010135e301013481010132d0010132f30191020135b2018e020134a704018d0301018801017601015601017132a3020333b40c0241040102bd33864f2e040102bc2e31d0784705037131e04020266b0600,411) else (if page<61 then (0x202027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050103852d133f040102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e333ce18070161060101e333e60701035e060130fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e0802319702b0260202021c070234a3030309190b110440090134a60a031817090c3408012d34ba0203018934af094031050133c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d080234b1180a070f0a07180a0f780b00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e0261730400,465) else (0x2b41c251f17050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c02027b0400,465))))) else (if page<68 then (if page<65 then (if page<63 then (0x2d92107071005035b32af019f1f3a050402ac07180238050401c0013703042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca0418070202021a1a090502d7021e0218050211080220010707050b050c08022d2f2d31ff01d709100f080430891b1b02b6120709040b380a032eea1b516a018f1030111f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f090810060401c00f120f0f050302ca4603071001030b0803308d02d70a2004060287010901ff010901e70109018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f38070504180805090902580801d8080305080304082c0d0c030a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e122108060602028901087901c02e030707050c0e021e0208071f0a0302c9102f09070f0603018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d0226040101c0300807040201c038060121050102cb26190908101a01860800,535) else (if page<64 then (0x1b60a2e02080718070307090f1907090f07080222070818090f030403090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e70205020902040803550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f010a019907070a100f11300802010e09010f08071908035b34a1030903090c0c07050a0a280d02319902be1802080720070331f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c00206018801b60a3004050199072120040531c40108019d30a901c02e020807070301f10703042105020804030d090204251c09020a3505050707090117090202c910111e040402c9010702bd01071001b010210e10110101870900,492) else (0x141104080703090703019f241d0305043401ac0c0404071908051507080c11100604018d01d6030709070307031902b1201f2101020c08022d02e303180404038907030e0a030b070201b60d040f0a1006040e0a07050a0a0709050a0a0201b709013e0403510291100f30050301af121f030431d0281703070717070302ac210137040402b7071107020f29070402d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca201f22040402ca3f070307110604100f3803051220060106050301d70a1a030408019f102021050502ca3f0a170304060302d90804200c04060402ca460307110505019401c0042c010303070302b423020b131a050208031a1f05010805021001d010080a0706032e070a0203890203051703040305090201ac102908100705030a090138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041c140c0309040f070302d90830070805030c140c100309030505090104010131e801e10f2116020f0703019f29110804042d31f202b8030e2a060107071f0b0202c9100f11080710070333c907210f110117070f09027901e702080e18070301870900,530))) else (if page<66 then (0x602100301029e091e01083906024201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f01090602060204110404050304030e1f06030804240804030f070107070a1f121e06030185019f07183a0504019f2237030407111335040401b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090102be0117020f050302be010a03031506040401ec0405030338070201e019060533050207050309010f020d191f0a0202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c0013703042f8502d911180405081c0c1907050301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030407073103070e060401913f0a030604060707090f060201c31a020501bd0a160a18050301af1120070a050301c0200717010e0602028809100f19130603019f1034100c0a01870700,526) else (if page<67 then (0x110c070804300602019f180c142805022d32fb01c038040402c9070829040432a101df19030432a101c03008040401c031020501cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030301c0010e29040302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd3102050f3003070e050402c938020502b3013903061001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040302ca0f111f180a060301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e021001870400,421) else (0x1b531d101ff110718060401f709190f0818060232ae01c3080704040804030d0b04110f08024f01b0220e12050301b728080a040302b1070831040402b8081021090e060202bd100206110e0208071906032001c018070514060301c02b0d030331a402a50106050c30070401c0032d030401a80705020a020e2008042d32fb01df0305338701d002052e2d32f901c01f050501c31c110304030c09030920040808032d32f901df030531c401b60a1f04050a0e020807120604070402a5030801c107073a04057501a9172a0601070708022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e0103060220030102ba0503071e23060208030a100f110f07032d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b7092a0402080106031f0e0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c050302af2d11010907060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c16080101c020020501d7091e010513060101a31d020504030a10040502a71806010e050331a701e00e020807060301e0070909040402a7150a0806301201870800,500)))) else (if page<71 then (if page<69 then (0x1c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e07080201980401980c03101904060207090f03040201881100018419d40201018419d3020101e0070903080442070110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060107110709010818070202a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b060302c810030507202201870800,524) else (if page<70 then (0x328101d10f10040508040309040305070802328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d070201e3028d432ec70830025e019f300a041b02d1120703021329080331d501b3019f4104042f8501a201b007182206042f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e0208071118090301bf1001b010200f06041001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b133070a0705100c01880b00,569) else (0x2c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102cf031d031b011507010711200a0e10060202bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c927180403080403210309060401e130be02e80f020f1807025101f9030408111f210803029107090f191006030e29080302040f090f090202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b000201f72f8502d32f0502080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c0301083802022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700,436))) else (if page<73 then (if page<72 then (0x1fc0201700401400101010207150605030105041802011d33080130010124010122010102021b030201030830150a01019f1e2a030301bd0327180402019f1e301204020214020132ad01bb0b15240502019f1c25030301bb0520030332ad01bb0b1a1f0502019f340205061d1e01021206011001010105041b24050401dd0a18030301be40020401e0071701060e060102bc23081601070d070101e01e01090b0501019f1041030301c719100f040234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e0202333007012701ff07031502190205032d0b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202b1070831090e060202bb37020402e3070908040202be1e020407240c03040289100807040401fc031503090f041908030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c08071f080102e30e03021d050107062a1907031c018a0800,463) else (0xc0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101e103111020050401c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101bb0c1424040301c01b2103040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0018b0200,385)) else (if page<74 then (0x1c0201f03020c060130873602c910100b05081007090b0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030102e23e020220200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e2003050183019f0d1e1321060401c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d0101c0031d030d0f0602141d0b05030c03018e0800101002021b02d1092004031c0440018d0400,426) else (0x19d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c0301400103019d31f62a0303100103019d329709080402071101061819060331c401c02e020807060202060202040418030131ef0103433196400302103002022f85038a02032020020220010310101003012f8502e3100305071910080201c03f0505080f0f070140010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f0702101802022f8502f3270810050201fb04030d040240010320010301c0201908040202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050202b81f021e1f0208070104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b371101900600,435)))))) else (if page<88 then (if page<81 then (if page<78 then (if page<76 then (0x404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad130903080435070102bc010602b9010602b4010602b1010602ad18040311300601030903190308040d28090102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab07092001910500,405) else (if page<77 then (0x2001020801020240020110300201380820030140010308041c030103c0010240010308101003012020020233b501032018080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c010238080401950400,389) else (0x2ab11070140050120010308023e030120010308043c030120010308010333ef010401b53393020402af180110040202b00304071a0f0602020e020204010302b00721030402bc0f0904030c060202af010602a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e020110010232812001c007110719070301a701c106110709171107100a0101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030131d708100702031b1f080201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d0401050e080a0201c0201f03020401980700,455))) else (if page<79 then (0x5b33ea04033b050110010202af1c0209300501210c01f00102090305040c1d0b0201e01e01050417060201e01e01050c0f24070101fe01091b040301020f0211050301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b2023f0201041d070102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a61607014001990600,405) else (if page<80 then (0x400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020101f90309020c0c04290802100102030c0918031d0310080102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec04033b019b0500,444) else (0x1c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f05040811019f0800,428)))) else (if page<84 then (if page<82 then (0x300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060501a40900,390) else (if page<83 then (0x34b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817020f20090102a8090309040402bc080403211b06012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e04030f04029d070718060431d101f807110e0220070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007090805015001a8070a07013707022e308d02c91f04032e32cc1804020b06030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102020801a70300,423) else (0x40838030101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060102b007071107042d070134e301032d34b8020333e0010310202001a90400,410))) else (if page<86 then (if page<85 then (0x818200301018731ca0203103010030140020e030102020c03010201fc01020403053302010a0b01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020105040503060a0e0802060809010f0820070101f00f03061b0502030309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010309030903090c0c1409010503050410080f07020c09070c080503030c091305030c110801030c0903090c140c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc010414060210083801ad0400,449) else (0x32ab01f807070a10060201f906051309050202b0010631d101f80711040402b007070a0e02210701080103022002021010020201f80705130a20060102130a061d050101fb04030e27050201ff05011b1d050202041805011a060232ab01ff070a0709060301e404180504050302b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a0307080101c1030408090c200702210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202012501f801060502013908020501050c070320060101b70a0003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c2001b10400,436)) else (if page<87 then (0x338301012f850390020102024003010401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101f9060a1719050201ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c05022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a07100602042501f8030601e1010601c1010601a90702055b31cf01f80106110e0703019907070a07070220080101f807050c11050202b007070a10011f070102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b110701328801c10106030513200601b80a000602400301080103021030030102a4021303022501f8030411042d070132ab01f80711102101b70700,483) else (0x404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101ff04081014050201fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c19060102a1030b010b050b0218090101fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00,454))))) else (if page<94 then (if page<91 then (if page<89 then (0x2001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c030102063801c10400,332) else (if page<90 then (0x1c0410030101fc030309150f060120010304020e030133e804070904012001030408020202a10318090403080701041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020234a7010433d001045b33ce1f030302b70718030333e8010402ab11070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020601c90400,333) else (0x33cc1c04070401040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b0010502a504031110050133ca1e020302a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030110101001cd0400,323))) else (if page<92 then (0x40c020208081001e104001c02ea020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f806010e13050101f80601111001d60600,376) else (if page<93 then (0x801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020202b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e1001e10400,308) else (0x35ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d401f30300,289)))) else (if page<97 then (if page<95 then (0x1c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f0200,278) else (if page<96 then (0x19602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c802c90200,280) else (0x1a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d0101019902ef0200,278))) else (if page<99 then (if page<98 then (0x7501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b03910200,258) else (0x4901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a03b70200,218)) else (if page<100 then (0x2f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005103df0200,216) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702003504ca0200,210)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6445 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6445, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨273,0x1babd3703f41e00e803581840bc058,54,0x8748c0b132064642ca8d3a0222046431f83f50bba348838687071d983b1c76317f21b685b9c04383491c5603b03f68b7923da4e6c55215be0f8c061829304b12ee4041c00c0ebc2f6464b03a015ea1d8a38a476485b40af43b08c83888611aa2ae44570b0a⟩,
⟨273,0xdd5e9b81fa0f007401ac0c2058,61,0x15f1d86447886e984521ac3f906058c7a323214d469d06ee2022046433506920c7e148c08881130f8c1fb437984b1030c2de476399141d9817e48f6939b2efe5ec86da16e7154856f83a015ea1d8a16d008380872ee464b01a480181d7815e87611907110c235455c88ae161438a47648e2b⟩,
⟨275,0x358e0f803081680b2019,5,0xd2c1e5a171c2e505d5⟩,
⟨1013,0x6eaf4dc0fc0358184040019,32,0xe0c1660089012f1b703b207ab8b8b1d8c5fc8c8396e70962044c6da088611aa2ae445715ea1d8a3b24c8c19141d9816d058517723258041c00c0ebc⟩,
⟨1432,0x3757b22d3703a00d6061,71,0x476035693a220265558aa986560c7e3e6c10989b931ea046cc3796c4237e350c82d916722cc43a486f14a522165acc4c812cc03d604b00978da31d8e3b18b73801c0de61fb45bc91ed27362a90adf07c6030c14f425885b42ee464b008380181d7804441fa87401614044c2bd0ec2320e36d044308d5157222b8af50ec51d926460c8a0ecc⟩,
⟨273,0x1babd3703a00d6061,46,0x2c286ee023219a831f979a07ec10402930b871e5a1660779811107ea12c40c300ec0226021c1a4991832283b30bb917b22fe46058c960ec91b681d00af50ec50b682c28083857a1d84641c44308d5157222b800c0ebc⟩,
⟨1013,0x1c00d606902400c4050010,8,0x2fea5e703f30410115c23547338e7a⟩,
⟨273,0xdd5e9b81d006b,79,0x6268a2511732d044b24b06813112900fd4a2c171c2e1614e829e0a7f096c14987b185dd09ba35483e3007b0fda10c869184b1030c0a345bc8c0b1ae058c409681eb00fa174076419190b7636746f10e211c44044408385b40af41d007610aa4320a0060b7395be1b68641c75e0886157222b846a83491d8e2c28c8c19141d983b188f6939b2bd43b14bb917b22fac6058c960ec9⟩,
⟨301,0x1bd7ce801e40d606102c007c032014,23,0xfd8293007c0962049004383492ee45ec8bf9181615162e1c3968b0a00326410c82990723da4e6caf50ec5⟩,
⟨305,0x34de0ff07e83d81e20e806b834019a0ba0580274114087,13,0x1102221e4758b8618da31ba4f68a8e952e27ca4f78b9d9683⟩,
⟨201,0x1babce803a00d6058,69,0x1119202a48987f80439086c5a180648c7c0e1a2bf430a08f012ca04c434a8ee825fe38bc2bd012d27bc1ab49f28f160cac18fc0ee810a14fe053c0ec00191ede35746a919041b4834e8c82872d2dce56f86da19071d763b382fc91ed273657a876297b22fe46058c960eca1af22a2c5c38f2d323c6464c8b0ec91c4004447630b0a⟩,
⟨301,0xdd5e6881d006b02c00fc04001f,55,0x10b077413780af4128468a0c0c09621c1c34a05220c281ab476717721d94032408513ed154a18d032b014f157233a063e0afd14fe2a2cc0b0ebb03b0354800c9904320a47b49cd8d3a0c3617e4af50ec5170e3cb4c8f0ec91c403b1858517f232326458088992c⟩,
⟨1014,0x1fe0fd07b03c41d80e806b834019e0be,7,0x63d8c6c15d72d265a48b9d968c⟩,
⟨301,0xdd5e6881e20e8035816007e020,74,0x83391b0086c303060392ff094230542bd0707096233cc101898f1ebc28241fb16722d063b1cbb90eca1af203247b7801c0214077478b16aa27da355055286340cac2c00674168618f82bf453f8a8b302c3aec0ec17682eea17ec096814f1aa434e800c9904320a47b49cd861b0bf257a87628b871e5a6478c8c99161d9238800888ec616145fc8c960ab9⟩,
⟨1338,0x6eaf3440e80358160060020,30,0x68a09131dce04b457e86de1d765ec8c048a7f1aa434e830d85f92bd43b14bf90a8b170e3cb4c8f1919322c3b2471001111d8c2c28c0b192c⟩,
⟨1413,0x1babd37e7473440710358160062020,81,0x15002e1857208e095ad239663c4109900430846104c20111e2ea040547af168618ea31f029e053d0bba489825892c922161c143838ff116f215e87140948124238bc55c8ebb1d8e5dc8c048f6f0038298008501d814fe2a2cc0b063427bc4f9476501dd2d544fb432b014f1aa40064c82190523da4e6c6aa0d3a0c3617e4af50ec5170e3cb4c8f0ec91c403b1858517f232586464c8b0965⟩,
⟨1432,0x1bab13303c41d00d706682c013a08703b81ac0be04c,18,0x9896721ebc5a1863a8c7c1d7647b47100ec61d94044478b0634273617e4af50ec5⟩,
⟨2323,0x6eaf34426707401ac0b0020,65,0x17132a5043b07c78ff6090010d89b212d20af404c4b9d84b1141214f0aaf09cd15723b1cbb90f6f02143c5853f8a8b302c18d09ef13e51d940774b5513ed0cac053c6a90019320864148f6939b1aa834e830d85f92bd43b145c38f2d1d9238807630b0a2fe464b04b28ee80b0a14e80648ece323c6464c8b0111⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨301,0x37579a207401ac0b0020,55,0x4c47af167215d85a182cc0c7c122604b4774058512ca14e8b55063427da3c5832b0a7f029e07600ee8d521aa834e830d8eb61d763b382fc97f2302c60a8c960eca15162e1c796991e323264587648e2002223b1858500c91ede0064c82190523da4e6caf50ec5⟩,
⟨1338,0x364626607f83f41e20e806d02e81600a0048822010e06b,10,0x7cd984531b06374a9992da1d9c4e6caf50ec5⟩,
⟨1413,0xdd5e6884cc0e803b81ac0b003e,47,0x35480ec0d3a18ea18c05760f5e0a743ad875d982a32583b285c38f2d1d9200643b6861d0bf23fc07b79904320a47b49cd8ec0154a1cac55c8ee81c5e1ca4767191e323264580648727025a57a87628b0a1c4004447630ecb⟩,
⟨475,0x6eac4ce0e8058028013a099048821c0d6005,31,0x32d40ed8c9f1a444a48a991858309c613089e936421002824aaf09cd1d8e2c287650f2d1d923fc07740e2f1c403b18767191e3232645808892ff⟩,
⟨1413,0x37579a207401ac0b003e,41,0xaf00b0a60a8c960f5e0a74076c32b066400323b005528ab901923ba07178ece1fe01ca430e85f90e561c9c5850e201d8c3b2c3b6812d1ede6410c8291ed273657a8762991e323264587650111⟩,
⟨301,0x1babcd103a00d6058,55,0x5f03f70c0c21703cd489e936421001c54580098f0b0a282429d01db1d804bfc7740aa50cac3fc0717861d0e56199039387290eda04b400c8f6f3208641455c8ebb1d963b3858505f923da4e6caf50ec52f3264b07100ec61d943cb4c8f1919322c044476480c9⟩,
⟨475,0x34df9d113306642500b703c81ac07e021,35,0x5f03f70c0c21703cd475d876d0c3a17e47b7801932081cb08f6939b1d802a943958ab91dd038bc3948ece323c6464c8b07272bd43b147100ec61d962c0038a8b0a⟩,
⟨475,0x34df9d113304a016e09603c81ac07e021,41,0x10922d881fb8b55017c2602301c89e914703b61c54580076d0c3a17e400c8ec0154a1cac55c8ee81c5e3b38c8f1919322c3fc07b799040e5847b49cd872726c81ca47100ec6161457a87628ecb⟩,
⟨1338,0x375626607401ac0b0021,55,0x35480ec0d3a18ea18c05760af003b6263c7af0a090a743ad875d9799305464b07650b871e5a3b243b6861d0bf2006483f86900d2c04b47600aa50e562ae47740e2f1d9c6478c8c991601923fc07b799040e5847b49cd87290e4e57a87628b0a1c4004447630ecb⟩,
⟨1338,0x1bab07401ac0b0021,49,0xd3a03ba18b09690d22225c28244e6853a1fe03b0080880191ede3ba05528690320838bc39586960e581c9c394876d15723b2c7638ece0bf247b49cd95ea1d8a5fc8c960eca170e3cb4c8f1919322c3b2471001111d8c2c28064812d⟩,
⟨1413,0x7f83f41e20e806682e81600a004d8244110087,11,0x4f147cd98f1308a6364c6c18dd25a44af4b41973b⟩,
⟨1432,0x1b23ce885c01fe0fd074033416e0a0048822010e0790358184062018,17,0x103722cc15dc71409211c5e3b9c2c28ab91d963b1c9cd8965128a2c28af50ec5⟩,
⟨1372,0x2e009003881ac0c2018,3,0x15707178b0a⟩,
⟨1831,0x1a6f0b003fc1ec0f107403341740b004c021c10006b02c0080038018,21,0x1312d541a542bb853f0a96642076591ed27363b286aa0d3a0c3617e4af50ec51c403b18c8c9916⟩,
⟨1835,0xd37e7441fe0f607883a01ae0d006682e012008804381ac06201c,21,0x436090019507c781312a662ae476719081d9647b49cd8eca323c6464c8b0965128a2c28af50ec5⟩,
⟨2323,0x6f5f4df9d1cd1899c1fe0f1068828013208703c81ac0b0020,33,0x10920fdc50080c6869018181a54b1f8ecb1e2c55784b286de15fa29fc6a90a8b302c5ec80ee80181a74186c2fc95ea1d8a2e1c7100ec616145fc8c8c9916⟩,
⟨1432,0x37afa6fce8e68c4ce0ff074028011008703c81ac0b0020,51,0x4f14b5518f30e5654c848993640e4e5a0cb9d8ee80ab816607638ece27366024765191e1aa83c58aaf066a12ca251436f04b109d81bb857e97b22ee414f053f8d52151660580ee80181a74186c2fc95ea1d8a2e1c7100ec616145fc8c8c9916⟩,
⟨1835,0xd37e7441fe0f107603a01a00ba05c02c013208804381e40d6069,21,0x84f18001fb8c4c13c51f1e6368c7995332a643b1c76711ed273657a8762991e32326458b9d8eca⟩,
⟨1835,0x1a6fce885801fe0f607883a019a0bc05b828411008703c81ac0d20580188080038018,32,0x2a505c4c7c790ec0900372c20487050d2a348839593640e4e5a0cb9d8ab91d963b1c8f6939b1d946478c8c9916170e38807630965128a2c28af50ec5⟩,
⟨1372,0xdebea773a2267074021c0f207103581840b0020,53,0xce6043a421435818732d541c1c7ff90de294a15dc29f855c1c5025204908e2f15723b2c76391ed273660246aa0a602abc19a84b289450dbc12c427606ee15fa5ec8bb9053c14fe354869d061b0bf257a87628ec62fe464645458b871614605800e0018⟩,
⟨1432,0x1bd7d37e74734626707f83a011008703c81ac0b0020,37,0x72b0b30298078b155e0dbc2b7833504b109d81bb857e97b22ee414f053f8d52151660580ee80181a74186c2fc95ea1d8a2e1c58517f21dd015707100ec61d9c6478c8c9916⟩,
⟨1372,0xdebe9bf3a39a313383fc1d008703c81ac0b0020,41,0x18d0fdc30307fb0ff70b301c9c774055c03ba0060767191e1e2c19a84b289450dbc12c427606ee15fa5ec8bb9053c14fe354869d061b0bf257a876297f2323264585458b871c403b185851816⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1372,0x1bab13383a00d6058,51,0x1c146910dc42a625cec7740e2f31ba15a07b7055c0962259427606de0ddc282457e853c139a3b1c76711ed27365dc8bd90eca019204b453f8d521a74186c29d05f92bd43b14bf90a8b170e3cb4c8f1919322c3b2471001111d8c2c28c0b192c⟩,
⟨1432,0x1a9d13305801fe0fd07883a010c08003581840b0020,14,0x6670f3c19cc344c6748dd30e0a1c346e2173b1d763b18af50ec5⟩,
⟨1831,0x6eaf4df97707f01ac0b0020,31,0x2be038686ee0ce219a82ff86ad1ebc3b2c9cd97b214fe354869d061b0bf257a876297f215162e1c796991e323264587648e201d8c2c28c0b192c⟩,
⟨15,0x1bab07402180d6058,42,0x29185ff0962053c08507070ad0003c68a0e2f1dce166039399041ede3aec76591ed27365dc87650a8b1aa434e830d853a0bf257a87628b871c403b1858517f232583cb4c8f1919322c0444764855c⟩,
⟨1384,0x69bc4600ff07b03a019e0cd06482a4122087,8,0x28f2437cb48970c2c1a4190c4d910a⟩,
⟨1198,0x1bab07803a00d6058,73,0xec42450437488f0218308a15a021b101821065aa82ff86900bfc3d7855286b018ea25144b28ffa2c7a442838389140fdc38a068a04ae10f03b9c55c8ecb27366024064812d1aa8298078b0a7f1516605800e01dd029e33a0b430c7c03b000600078d521a74186c29d05f92bd43b145c38f2d323c3b247100b0a2fe46464c8b011132583aec763055c⟩,
⟨183,0x6f5f4df9d107f83d81e20e806a033c19a08703c81ac04001c,51,0x42e89b1854b090002dc21b12441d884ea89ff9018273819500988965154a1b789d90b0007ec5aa89e298f130e86158c2298d931ba5a4cb9d96921572642076591ed273657a876297722f646464c8b0a8b170e38807630b0a00305a0c7651672⟩,
⟨15,0xdd583a00d6058,79,0x423020485410a9601fc10187e618185da0bfb0b0009423054bba9776281018ccb550aec0e0e17ec34805fe18ea1ab47af0a09016e3bcc257168619d031f00a781d803ba007000c000f0ab83c5853f8a601aa4355069d061b0a7404b40648ab91cce0d2473d0eb61d76642076585f9273657a876297722fe46058c15192c1af22a2c5c38f2d323c6464c8b0ec91c4004447630b0a⟩,
⟨183,0xdd583f81d006b,59,0x4c1c4df11b031003f90691070903b62c0084013641e2c2bb04c789cd1b983d785048eb61d763b1cbcc97f2305464b05c38b0a1b3636c86da0630154a18f830b05f90cec2ae47fb8f6f320836cc6c191ed27363638af50ec51d96303061b800f1e5a6478c8c99161d9238807630111⟩,
⟨15,0x6eac1d006b,56,0x2d265a48c6e0ce6313412847f0963f2d061c2407d846108585cec05b8ff7154a00647b78ee80c7c64107178c0c0c2c36cc6da06761b6418b86c70c371b06366c0078b871e5a6478c8c8eca1c4064580888ab91d963b385850ec60bf247b49cd95ea1d8a5fc8c960ec9⟩,
⟨183,0x1a6f07481e40d6059,16,0x1dd039c87178c0c1b1c30dc73d0ecb1d9c57a87628e201d8c6478c8c9916⟩,
⟨183,0xdd5e9bc0d6005,41,0xc7c19d0063460a8c130fdc3030a698e721dd038bc394862c0c3602dc6da0d3a14c02e1c5458f2d323c646471019161cf43aec7658ec71d9c2c2876305f92bd43b14bf9181632583b2474d000f⟩,
⟨201,0x1bab07882a013208703c81ac0c2049,54,0xb4915342d0c5a0c63e0c9e31ba018c7d312da00f0249452987c61d763b18be18d3a14c03180bcc8afd0df235f84b286cd15b829f074d000f302c2e1c545872d2f6464b0b9d8c2b185c3b24c8c19141d9836d044308d5157222b8af50ec5016e00605c58b0a⟩,
⟨201,0xdd583c413208703c81ac0c2049,38,0x86f09bb21002640c400a1c29a2534c0648ec71e2c35f858006f914f830b8764991832283b306da0a8b1d34003cc0b17b232581cb4af50886016e006046a8ab9115c2e1c5850ec5⟩,
⟨201,0x6eac13208703c81ac0c2049,43,0x33a060a8d100e1a07086b38be51a583b9c0648afd0df235f853e0c2e1d766460c8a0ecc1d8c5ec8be197f21d9236d039695ea1d8a221805b801811aa2ae44570a60170e2a2c5850e9a001e6058c960e2f⟩,
⟨251,0xdd5ec8813208703c81ac0c2058,49,0x10732d0c327868806ff0e0e1c3484013641ace26406a18d2c1438368c75d991832283b18bf916e718160324c8c8d3a14c036d07660afd0df229f054597b20e5a57a844300b70030235455c88ae1d8a35f85c38b0a302c64b074d000f⟩,
⟨273,0x1b2307483240e006b,4,0x1ce43ba073d0ece⟩,
⟨201,0x375609904381e40d6061,29,0xfb1b0c044460580c91c5e6460c8a0ecc1d8c646469d0a60170e2a2c5850e9a001e6058c960db4110c02dc00c08d5157222b8af50ec5⟩,
⟨201,0x1bab04381e40d6061,42,0xa5f8da30f8c302c25b01240226021c083857a0192646469d0a60170e2a2c1a48ec73230645076611ed27365dc8c0b192c1d923a6800799071b685b9c39695ea1d8a2c2844300b70030235455c88ae⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨251,0x6eaf6f9b220358184032005,29,0x170f297252e83e3012f0248044cc8d991832283b308f6939b2ee464b0764800f320e36d0b73872d2bd43b145850886016e235455c88ae⟩,
⟨201,0xdd5821c0d6061,82,0xaaf136418fa44f46741301182a5ab00e1163117d408548088fb220fe4e70949184d30b06144c21184130803e909690ff0193c1f0c21c892512ca018c156047302ec01e00b3883e188030b83e30c0b1d74597476e0e2f0af403ecc8c8da3323c3bd879680c91d723aec7638b0a32366460c8a0ecc27365e64be1992c1d923a68007801c320e36d0adf16e7110c02dc00c08d5157222b8af50ec5⟩,
⟨251,0x6eac4ce0a804c821c0d6049,55,0x610c7cd984e309644f4980806d1a86348c6a90a7b21004d903e1155e27365f0cc0b0e9a001e56f86ce96e7185a36d0630005500f02a2c5850439086c1270c829907110c25940be07c611aa02dc55c88ae2f3264b000c0de201923b24af50ec51d8c6460c8a0ecc⟩,
⟨301,0x1bab06a82e015009904b021c0d6049,44,0x30863e6cc27184b00da44f469193011aa84e6cbe18e9a001e56f8b738c2d1b68318003c0439086c1270c829907110c25940be07c611aa02dc55c88ae2f3264b000c0de201923b24af50ec51d8c6460c8a0ecc⟩,
⟨475,0xdd582dc15009904b021c0d6049,45,0x92d099c29f00850d521a8604b4bc7020a26c8294073d18161d34003c00e0d9d2dce30b46da088602ce05f002a80780f8c235405b8ab9115c00605458b0a1bc4032476495ea1d8a3b18c8c19141d985e64c9600fb⟩,
⟨1068,0x6eac4cc0870358154092008,28,0x19d0344016e82df038c06e875d97c332583a680078c2d1bc40324764991832283b307630db4110c02dc00c08d5157222b8af50ec5⟩,
⟨301,0x6eac15009904b021c0d6049,70,0xae4967a2d06055031f85250a16260049815a714f635f80968a1a31ea3e9896d173b141226400ed97a62fa0605874d000f15162c286168c601dd03ae0c048ece087210d824e1905320e25940be17993258378869196bc1a8610b007d80780f8c36746da16e7110c02dc00c08d5157222b8af50ec51d903884064991832283b307630ec9⟩,
⟨251,0x37560a804c821c0d6049,40,0x1300142c53d8a1a0d4a2640349108020fe14f40968d23085803ec03c07c62f4c6058c960e9a001e2a2c5850c2d1bc40324764991832283b307630db4110c02dc00c08d5157222b8af50ec5⟩,
⟨251,0x1bab04c821c0d6049,47,0x557884b8c7d1f3233a04b284360872348860a0c1611fa12b45c80c171dce534c07d8c601d763b1c585139b2f326024c96000f2b7c5b9cc829907110c02dc00c08d5157222b87108de201923b24af50ec51d8c6460c8a0ecc⟩,
⟨273,0xdd5832410e06b,19,0x3ae008894bf1d8e6024c96000f016e00607108de201923b24af50ec51d8c6460c8a0ecc⟩,
⟨183,0x6eac10e06b,26,0xd600fb185a302c08899191bc438880648db4110c02dc00c0ab9115c2354585191832283b3076315ea1d8a5dc8c960ec9⟩,
⟨15,0x375606b,25,0xa83170e2a2c6a90f2d1a7464786d9991932083880c8b0f6f1d7802dc74d000f1d923b2c5850ec623da4e6caf50ec5⟩,
⟨183,0x1d207903a01ac0aa049,48,0x4201e00b3839309381f183388cac29aa136077281ba187c646cc8e175530225e58c03181314f836186da0886322c6464c8f08d5157222b8af50ec532306450766192615162e1c70e8ec71d8c3b345850e9a0214006075e800f⟩,
⟨201,0x17007483240f206b,17,0x170d297252e875c0ee02cba3ae4c8d991c32306450766191632326478c93000f⟩,
⟨183,0x7481e40e806b,82,0xa9a168331ba32787d300632d245cec21b043900f03d74631049c0f8c35a06148c6129aa34b06300ee5016e06b061f0c0e01923d585c697702f806018bcb17cb303c5f44c12181430266044c08181614f83ad475b0ebb3250649c72d8e7a1cce646cc8e00181d7a6414c838f3415162e1c70e8ec71d9a2c286c30db4110c6458c8c991e11aa2ae445715ea1d8a6460c8a0ecc1d8c64980078e9a⟩,
⟨251,0x4220e905401e40d6049,76,0x2a685a48b9d8f5d1ad05a0cc120f5630206058c6e8a1c1f4c3278631020a086c10e40318c2918c0015424e17c02fa65e40be697961d6c3aecc938e5b1cf4399c00e1905320e2a2c5c38e1d1d8e3b345850d861d343c406bb80780f8c006075e8d761a72368c6960d52016e36d076316e7110c6458c8c991e324c235455c88ae2bd43b14007991b32346460c8a0ecc⟩,
⟨183,0x10803a40f206b,46,0x32586ff0e1a19886b3867f143835f86b406f92f54604cc1397ef2f5e5f9475b0ebb0e5a2e1c70e8ec71d9a2c286c30ec61d343c406960d52016e36d0443191632326478c93000f11aa2ae445715ea1d8a6460c8a0ecc⟩,
⟨251,0x7481e40d6049,16,0x1dca535461f00fb32366470c8c19141d9838740078ec71d8c3b34c0300b7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨183,0x3a40f206b,7,0x303806480fb300c02dc766800f⟩,
⟨201,0x5c01920a903c81c40d6068,57,0x520096261bcbb811633028405486f0a1c19ca55784e68cec1a28341875d872d1b465b9c5458b871b0c36d0c8c19141d9802dc7fd01070af438bc00c0ebd1d8210d824a8b0a1c3a3b1c7630ecd320a641c79a0aa42b7c221846a88ae2bd43b1455c991632326478c93000f⟩,
⟨251,0x5e40f207103581a4050010,37,0x656022e1014382870b2f625fc0c0a981400303af43968b87161436186da15ea1d8a6460c8a0ecc0af438bc70e8ec71d8c3b34c838886322c6464c8f1926001e235455c88ae⟩,
⟨273,0x8542f007903881ac050010,48,0x80a195868a01170a78136c53f8d521a8601ecb5984b100a607acbb80ebb0e5a368cb738a8b170e2c286c30db42bd43b14c8c19141d98041c2bd0e2f1c3a3b1c7630ecd320e2218c8b1919323c649846a8ab9115c006075e800f⟩,
⟨301,0xa002600f206b02800a0038010,45,0x4d80df234b0291007b02aa12c4029976e2fdc5fb438284050cac18fc2fc872d15162e1c70e8ec71d9a2c286c30db42bd43b14c8c19141d983b18083857a320e2218c8b1919323c649846a8ab9115c006075e800f⟩,
⟨201,0x2e00c905481e40e206b,47,0xea01b1176e2ef45fb8bf68705022e19a8096870b2f60044407d80c9020e15e824a8e2f00303af4c83872d15162e1c70e8ec71d9a2c286c30db4110c6458c8c991e11aa2ae445715ea1d8a6460c8a0ecc1d8c6498007887e⟩,
⟨251,0x10a04c01920a903c81c00d6068,71,0x1c34bf700ad2edc15e85bc9080095e19884dd84100cfe2c003668d671ad0459c86f06f915b834b04c80f1614f8298050e0d7e171a5eacc0a182830425ec075a8eb61d7664a08f6939b0030641c3968f3415162e1c70e8ec71d9a2c286c30db4110c235455c88ae1d8c3fe875e87ef1dca6460c8a0ecc2bd43b14c8b1919323c6498007887e⟩,
⟨340,0x9804600f207003581a0050019,38,0xbd898150a4c14d020804b100f8041c1a480181d7a641c3968da32dce2a2c5c38e1d1d8e3b345850d861b682218c8b1919323c235455c88ae2bd43b14c8c19141d983b18c93000f⟩,
⟨251,0x21105481e40d6048,59,0x33bc6570ce5193c1c1438396412c7e34887f2100226c630182bd01542ee05fc007d87ef0fcc3b940648ffa10fc399c73d11ed27363af4c8396e70e5a2e1c70e8ec7161436186da0886322c6464c8f08d5157222b8af50ec5323064507660ec6324c02dc607000f1d9a6018bce97f6⟩,
⟨340,0x250126078836019209903c81ac06c029,30,0x96610ac086c10e406b13640414264073d0ec70038006075e96e72bd43b14c829907110c6458c8c991e324c003c46a8ab9115c2a2c58500b7⟩,
⟨475,0x3c41b00c905402640d6031,25,0x4391f4c419c9660492124a25947638b0a2dce2a90adf088611aa22b8af50ec5322c6464c8f192615723fdc75e800f⟩,
⟨1029,0xb803e01e20d806482640d6010,25,0xfa620ce4b30760843608723b1cb739905320e2a90adf088611aa22b8af50ec5322c6464c8f192615723fdc75e800f⟩,
⟨340,0x21104c81e40d6048,70,0x7f211b02c7e31e464f00d2080a38a8b9d8f561eba2e3451a181e2ef46090bd697ac2f6423680ed81541fee301875a8ebb3250649c72d8e7a1cce47b49cd80181d7a1cb46d196e71b682218af50ec51e682e1c70e8ec71d8c2c2805b8c0e1d9a5e58bc817620f8c235455c88ae1dca3ae007d991632326478c93180632306450766000f⟩,
⟨214,0x10881e40d6048,61,0xd60f84109863e0ce91a261c1438681bc2fdc0a1c26e0d522ee25db8176013d020e34e40c3057a02a83ae03e300fb2fb46018bcb03491d76646c00c0ebd320e1cb46d196e71e682a2c5c38e1d1d8e3b345850d861b682218c8b1919323c235455c88ae2bd43b14c8c19141d983b18c93000f⟩,
⟨201,0x4c01e40d6048,46,0xc03811101920fd429305340f8c12c408380ec030c15e800c0ebd320e1cb46d196e715162e1c70e8ec7161436186da0886322c6464c8f08d5157222b8af50ec5323064507660ec6324c30380078ecd2f5e604cbb780d6⟩,
⟨251,0xd806482640d6010,32,0x205e4b308338889086c10e475e96e7320a641c55215be110c235445715ea1d8a6458c8c991e324c2ae47728e2f1c3a3b1c7630ecd32306450766000f⟩,
⟨273,0x23103c81ac090030,33,0x12ff236019584c8066811b447b49cd9907170e38747638ec61614303876697af01ac301806496e7110c6458c8c991e324c003c46a8ab9115c57a87628ecc⟩,
⟨273,0x11881e40d6048,29,0x100226c624944b28111161447b49cd8ebd016e12bc07d8c062dce2218c8b1919323c649846a8ab9115c57a87628ecc019230380078ecd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨201,0x1e40d6048,45,0xcef195c339464f07050e0e5904b1f8d221fc804447728ff7180c38bc06497ef01ac303875e96e70e5a2e1c70e8ec71d9a2c286c30db4110c6458c8c991e11aa2ae445715ea1d8a6460c8a0ecc1d8c649800780b7⟩,
⟨214,0x16007883440f206b,34,0xb390ce50d0833bc3590d2c0e0a1c1c611072d170e38747638ecd161436186da0886322c6464c8f08d5157222b8af50ec5323064507660ec6324c003c0648d22⟩,
⟨214,0x7883440f206b,63,0xed829e0afd07a81ac063e863f086c32b833892d209b029fc0e381ba021435486960c1119ca5a1863118122f965e00be897ee2fda5fb006b0d221d6c3aec63680181d7a1cb4c82990715162e1c70e8ec71d9a2c286c30db4110c6458c8c991e11aa2ae445715ea1d8a6460c8a0ecc1d8c649800780c9⟩,
⟨273,0x16106c033413207903581780ba056,58,0x57606ac1eba5cec64b06560c7e19c46570d2c1d6c4e6cc838db4110c235455c88ae2bd43b1405b8c6301ac6090bf60c612f2a5fb8064991632326478c930ee51c5e6460c8a0ecc1eac2e34c0f17ed170e38740078ec61e6864a07668ebb1d8e3ad458519271cb639e873397f2⟩,
⟨340,0x16106c033413207903581780ba04f,60,0xcac3258665867a2e7634107ae8c291ad0044475b139b320e221846a8ab9115c02dc63180d630485f44bf6177a18c057a87628c612f2a5fb8064991632326478c930ee51c5e6460c8a0ecc1eac2e34c0f17ed170e38740078ec61e6864a07668ebb1d8e3ad458519271cb639e873397f2⟩,
⟨340,0x16106c02640f206b02f01740a004f,37,0x2da00e02f581c38cae037232780aa0eb518da38747638ecd00303af46c30db4110c6458c8c991e11aa2ae445715ea1d8a6460c8a0ecc1d8c649800780c92f965fb4bdf97ee⟩,
⟨455,0x2c20cc035817409c049,42,0x35283bd139a1ae40fb0cae1e781a140790c9e1d6a3aec636991832283b3000e00181d7a1cb4443191632326478c9308d5157222b8af50ec5161438740078ec71d8c3b34bc017592fd85f2cbf68ce8⟩,
⟨273,0xb0836013207903581780ba04e,67,0x57249ef18f30cac54c833d173b2d783d746a18d681a8c0444b4181c719ca3ad8c838da32dce36d044308d5157222b805b80d61b966090bf6177a18c057a87628c612f2a5fb8064991632326478c930ee51c5e6460c8a0ecc1eac2e34c0f17ed170e38740078ec61e6864a07668ebb1d8e3ad458519271cb639e873397f2⟩,
⟨273,0x5841b009903c81ac0bc05d,9,0x154182a044470e800f1d8e3b1876680c9⟩,
⟨340,0x35817c0ba04f,24,0xce218fc69606b019de6460c8a0ecc1c3a3b1c7630ecd1b682218c8b1919323c649800788d5157222b8af50ec5⟩,
⟨475,0x17806f036019e09904401e40d6056,37,0xc2c221a15c46a90d5c1a583af4c838da32dce2e1c5850d861b682218c8b1919323c235455c88ae2bd43b14c9300b7019217907728e2f1c3a3b1c7630ecd32306450766000f⟩,
⟨273,0x2c20d804c81e40d605d,56,0x2e76317c7ae86921acc1ac80ed81c719ca05506e981111eac31805c698122f2a6078bf717ed2fe43ad475d9928324e396c73d0e671b465b9c6da0886322c6464c8f192611aa2ae445715ea1d8a3cd05c38b0a016e03247728e2f1c3a3b1c7630ecd32306450766000f⟩,
⟨455,0x133836016009904b025011007e03e01e40d601d,40,0x2a6461387ab0f5d227c19b0c938e5b1cf4399c6d196e71b682218c8b1919323c649846a8ab9115c57a87628b87161402dc06480d61dca38bc70e8ec71d8c3b34c8c19141d98003c9b2155e⟩,
⟨455,0x360132079035817c0ba057,52,0x2ec60664bcb8489086c31807fb0ff0038e31f483f866f0cee19ec98086920c7e350c6b306b21aee351875d991832283b3070e8ec71d8c3b3400c0ebd2b7c6414c838da32dce36d0443191632326478c93000f11aa2ae445715ea1d8a03246740154⟩,
⟨475,0x13208903c81ac0a001f,32,0x198122421b0ff61fe0006075e95be320a641c5c38e1d1d8e3b345850d861b682218c8b1919323c235455c88ae2bd43b14c8c19141d983b18c93000f⟩,
⟨455,0x1b009903c81ac0be05d,57,0x107e2af4612c7ae913e187e076c9b212ff0d6c557832b063f18fa15c43388cae1ab834b00e38ce519d005506868ebb324e396c73d0e67323064507660ebd320e368cb738db4110c6458c8c991e324c235455c88ae2bd43b145c38e1d001e3b1c7630ecd161402dc06485e4⟩,
⟨273,0xd804c81e40d605d,51,0x4d90aaf0fb91a203e907f8088919d010d821c8c9e182a126037f8707038e044475d8ebd2dce1cb4c829907154856f85c38b0a1b0c36d044319163232647846a8ab9115c57a87629926019203587728e2f1c3a3b1c7630ecd32306450766000f⟩,
⟨455,0x6c034016009904401ac0a2049,28,0x2abc4d9063e8fb919d010e460d0c151826126075d8ebd1c3a3b1c7630ecd2dce2218c8b1919323c649800788d5157222b8af50ec5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨475,0x37ac2670bf05e01d80b004c82200f206b,45,0xf8f0f8c54b84278f5d26c8287051a155e139a649c72d8e7a1cce47b49cd8ebd2b7c2e1c5850d861b682218c8b1919323c235455c88ae2bd43b14c9300b7019203587728e2f1c3a3b1c7630ecd32306450766000f⟩,
⟨1013,0x5841fe0d804c81e40d604c,62,0x32b067a192c5cec9cd9907110c235455c88ae016e318c06b177a2d0c31f00ed96831eac2e34c0f0b871e6864a075a8b0a324e396c73d0e67039a5f2cbf680181d7a04446308ee51c5e38747638ecd323064507660c602f2a0324c8b1919323c649800795ea1d8a6048bf718242fd85fc875d8ec6⟩,
⟨1029,0x8340f205c02c0154092005,4,0x9b206e80850d52⟩,
⟨1013,0x16106c02640f206b,80,0xca432f89d1865631ba4bbcc79867a07ea54b8a99173b1eba5af0b3d1301185235a06a18d2c080a5a0c7ab0c6118c007345c697952f966078bbd17d130485fb8bf697ec2fe43ad475b0ebb3250649c72d8e7a1cce4e6c00c0ebd320e368cb738f34170e2c286c30db4110c6458c8c991e11aa2ae445715ea1d8a649805b80c901ac3b947178e1d1d8e3b18766991832283b300078111⟩,
⟨273,0x6c02640f206b,40,0x38e3fc0444843608b41c141fa81111d7a1cb4c829907154856f85c38b0a1b0c36d044319163232647846a8ab9115c57a87629926019203587728e2f1c3a3b1c7630ecd32306450766000f⟩,
⟨1013,0x16004c81e40d605c,66,0x26c01ba1aa460446a18a1c2602213c89e87c609e24d908401097309a55784e6984218fa3e907f80889193c344c21b043918261c3422d07051d76006075e872d320a641c55215be1b465b9c5c38b0a1b0c36d044319163232647846a8ab9115c57a87629926019203587728e2f1c3a3b1c7630ecd32306450766000f⟩,
⟨91,0x2c013208803c81ac0ba051,67,0x56c8ae405852d064c24986805b109e01e089e87c626c8420085c955e30e26134c7898ea1a206108c20984019d0327821b04391834305460984981d764e6c00c0ebd2b7c5b9cc829907170e2c286c30db4110c6458c8c991e11aa2ae445715ea1d8a649805b80c901ac3b947178e1d1d8e3b18766991832283b300078dcb⟩,
⟨1068,0x4c82540d605d,27,0x19c432b0d4325fe4c04c8c19141d9838747638ec61d9a641c6d196e71b682218c8b1919323c649800788d5157222b8af50ec5⟩,
⟨1173,0x3320b7058028013208803c81ac0ba01f,44,0x198249421b0f9b1178016c9cd80181d7a5b9cc829907154856f85c38b0a1b0c36d044319163232647846a8ab9115c57a87629926016e03587728e2f1c3a3b1c7630ecd32306450766000f0858612cc21984e⟩,
⟨1173,0xcc858014009904401e40d6055,42,0xbd7979611b431844b284952abc273463e8ce80d2818fc65606711d761cb45c38b0a1b0c36d044319163232647846a8ab9115c57a8762992601923b947178e1d1d8e3b18766991832283b3000783f5⟩,
⟨1173,0xcc85801700a004c82200f206b,55,0x6054bcc0d7e109e12706b387c6086c1c1c7e50f9b00b635dc696049530e4610cc28184e30964e6c75e95be2dce1cb4c829907170e2c286c30db4110c6458c8c991e11aa2ae445715ea1d8a649805b80c901ac3b947178e1d1d8e3b18766991832283b3000783f5⟩,
⟨91,0x2c009904b82200f206b,35,0x16c3838d770d643570349108120fe3af43968da32dce2e1c70e8ec71d9a2c286c30db4110c6458c8c991e11aa2ae445715ea1d8a6460c8a0ecc1d8c649800783f5⟩,
⟨1173,0x5801700a004c82200f206b,5,0x113d092a10b01fa805b⟩,
⟨1173,0x2c00a004c82200f206b,64,0xb0a32784160f561eba018c0be0c61171a28d0be01796303c6090c0998113020605850e084f00f01f184c8136326c8125475a8ebb3250649c72d8e7a1cce4e6c00c0ebd2b7c3cd05c38b0a1b0c36d044319163232647846a8ab9115c57a87629926016e03247728e2f1c3a3b1c7630ecd32306450766000f⟩,
⟨1197,0xbc81e40d606802f814009c008,29,0x21117c80b90be017b73026604073d001c00303af46c30db4110c6458c8c991e11aa2ae445715ea1d8a6460c8a0ecc1d8c649800780c9⟩,
⟨1197,0x1e40d606802f814009c008,28,0x1a58359c5300d7e095a2a2c5c38e1d1d8e3b345850d861b682218c8b1919323c235455c88ae2bd43b14c8c19141d983b18c93000f⟩,
⟨1198,0x27e074036419e0b0054828413209604401ac0ba056,51,0x4850a2b14fc1d864068109987130de437885c93a1245a557832b0c7d193c58c43388cae1ab834b075d939b0038006075e99072b7c368cb738db4110c6458c8c991e324c235455c88ae2bd43b147728e2f1c3a3b1c7630ecd32306450766000f⟩,
⟨1198,0x3a01b20b0054828413209604401ac0be05d,52,0x29685a04b86910e042661d0c3790de2172557863e90180cde5870b5b06840d2418fc6a186b21a8c12b875d801c00303af46d196e71b682218c8b191911aa2ae445715ea1d8a3b947178e1d1d8e3b18766991819d033940aa191e324c003cc8a0ecc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨91,0x16004c82200f206b,42,0x25707ef0f8c213c25681540e0e0bac24c0439092a016c1a4872d170e2c286c30db4110c6458c8c991e11aa2ae445715ea1d8a649805b80c91dca38bc70e8ec71d8c3b34c8c19141d98003c08883f5⟩,
⟨91,0xb002640f206b,47,0x99005004ad0e0e5d8cbe0884f09305e5c24907c6086c31807fb0ff00620016c00c0ebd0e5a6414c838aa42b7c2e1c70e8ec71d9a2c286c30db4110c6458c8c991e11aa2ae445715ea1d8a6460c8a0ecc1d8c649800780c9⟩,
⟨183,0x4c81e40d6011,92,0x19f85a18108821318fa0b68c37963101f006e886f10b92100357069609901ad028d07ae952d2a5c076c7c793632d06127007902eb09300d2475b0c6d23da4e6c00e00181d7a56f86d196e71b0c36d044308d5157222b805b80d602226090bdb97ec2f966048bdf8c602bd43b1463097952fdc0324c8b1919323c64987728e2f323064507660f56171a6078bf68b871c3a003c7630f3432503b3475d8ec71d6a2c28c938e5b1cf4399cbf9005b⟩,
⟨273,0x6802c01520a004c824411006b,27,0x426c7cc936327363af4adf16e7110c6458c8c991e324c235455c88ae2bd43b147728e2f1c3a3b1c7630ecd32306450766000f⟩,
⟨91,0x2640f206b,51,0x82850e0055109e01e03e30111086c10e405b8c6118c06048bca978d2fdc5fb002d80d61dca38bc73d001c00303af4c82990715162e1c70e8ec71d9a2c286c30db4110c6458c8c991e11aa2ae445715ea1d8a6460c8a0ecc1d8c649800780c9⟩,
⟨183,0x5401e40d6010,37,0x4dc037435480530d391c3a3b1c7668da32dce041c2bd19072ee206b002d8b0a00303af40648d861b682218c8b1919323c235455c88ae2bd43b14c8c19141d983b18c93000f⟩,
⟨183,0x1e40d6010,51,0x31f46740c130d282734096863f11b4160c208087e016e3aec3968b870af4641cbce97b02ee05fb8bb70c3e300c5dbc0d6005b1614006075e8d861b682218c8b1919323c235455c88ae2bd43b14c8c19141d9864980648e1d001e3b1c7630ecd⟩,
⟨91,0xf206b,44,0x15a045c09e845a016e2e34bf7181e2edc5db40d6057a00b603246c30b871e683ad475d99283230645076600181d7a641c6da072d110c6458c8c991e324c235455c88ae2bd43b145850e1d001e3b1c7630ecd⟩,
⟨173,0x9804001ac092011,45,0xb0027a1c143968da32dce016c24c057a320e5d64bb617e32eda6018be017622fec5dbcbf7176e03582c2800c0ebd186038747638ec61d9a6460c8a0ecc1b682218c8b1919323c235455c88ae2bd43b14c93000f⟩,
⟨173,0x4c01ac092011,55,0xb6804f821104be1ac81ef06b00c7e030038205dd1ec602b4bf717622f805de8bdb976e2ede5db4bb601ac0af439e82fc801c00303af4c83872d161430c0c8c19141d9836d044319163232647846a8ab9115c57a87629926093038740078ec71d8c3b341758349⟩,
⟨176,0x9904081ac062011,41,0xf8e1fec12244b291ed27363af4adf159731ca3d3c5c413861ec62e2458516e7110c6458c8c991e324c235455c88ae2bd43b149b48f2c32366460c8a0ecc1d6e38bc70e8ec71d8c3b34007805b⟩,
⟨183,0x22006b02f8124060011,29,0x63f07bc19ec13600e90bf2006075e99070e5a2218c8b1919323c649846a8ab9115c57a87628b0a093038740078ec71d8c3b341758349⟩,
⟨183,0x2c00810358170092011,63,0x19589d180c02d065d2cbbd0f562ec05d9405b8dba0e08649c72d8e7a1cce4e6c00c0ebd320e30c06da04981dca63a4c7898e51e9e2e209c30f6317125b9c9b48f2c32366460c8a0ecc1d6e38bc02d86e2016002b43968886322c646446a8ab9115c57a87628b0a1c3a3b1c7630ecd095e6478c93000f⟩,
⟨201,0x1bd6080033413209003f01f00d605d,66,0xb8696182e46350c6490ebe0ce219bca7d127f0cac57249d193bc2d065d2c7ae8f56324e396c73d0e672736641c6d18db41dca6390c3418f131ca636cc738dcb20d610b075e985031d23d3c9c316e7110c6458c8c991e324c235455c88ae2bd43b149b48f2c32366460c8a0ecc1d6e38bc70e8ec71d8c3b34007805b⟩,
⟨214,0x7f03e0100076033c19a09d03f01f00e006b,18,0x7a813e62d245c34b499673324e396c73d0e671d6e016cb390ee532306450766000f⟩,
⟨201,0x810358174092011,86,0xb900f5028e65608b8696832d0203587fc913e210055785f50c7d05b43394674009f007e09a807486e12f865d94064842c1d76649c72d8e7a1cce47b49cd80181d7a6414c838c301b68126017583491dca6390c2818e931e26394c6d98e71e9e2e209c30f6317125b9c9b48f2c32366460c8a0ecc1d6e38bc02d86e2016002b43968886322c646446a8ab9115c57a87628b0a1c3a3b1c7630ecd095e6478c93000f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨176,0x4081ac092011,59,0x4e8c07496832e965d887ab17ef2fe402dc6dd00c90dc402c0c7898e531d23d3c5c48b881ec6649c72d8e7a1cce4e6c00c0ebd320e1cb458504af26d24e18b738886322c6464c8f192611aa2ae445715ea1d8a3cb0c8d8ee5323064507660eb71c5e02b470e8ec71d8c3b34007805b⟩,
⟨183,0x1100358124060011,30,0x33d863f01d2033058500181d7a641c618191832283b306da0886322c6464c8f08d5157222b8af50ec5324c126070e800f1d8e3b1876680b0⟩,
⟨201,0x10005802a413206b,35,0x51a086a0f8d2b2e47b49cd95be26d24e18b738886322c6464c8f192611aa2ae445715ea1d8a3cb0c8d991832283b3075b8e2f1c3a3b1c7630ecd00b63fd875e800f⟩,
⟨214,0x1ea0b0054827813206b,43,0x4c5086f910f0ae261bcb8696a921a85c6cb5d974a28d03af4c8385e426d24e18b738886322c6464c8f192611aa2ae445715ea1d8a3cb0c8d8ee5323064507660eb71c5e38747638ec61d9a003c02d80c9⟩,
⟨214,0x3520b0054827413206b,66,0x8e8925628ac5c84971955927e65528842101621024200ace913e31ce613cc6f188130e261c8c39987030de47b49b48eb71fec3af4b9d00c925fe4e849a595be1dca38bc70e8ec61d9a3b1c9c316e71e58016cc8d991832283b30c821905320e2218c8b1919323c649800788d5157222b806b0633273617e4af50ec5⟩,
⟨214,0xb0054827413206b,34,0x842113e22c63f3406b12ff26d24e18b738886322c6464c8f192611aa2ae445715ea1d8a3cb0c8d991832283b3075b8e2f1c3a3b1c7630ecd00b63fd875e800f⟩,
⟨273,0x1a805802a413206b,38,0x983113e21a83f349b493862dce3cb0c8d991832283b3075b8e2f1c3a3b1c7630ecd00b63fd883f86920cc4195806b19072bd43b14443191632326478c9308d5157222b875e800f⟩,
⟨201,0x4c81ac062011,49,0xc01b6e10b089f184f30e6044483f86920cc4195806b173901923fd8244896500303af4c8395be0e5a2c289b493862dce2218c8b1919323c649846a8ab9115c57a87628f2c00b6646c7728e2f1c3a3b1c7630ecd32306450766000f⟩,
⟨173,0x1ac092011,45,0xaf70cfe1c1c47808da01805fbcbd8177a2f4e5d88bb197602ebe18fc05b80cc019202c0056849800303af43968b0a186038747638ec61d9a6460c8a0ecc1b682218c8b1919323c235455c88ae2bd43b14c93000f⟩,
⟨176,0x4c81ac060010,70,0x6dd8cb3303c3d58bd697b211b42734b378f3e2d0c3278b9d17391ec64b50969159a1f366130c2588891f7c63bcc748fb91d6e3b947f8128f08724e1871793691d6a3aec58519271cb639e8733939b1d7a38747638ec61d9a5b9c55215be2bd43b14796005b32366460c8a0ecc086c6414c838886322c6464c8f1926001e235455c88ae⟩,
⟨183,0x1600a004f810006b02e0160060019,24,0xc2819fc38688f011b416442fc872d110c6458c8c991e324c235455c88ae2bd43b145850e1d001e3b1c7630ecd⟩,
⟨214,0x10e87e02000ff07a03c416e06b,10,0xab015621d8e3cb002d800f32366460c8a0ecc⟩,
⟨273,0x3f01a808003d01d00b8058026012206b,30,0x6a30d5c1a7256507ff8ec723da4e6c75e95be1b465b9c6da0886322c6464c8f192611aa2ae445715ea1d8a3cb002d800f32366460c8a0ecc⟩,
⟨183,0x358170092030,104,0x7ec5a189d50c7c24085b300a903b02d524e7032b002a037459e89f28d392b9252c4ad381110dd82640aaf00d61eba2e2405b98f131cc61d0c2b184531b26368c6c18dd257a4b48b4197392e9607346db0ebb324e396c73d0e6727361cb46d196e71e58646c08382ed06925dc875b805b2f4e5db0bbd17cb2eda5ec0bb817ee2edc06b05850c301b682224772813f0af402c070e8ec71d8c3b3400c0ebd323064507660aa42b7c57a87628436015a6414c838886322c6464c8f1926001e235455c88ae⟩,
⟨176,0x1ac092030,44,0xdaa5ce47b185dd016e3b9409f85b4035815e805819271cb639e873380181d7a641c3968b0a1e58016cc8d8c301c3a3b1c7630ecd323064507660db4110c6458c8c991e11aa2ae445715ea1d8a649800780ad⟩,
⟨183,0x2320fe07e02000d6049,34,0x60e09cd1eba3d5838406e92ee4649c72d8e7a1cce646c3968b0a186038747638ec61d9a6460c8a0ecc1b682218c8b1919323c235455c88ae2bd43b14c93000f⟩,
⟨273,0x2000fe06b02c014009e037,23,0x5fb0383833119e627a01a4872d110c6458c8c991e324c235455c88ae2bd43b145850e1d001e3b1c7630ecd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨183,0x8083c40d6049,70,0xe697d019663d747a80111139a339464f12d925a84b486910f9b30963cf87df18ef1f723fc0947843926d206b038880b72e745ce475d99271cb639e8733939b00303af4adf16e70e5a2c28796005b323630c070e8ec71d8c3b34c8c19141d9836d0af50ec5086c02b4c829907110c6458c8c991e324c003c46a8ab9115c25940580f63⟩,
⟨273,0x6f58280101035817c0ba037,36,0xc7e19a835b06e81eba5d3c7ab0a05324e396c73d0e670e5a2218c8b1919323c649846a8ab9115c57a87628b0a1c3a3b1c7630ecd1e58016c007991b323064507660f63⟩,
⟨183,0x4040d6049,54,0x5f20cae00c031f44e6811119d0055038387052fdc5ec0be0176e2ee05dbcbb902ed035815e860d8e2f1dc002dc7b18eb906923aecc8d80181d7a641c3968b0a186038747638ec61d9a6460c8a0ecc1b682218c8b1919323c235455c88ae2bd43b14c93000f⟩,
⟨273,0x2c00800358140092036,52,0x225a3ee480a8f3c1fe010e49c30ce519d015e80aa05dd0e0e1c1475d8ebd2dce1cb45850c301c3a3b1c7630ecd1b6857a87628436015a6414c83888611aa2ae44570965016002dc4e6956213206458c8c991e324c3cb002d800f32366460c8a0ecc⟩,
⟨279,0x8c02dc0d6049,41,0x13661d6e4a3c71781ac0e224e6c00c0ebd2b7c5b9c3968b0a1e58016cc8d8c301c3a3b1c7630ecd323064507660db42bd43b1421b00ad320a641c443191632326478c93000f11aa2ae445700b7⟩,
⟨273,0x4001ac092036,20,0x19d031f060a8c1302225fb8bb701171320273475d8e1d1d8e3b18766991632326478c93000f⟩,
⟨279,0x4c81ac0a2049,29,0x1c71fe04e1875e96e72bd43b14796005b32366460c8a0ecc086c02b4c829907110c6458c8c991e324c003c46a8ab9115c25940580d22⟩,
⟨301,0x41811904001ac0a2049,59,0x1a08373066215b80e4c38684dc005406e86a305dd020e34e42bd011700f021f82080c1b182a304c00c0ebd320e1cb45850da32dce30c070e8ec71d8c3b34c8c19141d9836d044319163232647846a8ab9115c57a87629926001e02b405800b702225eb8bf7179c2eac5fa8bb69771⟩,
⟨317,0x1ac0ba049,42,0x83695902b264da475b842c251e10e49c30e2f0af417749cd8ebd1c3a3b1c7630ecd2b7c5b9caf50ec51e58016cc8d991832283b3021b00ad320a641c443191632326478c93000f11aa2ae445700b7⟩,
⟨279,0x10602000d6049,30,0xd6012d022e1c14bf700181d7a1cb45850c301c3a3b1c7630ecd323064507660db4110c6458c8c991e11aa2ae445715ea1d8a6498007813d⟩,
⟨273,0x2000d6049,52,0x2b346130c2598e91f7c3adc94784391c5e4da437981ac0e225db808b89d602224e6c00c0ebd2b7c5b9c3968b0a1e58016cc8d8c301c3a3b1c7630ecd323064507660db42bd43b1421b00ad320a641c443191632326478c93000f11aa2ae445700b7⟩,
⟨279,0x2640d6049,40,0x31d23d3c947938626d24e6cadf16e72bd43b14796191b323064507660436015a6414c838886322c6464c8f192611aa2ae445700b717102e2475b8b8602222c2870e8ec71d8c3b34007805b⟩,
⟨173,0xd6049,85,0x7970f4e26404c00d5603e2035826e01ba1a8c639c69c98d82a6421f895e92d208200734ba5979d2f966028bd00f5d1b6c5dc4bb7976d2ed85dc81768107035815e808b8eb71dca24c048f0b861712044409e80b712ca02c021b00ad18600d2458519271cb639e87338e1d1d8e3b18766801c00303af4c8299071b465b9c6da0886322c6464c8f192611aa2ae445715ea1d8a3cb002d800f32366460c8a0ecc⟩,
⟨176,0xf705c82600fc06b,44,0x2d983d74b54812c0b8e35504c80d392ac452c4c938e5b1cf4399c00c0ebd0e5a2c2870e8ec71d8c3b346d196e71b6857a87628f2c00b6646cc8c19141d9815e8c838886322c6464c8f1926001e235455c88ae⟩,
⟨176,0x1f808002600fc06b,44,0x30463d746dd8b882b2c3d3c0580eb51d762c28c938e5b1cf4399c70e8ec71d8c17742bd19072d9e593cb738886322c6464c8f08d5157222b8af50ec5324c598060700ad1d9a3cb002d800f32366460c8a0ecc⟩,
⟨183,0xb904c01fc0ec06b,41,0x18242ed82bc012b89e80b8e0bb04c80d390f8c5588a5883490e5a2c2870e8ec71d8c3b346d196e71b6857a87628f2c00b6646cc8c19141d9815e8c838886322c6464c8f1926001e235455c88ae⟩,
⟨176,0xfc040013006b,33,0x16c92e1a5aa4b8d96bb2b3c02dc0580f162d9e5980b278c0e015a3b34796005b32366460c8a0ecc2dce2218c8b1919323c235455c88ae2bd43b14c93000f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨183,0x6b026012206b,31,0x41600f08d711aee3570b5600181d7a368cb738db4110c6458c8c991e324c235455c88ae2bd43b14796005b32366460c8a0ecc181c02b40078ecd⟩,
⟨214,0x80026012206b,56,0xe0a2e18bf797cd03c63488b058ee00b8e45e08ba113b1a86442cb5980b71fe43ae400c0ebd0e5a2c2870e8ec71d8c368c6da16602c9e30380568ecd1e58016cc8d991832283b30b7395ea1d8a17742bd1907110c6458c8c991e324c003c46a8ab9115c6264c7380b0⟩,
⟨250,0x7f02321000358170028011,42,0xae4968327ca4f787728656095803e8054174b300c5f2cbbd0db62ede5db400c0ebd320e1cb4443191632326478c9308d5157222b8af50ec5161438747638ec61d9a3cb002d800f32366460c8a0ecc⟩,
⟨176,0x40013006b,40,0x1a580aa005380fa05d210d806b18f131ca02c02ee8349323064507660db40e5a57a87628e1d1d8e3b1876699050b682c28083857a320e2218c8b1919323c649846a8ab9115c006075e800f⟩,
⟨214,0x4c01ac0a8008,54,0x3840d222e745ce487b01e1050617286bb8d391a8634b0c938e5b1cf4399c3968e1d1d8e3b186d18db42cc0593c60700ad1d9a3cb002d991b3230645076616e72bd43b142da0b0a020e15e8c838886322c6464c8f192611aa2ae445700181d7a003c7b180b0⟩,
⟨214,0x2600d6011,51,0x27343748c7d2e745ce46740ee508b812b007c17ee300c5f2cbb7176f2eda0aa02e380d605d20d2475d80181d7a1cb4af50ec5161438747638ec61d9a3cb002d991b32306450766057a320e2218c8b1919323c649800788d5157222b87b180b0⟩,
⟨166,0x8c83c413006b,49,0xa61b7243d896617391112006075e8aa42b7c5980b278c0e015a3cb002d991b1ec602c02e38d432d6602dc21b00d6320a6460c8a0ecc1b465b9c6da15ea1d8a15e8c838886322c6464c8f192611aa2ae44570e1d001e3b1c7630ecd⟩,
⟨250,0x8c83f013006b,38,0x6a68f561b72649c72d8e7a1cce38747638ec61d9a3d8c0580d432d6602dc21b00d6320a641cc8c19141d98368cb738db4110c6458c8c991e324c003c46a8ab9115c57a87629772⟩,
⟨166,0x46413006b,57,0xd061a441f9c87b082a12ba25942c88f5d2e9e03e877000a62f605fd8c0317702ede5dc875c99271cb639e87338ebd0e5a2c2870e8ec71d8c5980b278c0e015a3b34796005b32366460c8a0ecc2dce57a8762857a320e2218c8b1919323c649800788d5157222b87b180b0⟩,
⟨166,0x13006b,61,0x155e29503cf0c7396861fda61c896512c91ffe43d8a5887ed0f8c04f805305c71a865acc05b8432086c03582bd0ebb23da4e6c70e8ec71d8c006075e9905320e2a90adf0da31b685980b278c0e015a3b34796005b32366460c8a0ecc2dce2218c8b1919323c235455c88ae2bd43b14c93000f⟩,
⟨165,0x1a206b,46,0xbe8975f079a02941ea06b00c7e339406316412c7e348875b0c6d00303af47728e2f1c3a3b1c76300c901f6593c796005b32366460c8a0ecc2dce2218c8b1919323c235455c88ae2bd43b14c930c0e015a003c76680a6⟩,
⟨176,0x19806b,65,0x7c605d4435c1310d77312c33a06ae11781e78421084090861320557889f11b025fe195831f8096018c32781a48ebb161447b49cd8018320e368c6da1369019203ecc280fe4014a593c76396e7110c6458c8c991e324c235455c88ae2bd43b147fb80a62cc03cb002d991b323064507660c0e015a3b3475e800f⟩,
⟨183,0x13a06b,40,0x2d52420485f913e27444bfc9cd90ac26d261407f200a52c9e3b1cb738886322c6464c8f192611aa2ae445715ea1d8a3fdc05316601e58016cc8d991832283b3060700ad1d9a3af400780b0⟩,
⟨15,0x6b,64,0x1f031e4b9c97cd2af236dcbbe0ebf0180350cb54842c26024c3489f107f1f26195805b80b030a03f9005284af1dca03ec7fb8e2f26d20298b279660181c02b4796005b1b461cb4b7395be1b68641c443191632320060c8f0e1d1d7a649800795ea1d8a3b18c8d991832282c287668ec71d9823544570ab9⟩,
⟨91,0x11083d01d80e807283341920a4,2,0xa23960d⟩,
⟨165,0x11083d01e20e807283341920a4,2,0x2d9681⟩,
⟨166,0x1a6ece8830016c039,3,0x27584e38b50⟩,
⟨173,0x19d012583c81d00d80548264114010,9,0x11b3253210e421b15be2dce6410c829907⟩,
⟨176,0x4522210d403e41e40e805e02e01640a90520250110087,5,0x170721be5c6c8af12e3⟩,
⟨183,0x36fba6ece883e016c039,4,0x13ae3abc4e3800f⟩,
⟨198,0x1a80cc02f41700b00548280132087,6,0x842113d22ba4c24a300ff6⟩,
⟨201,0x358e0e106d0364132078,3,0x3cb49c09388⟩,
⟨214,0x6c01e00b105702b0150099,3,0x4a68a451282⟩,
⟨248,0x13307801c20db06c0324140060,5,0x16451c064f189cd8e26⟩,
⟨250,0x11488901c20d706a032415a0a004d826412208f,20,0x25c04bfcb0a161f273845c889d101122163db0c4c988f26f247b4b62985330b253dc8c412cb⟩,
⟨250,0x8901c20d706a032415a0a004d826412208f,24,0x2c28587c8b9113a25c04bfcc4d989127383db8933933c215c451cc2700fa259646209bc91ed2d8a614cc2c94f7⟩,
⟨251,0x12587e82020fc07c83dc1c20da06b83441920ba,5,0x16452abc56c4abc9702⟩,
⟨273,0x19ba0708284132010,3,0x57a821c135a⟩,
⟨279,0xda76c843320fd07c83c81c20d806482e0110087,3,0x3f68b809661⟩,
⟨301,0x6eab643a6c11806a01e40f105c02c0152088,3,0x3f28a690f8a⟩,
⟨317,0x37520fe07e01f00c204101e00e006001f,4,0xd3a5ec87a80f56⟩,
⟨318,0x7f02000fd07d03c41c20cd,2,0xb3f967e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨319,0xc803c41c20b00500244118087,2,0x80592d7⟩,
⟨340,0x6eaf5920fc07c83d01e20e8068030416008003f81700b203c,10,0x69d0dac159236f076a95201b36608cc960f57⟩,
⟨455,0xdd5eb241f808003f81b00b803c,8,0x1a74354c6d60ace1b78608cc960f57⟩,
⟨340,0x1babd6489281f80f907a03c41d00da068030416008003f81840bc03c,24,0x14881dc03b6955e139a6398c45870d2dfa6368c6e96d102a854bca9017f232583b540e38d551af23d5cad415fc⟩,
⟨461,0x5f810007f03d019c0bc03e,3,0x39f05760aed⟩,
⟨475,0x23105f02f016e0a8050024010c03a01c00a004001e,22,0xbb9027532580ba427299260a7a15e8c8f11e723d264643491907322c1fec3ed84171edc0d10c31185c⟩,
⟨483,0x6b243f810007883941c209d04001e40b0041,6,0x9f713ef16d839bcc8f0f07⟩,
⟨610,0x8902000fd07d03c41c20bc058828013a090,9,0x1209261a4888ae5013e306c6164c7913ef⟩,
⟨610,0x11204001fa0f107082f01620ae056028013a090,14,0xb4195c924444c3490692df2768474c13113ef23e460d8c2c98f2⟩,
⟨841,0x36460fc07c01d80b0041,6,0x5ba98161eae64b07969926⟩,
⟨1013,0xd9183f81f80e103c8160082030,28,0x1c4c1d345d786cb11ce2bf05670ad11cc427347270a351df829d45ba8a781e202a2cbd91816304664b056b8b9a1ebc3d5cc93000f⟩,
⟨1068,0x1a6ece886783380de06e030414009f04e826812208e,5,0x13fc244a494890693dd⟩,
⟨1080,0x2000e106082f81780b8058027c13a09a0488238110061,7,0x44bcc220e3c31144e30a0c92aa⟩,
⟨1173,0x375210107083040fc07c,3,0x3d40afd95fa⟩,
⟨1180,0x19c0cc06401c40c2051,3,0x303468b0c1b⟩,
⟨1196,0x6701aa0cd05e028013a091,4,0x24124f889131305⟩,
⟨1197,0x8741c009804882180c0037,4,0x14763da46f20e20⟩,
⟨1198,0x19d011885001b60be05b8264122087040010406e030,10,0x32c86560d14409cc311850320e57a8b739080⟩,
⟨1312,0x35380c80540044012005,4,0x1816203c0398072⟩,
⟨1338,0x1b230f804001e40f1074033c19a0b0,4,0x2e165a40a929528⟩,
⟨1345,0x34dc0a80480124012005,6,0xc839905101a10d803c0073⟩,
⟨1372,0x6c8c0e404901b80c005200a,6,0x42483282f3264b0c93000f⟩,
⟨1413,0x3f010007c83cc1d00b8,3,0x5694b9f173d⟩,
⟨1432,0xe084001f20e806c0280132086,55,0x3d9cb011204287a585471d967c17504e54929140f1c4c47a8a4496362abc3df0b82158225b644fc8ff971b261a51a0b6795f22b3e564cacf159831166174c2318ea309a60c0c38988e31306110c45058531cc62209b491e023c247f87b48b542bd44e6c7bf1886⟩,
⟨1501,0x67441900a804580dc06000a,4,0x65448043fd800f⟩,
⟨1640,0x6b244940fc07000f8060020,8,0xda26498711191e13ac2734b7e8b54⟩,
⟨1644,0xd403a01ce0b805b82c01520a4,2,0xa1e947f⟩,
⟨1658,0x8941e80d805e02e016e0a40500264128037,4,0x14804b9096d984d⟩,
⟨1668,0x358e0fe07e03c013206102080dc060020,6,0x4f406d11ebc3b9471789d6⟩,
⟨1669,0xdd503c0120070,10,0xc83990e320a645021b191809603b94753800f⟩,
⟨1709,0xd36083407803801800a403a011,4,0x6aa042004a001b⟩,
⟨1762,0xa083cc19003801800a4048008,10,0x60702b22e8e5e54bd70eb4325664b0bd9000f⟩,
⟨1769,0x6ea846010007c83681b00b00548280132087,7,0x42807930fc91e684da47fb18e9⟩,
⟨1769,0x6eab4d823007c83841b40d805802a4132010,39,0x5890b65821a29a055789658fcd20244ac421710331f3261c8c21984d309c2a8cad89152158c56f89cd95ea2e0457e4b8086e931de625400e001b26d24d747fb0f8a086c6414c83990e⟩,
⟨1769,0x1baad3603e41c20da06c0264050010,13,0xfb730e861403748803086c6414c83935d321c3fd84078f8a⟩,
⟨1772,0xd3608c41f20da06c0280132028,32,0x2e0e5a98b9f93930cc220485d415ea0d245338a681309260e3edc58b11521f783ec88578f8c0ca646b8c3a185630a0641cc87100626d23fd84078f8a⟩,
⟨1803,0x23011088742000f906d03601700a9,4,0x2b205b2cb5d14ad⟩,
⟨1809,0x1e60f007002040fa041,4,0x1dce387c5c88b88⟩,
⟨1831,0x7e03e41e60e907002a4102041,8,0x170c377c7510f570e223cd0a6a000f⟩,
⟨1833,0x69b02200c004801c409200a,14,0x28849905d6119021b001b320a641c54e15be158c57a84af990e⟩,
⟨1835,0xec03cc1d20e006c82a40e0060,3,0x3b9ca660e1f⟩,
⟨2011,0x9984960f306882440e0060,5,0xe1f1dce4b6096c973f⟩,
⟨2029,0x27f11803ec1e80ec06e03681780ba,7,0x5724ba80f3a1e723d38c7798f5⟩,
⟨2030,0x1e60d806402980f0048,4,0x17f8302cc8c9743⟩,
⟨2031,0x33a024b0b0038010006102c013c09a020,6,0x31f86b00cde1c1c3828ca3⟩,
⟨2222,0xd3603c41c00da06482e81600a9050026c122088,5,0x1871296e3e647c512cc⟩,
⟨2261,0x3757a3e0ff03e81ec0f1040810407e037,8,0x2a3857684600f5e11902bd05800f63⟩,
⟨2261,0x3757a3e0ff07f01f40f607a03c418008102080dc060020,14,0xa8195cd11343d5c4518ad715bc1b3046a97b232583d8cc8789d6⟩,
⟨2301,0x6eab6420f80798380102041,4,0x170e387c7961926⟩,
⟨2323,0x3681b20c904c82040e2041,5,0xf2d1bf42e40717937a⟩,
⟨2323,0x3c01b40d90648264102041,9,0xb871bf43a7c773891318104de8631800f⟩,
⟨2324,0xcd109283f81d008e04001fa0fa07a03c01c00d80688324152099048023810e041,17,0x21a309c4428853928903645a006e595ca2b9a3fdc00e00182ba057a8aaf16fd⟩,
⟨2324,0x36fdb21d3609282000ff07e83c81e00e006d03601920be05c02a41320870380104060020,40,0x26023eacb53907524a061cc3fa0fc8102456f448a03f3014834887f218f2315a436c21b0fc21f8243782b58ea010fc179000c0ff72eca5dfcc960ea7320a641cc8715ea21005578b7e800f⟩,
⟨2324,0x36fdb21d3609281e40f0070036819209904382040f2041,30,0x819129a086c0370437080f12285578397094117325bf470b95ea1ec6244c5c38f5e173000607ab8b972f3264b07538b90320a641cc87000f⟩,
⟨2352,0x1bd7da76c8758da3e13f03fc1fa0cc03c81a00c004401800a404e024,11,0x1e0473608a8111c39643d28774139a328070d9799⟩,
⟨2447,0x3757b7ed90ebcb58c27e125867033419007e83c01b40c9054026412208704081e40c0041,35,0x442c6af10281aee4e708271292126001ec3e182b70f2c3d78754886e17302e40489883e02ce0060415880f27362a8c56315be2f3264b021c84af321c6450c8c000f⟩,
⟨2448,0xd79092c1fe0fd07903681b00c905d02dc1620a60500264122087,29,0x16142c3e45c87f2129224ca4e70109940c2216430cabd16b31abc35dc7fb801c00304e6c8401891313646d4803185130966160c2610a7⟩,
⟨2447,0x6eaf643af2d63092c1fa0f207803681920b7054026412208704081c80c0041,51,0x22383d28380139a328070d9037132001c03e182b70f2c3d784318b921d3e263c9ba8f631df220f80b380181056203c9cd8aa3158c56f8bcc992c236a40187dc936430a2612cc2c184c2d0c3e588538439095e6438c8a19181fee244c840000f⟩,
⟨2323,0x3757b21d796b184960f207803681920b7054026412208704081c80c0041,25,0x159f2cc23a7c7af0ea9172e2e685c88f57131e63a4c2591b5214e4d907b18913200c3be421c84af321c6450c8c000f⟩,
⟨2447,0x6c881f20e006d0364192060,8,0x1a6835946a60d9c2d5a5924b258e23⟩,
⟨2565,0x33a011c08003e41e40e806c032414208702d8104030011,17,0x363012813c832b107026a05578af5055b1b6800602310fda1fee4da42bd1907⟩,
⟨2569,0x6bc82000f907903a01c00da064830016e0a104d8264120087,15,0x430cabc93ab31c85ab493f959e30d04c0497f930d2af641c09bd1369⟩,
⟨2612,0x6bcb58c11c08003e41e00e80700324132095048021c082020,28,0x2c7a32808bc1133315c6264336910b017e19a8c738d452d5a1958acf130125fe4c3400c0ff726f44da421b1905320e6438c8a1918⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨2565,0xd91092c28013608e04001f20f007403801920a10480180082018,48,0xf4a2238280880f114625f88df86cc1aee4dc83528d5e2d5a1a488420571266014f489f0a3413ac273050484831546367056315be175e5b9c9cd900608c43f687fb9369140a10d8c82937a0af4641cc871914323038846f28e1f⟩,
⟨2643,0xda76c8828013609404701f20f007003241420900408180082018,32,0x1ce641ec06c1307101e41c084010b62abc27345d2135812825bf4af50a051c3e00606f296611c4a4de89b4857a1ec610d8c829907321c6450c8c0e21⟩,
⟨2716,0xce806601f20e00648280132087,7,0x5bf4aaf115221543fdc9bd1369⟩,
⟨2643,0x369db220a004d825011c07c83c01c00c90408180082018,19,0x12bc529843915383f687b18e1f2cc238947fb8de526f44da42bd1907321c6450c8c0e21⟩,
⟨2745,0xdd5ed3b64424a07c838019209904882000c0041,51,0x1a286ce06b11abc2bac4f10ae019ec55e484009e819ce3d5c739955e139a4140aff8bae1f305bf4aa415ea305464b0c2e984b3086613878b0f5e2e9a56747f718e8309e3f6854e0439095e6438c8a19181c423fdc6f296611c4a387c9b4937a⟩,
⟨2800,0x1af212588c043a1c80c806302020fd07c83dc1e80f207403681920b70500264122087,16,0x2258512c89193e82dde40706bb93712c2045e86af16a32af256087fb937a⟩,
⟨2745,0x6eaf69db2207c83c01c00c90488180082018,62,0x290850b0d0025f847109e813982bc036c08252bce36706da0ac62b7c2ebcb7385f9157220f87af080f2e9a3c5882f159d31fa63a0c4c9872308660d47f70fda30a06134c27984e3098612c54e0439095e387cb308e251fee37949bd13690af4641cc8719143230388452997b22f4c5e64bbf992c⟩,
⟨2807,0x69b049614008803c81d00d806482e01400990438200082011,17,0x99408b027305800d220d8e1b782418aa32158119056315be175e5b9cc870ff7⟩,
⟨2807,0x1b4ed90e9b028012808804041f20f207003241400990438200082011,22,0x6c0493101e39cc4e68fcd2d9c5bf4aa40af731d061c87f7184f309c2a7000c190e2cc23fdc9bd1369⟩,
⟨2807,0xda76c874d814009404402020f907903801920990438200082011,14,0x3e9883e0d8e23d036c0483158c57a85d2876d15ee6438b30937a⟩,
⟨2565,0x3757b4ed9103e41e00e00648180082018,39,0x19642498692216c1958aaf09cd26aa4d609a816fd2bd4281454e0fda15ee10d855c8a5326d24de87fb857a1c3e3794c829907321c6450c8c0e212cc23894bb2977f2f325e98bd9192c⟩,
⟨2565,0xd9103c01c00c903c01c00c0041,38,0x38b8124026e203c88a01a02abc2734b7e95ea1fe45b9c5bc898f1b3616ec2f20a052ee45984c960e9f1d523a9c71290060030379477c8dde1c3e6414c83990e32286460710800f⟩,
⟨2643,0xd9169b01f20f206d83641920b805b824410e07102080dc062019,34,0x52216db2db225309ee840d0cac043828d869231d244508e211bf21bc221c38b895e113c230c4b2900600306414c8385e40b68366cb2995ea2dce64382578ff2⟩,
⟨2745,0x6f5b7521f80e005001f20e807003041700b7054828012208702080dc060020,9,0xf560d8a5d2c7ae8a442834411895a06c8⟩,
⟨2807,0x1ba9d3603e41e40e8070036c1920b805482601220870388160082030,36,0x2ad23d587ae8b91172419645d2040d15721b20bd817702ee4639c0d006920e7861c83fb91142568417886f087e200c0060c8299072bd42734aaf16fd2dce64382578ff2⟩,
⟨2808,0x1bd6dd4ebd33a012906d83581a80b7048821c0b004101b80a403200a,34,0x90683b027d800847ab0bcb1aa6616026413a027ba61782978d340e381cec822807f03040a340d003192ee05e5cbca19070bc816d008395ea2dce059c00c02ec⟩,
⟨2643,0x36440f907803801920910388180082019,37,0x8210fa387457c0ef8325804dc4078af714a60d40c8b1919323c387c7118dde3246389400c05e41b36594cb2596491c2e2734aaf16fd2dce263c2dd8de5321c6450c8c0e21⟩,
⟨2807,0xda76c8425007102080a4022005,3,0x21dc06d048b⟩,
⟨2808,0x6f5b753a6c0a003e41e40e006d827c13a08702080c0050020,23,0x5728c7815bb21a24fb0ba58f560d8a3d74864881221a64f44a02955e27ba1b20af509cd2dfa5b9cc87080f⟩,
⟨2826,0x6f5b753a4012505001f20e807003241520a604501c408203b01c00c0050020,15,0x55d47ab158531d22e447ae91bf17241f2c36508cb114457a8aaf16fd⟩,
⟨1102,0x1b2207c83c01c00c90388180082019,63,0x5a01c108870724347c1e903d300780ed0585051b0d4a1a4857c10de101e2bdc70e97b02ec45e58c9606562ee05dbcbb6976c2ee41138174848b0e662de421b0a532abc2734b7e96e7131e594c6cd85bb0b6817906318350322c6464c8f0e1f3246389480300181bca6448c829907321c6450c8c0e21⟩,
⟨2447,0x3e41e40d606a03241820b7054826410e041,7,0x3f008808fea29802e7c7fb937a⟩,
⟨2643,0x10a01c80e204101b80a4022005,7,0x393042e80d801b45e5c245800f⟩,
⟨2808,0x69b049412807c83c81c00c904c821c0f007203881800820370148080022008,38,0x6a781b21a7c13282790a9c17222b608380fda05481b8cc960e4b1c3a1edc42e8e9a15ee0aa406c00da1c4a641cc870ff726f44da424589d62bd45578b7e81672efa294c00c000f⟩,
⟨2808,0x34d824a07c83c81c00c904c824010e07803901c40c004101b80a4040008,40,0x22ea3488c4c8bd304d4639c01d80942b3c19589868fb020e03f68b3086c81c3a5eb8c9617952f285e6457c19231c4a3fdc9bd1369091657a8aaf16fd02ce5d8c5298436320a641cc870018⟩,
⟨2447,0xd3603e41e40e006d832413209004381e00e4071030010406e00a,30,0xb6f12df218e6160c2e93dd25fe4e80a02984c30961cd439b04620eda2be0175080f131e5578b7e95ea2dce5b14b5b937a086c6414c83990e⟩,
⟨2808,0x69b04940f907903c01c00da064826412008703c01c80e206002080dc052008,37,0x12892c4a41c48bd16a325c655e4ac10a4c2b3a42b07f7165e31d262c0c4d93dd25fe6130c2591b221001cd4231076d2abc2be0b7e95ea200c3fdc9bd1369086c6414c83990e⟩,
⟨2826,0x23007c83c81b40d80680324110087,2,0x7f2165e⟩,
⟨2955,0x6bcb34421504c82540820240100044010005,11,0x2f2801200bf0cd402506a2865626024bfc279177d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨2808,0x6c881f20f00700324120078030010406e029,56,0x22e46264b06137027445ab493f8571266044f85c58fac30d06140585110a1940339c25004a21a44367002884641b6856f85d7939b15f05d8c52982ea02ce00607fb937a26d2122c21b1905131e15e82271907321c2814c8a19181c4237786f28e1f06a06458c8c991e⟩,
⟨2957,0x69b04960e806b83241700a9052027c12c088043810407e037,11,0x4940c37901722bc230057b08c815462b18adf190e⟩,
⟨1284,0x37adb4ed90ebcb58c13608e04581f20f207803801b40c9054825412008702e810407c037010007803a018,36,0x145a39cc28210df0f863f088a48f5d1fb85d3c6500f5603fe19b4339110b1af03514b568a342602648c00e00181fee4de89b489d6298041fc349057a320e6438c8a1918⟩,
⟨1284,0x6bcb58c24b07c83c81e00e006d0324152090043818008203e01b80c003c018,43,0x19b46500d381fb835dc7ea8fcd30e46140c27113e0a08031c70e977a2ecc5e80c9617ad2f585ec83660e2500303fdc9bd136913ac53002320436320a18fc34015be175e41fc349057a320e6438c8a1918⟩,
⟨2612,0x11806641e40e806482e01520a604b0238110087,7,0x3f54c390213309c612c00e0018⟩,
⟨1284,0x35e5ac612583e41e40f007003681920a9048021c0c004101b80c003c018,26,0xb568b8d26024c1889f0a34202e45244600af61190141083f86921fee4de89b4857a320e53005518ac62b7c6438c8a1918⟩,
⟨176,0x35e424b0cc83e41e40f007003681b00c906002e81700a904e8250110087,23,0x51600580fec27bc3578aa515e71aee3f50ba68fcd2b1463f4c4c98721fdc3f68c28184d309c6130c2594c0⟩,
⟨176,0x364424b07c83c01c00da06482a412006002080dc060018,56,0x29c44958a2b13f32e424b8caa518812e9a5c24c38987030de56289b88fc820043e346bb96bb1abc5ab48401016210815c49d113a1227c2a7005812ff0cac198835c85041b382a8c6da0ac62b7c2ebc9cd8e1f200c3fdc6f2937a26d215e8c83990e3228646071094c0⟩,
⟨176,0x36440f9078038019209003c0180082037,33,0x1094174a5520a550fc22abc5bf4af500b02980203c57c098f06a06458c8c991e1c3e37787fb8de526f415e8227048b086c6414c83990e322864607108a05⟩,
⟨1284,0xd3603e41e40e0064826410e04101b00c0050011,37,0x139c25fe4ea889f0a9c14680fcc05217622f5e1b787b18d221600614ca550fe40fa63f047e110de2980203c00c0ff726f44da484009cc27365b9c5d795be08c85bf44e6990e⟩,
⟨2447,0xd36092c4600f907903a01b00c905b82a011008702080e0060011,14,0xbd817630db011607b18d222afa3f90b73846415462b18adf190e⟩,
⟨2447,0x35e5a6c12583e41e40e8070032416e0a804c824010e04101c00c0048008,20,0xdb05ec07b18b8b141246c08da898f200c00607fb937a27365b9c5d78464086c6414c83990e⟩,
⟨176,0x1b2207c83c01c00c904801e00c0041,38,0xc9617991c3a0368b308e9a131e0ba80b3883e10fc14106ce0db42dce5bf44e609cd0160122c21b0350322c6464c8f0e251c3e00606f299050af411385029907321c6450c8c0e21⟩,
⟨1284,0x36440f907803801920990488180082036,37,0xaf01b38579c6da0baf2dce5bf44e609cd309660d4c26184331326138c7e984d2e9a56747f70fdb31d0613cb2f18501c3e4de87fb9369153810e4257990e322864607108de5⟩,
⟨2447,0x19d0125880033410107f03c01c00dd06d035413c041,6,0x9f415e7273856f85d7939b⟩,
⟨2447,0x19d007c83c81e00e006d032416e099048821c082037,59,0x4e3891811bd279e5b74973111b24ae57c87d195482bd4263c80e104222f44dc498096842d465a145278a492af25608ac18a4c200c6174c2898bc31a663a8c25983531706130c219899309c63f4c26974d2b3a3fb87ed98e8309e4da496492ca1fc859789bd1850153810e42578ff7⟩,
⟨2569,0x22c11087d83900fe07b83d01d00dc06c03241780b805b02c81500a004e8264122087,12,0x221645d0aac94642e28513c91292e624124bfc7fb9858⟩,
⟨2447,0x19d007c83c81e00e006d0324150099048821c082037,46,0xa40947a249a40a0b63910b2ab240a483f901127382824aea154a2b6056c4adf139b259a5bf4aaf098f1fc86130c2e985130d26378c75184b31326138ba6959d1fdc3f6cc74184f2cbc61409bd0ff726d22a7021c84af⟩,
⟨2569,0x12504041f20e003901c40c806002080dc06002900f8074014005,9,0x7731ba8022037186571ec620f80b3800f⟩,
⟨176,0xd9103e41e00e006481e00c0041,71,0x495c80991bd27a64b9897f865614121a28b428a4914984200828155e175c3e8c73795481f305bf4af50fea2dce5adc4c785042e9a56744af080f1fdc3f6c82f165e31d061c8c219858306a634cc2e9850309e6138c26184b153810e425780b026d24de87fb857a089c0d40c8b1919323c387c6ef100600303794c83990e322864607108a05⟩,
⟨1102,0x6d3b4d812807903a01c00d806a03241820b7058026410e071030010406e010,14,0x73997140ee6059c7f5095e101e429c2120e2500303fdc21c990e⟩,
⟨1284,0x37afb4ed90eb181f00c905802a0140096048822010e08003901c4082037,33,0x101519ce08486768d221234243873484cf110e0de888607a50f8601c003a0e591ce61e5815b877310c6059c4af080f00380060c8a19182f3260244eb000f⟩,
⟨2447,0xdebed3b643ac607c03c81d00db06c83241700b704c824410e08003901c4082037,36,0x25923280890009c07600da4443889e1186196432b865609e4409c836069220083ed088a0504200c0060c8299072efe5ec87fb8439095e4a68af516e7321c6450c8c1080⟩,
⟨1102,0xdd5ed3b58c0f807903a01c00db064826412208703901c40c0041,42,0x83e13071ce641b03b98167309a61ec40798882288468ca0d156e2ba03d785ca8b9212823d8c4c7844e210055784e6929a2dfa385caf516e72d6e389480300182f3264b07fb8439095e6438c8a1918⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨2447,0x6f5f69da6c07c03c81d00e006d03601920a804c824410e0720388180082037,41,0x369204a1cb87b1890e1a4455788560e692dfa385caf504cf158c221c814037a22181e943e1807000e839647398796056e1dcc431816712bc203c71280182efe5e64c048439095e64384eb000f⟩,
⟨2569,0x69b01e40e807003681b00c90548264122087,5,0x10a120bc10e4257990e⟩,
⟨1102,0x36440f0074038019209904881e00c0041,44,0x120659c065009061226339cb4312c91a4436707cb10ac1b68429c84013642dfa27304e68863131e25784078a091bf4113821c84af321c6450c8c0e21140a64b07960e251d663bd80580e1f1bbc3fdc6f2800f⟩,
⟨2447,0xdd5e9b01e40f00740380192099048021c0f0072038810406c028,40,0x25fe49fc89f1147280428d07af03f31724029036f0d2230ca2c007f20fc10fa645242320bf9175e5b9c86f10802dfa27304e68c6300305d94bd9192c1fee122c21b1905320e64389b1880f⟩,
⟨2800,0x34d811007903a01b40d806482dc15209904380c0040011,17,0x12502d4661bc9808fc0227c28d01f980a41a443f907e110de210000607fb9363⟩,
⟨2808,0x6bcb4d824b0a003a01920a904c825812a08702080dc060020,16,0x171a1b30349066a0cc45ab432b130125fe4c18c83990e1fee4d8c4eb0baf⟩,
⟨2957,0xd36092c2800a70438104070030014008002200f,11,0x1a0036603d215ec1f404078baf15462b18adf190e⟩,
⟨2612,0x35e5a6c12585001e40e806c03241520a604c825811c08702080dc060020,6,0x51a113e22922be07fb9363⟩,
⟨2808,0x3757b2207403801b40c904c81c40c004101b80a0040011,41,0x10021aee3f706af03d8210c15c451a0b8d07e602907af04941724367037886c71b682ebcb7e955e15e037e870f90060030641cc8717652f6464b02f20ff71bca122c9b1880f3228646071089d6⟩,
⟨2975,0x3757b2207c03a01c00c905082640e206002080dc050011,46,0x83e17092aac57d0ae516e41ebc2e545c918f10cb261d0c3810801b961a488b390ea0cac55780d9135517464d609a80ba52dfa57a8b738af80eda389470f8018320e6438bbf97b232583fdc6f2848b101e6450c8c0e21⟩,
⟨3095,0x6eaf643a6c11808901f00f2070036c1700a004081c4082028,23,0x5c24afa13b727844e40aa8081228345b90ab715d01ebc2e545c90f632bd45578b7e96e7321c6220c7918f8⟩,
⟨3098,0xd3605001fe0fd06d82dc14009904b022010e08002080dc060028,17,0x6590cac1a488a190c92aa0204884896e42ba05804c83880f2adc57a8b73990e⟩,
⟨231,0x6f5f4d808003e81c408203a01b8080022005,8,0x1190221c36580e715ae5ec824589d6⟩,
⟨231,0x6eaf6440f8074038019209904b01c40c004101b80a0040011,46,0x9d988122a904b7ca340fb427d81f9084492ff0cac11404f40f5e183457407ab80e70d94305cc791859213e4278aaf16fd2bd45b9c57c0e251c3e0060c83990e2f6464b07fb8de509164d8c4079914323038844eb0b9f⟩,
⟨3095,0x69b01d00e005002641200880438104050021,19,0x4e7c93c88121f684278835155e27ba4bfcb7e95ea0e6a1cd82320436320a641cc87080f⟩,
⟨1102,0x1b2207803a01c00c904c81e00c0041,32,0x2abc5bf484016e701ce2be060b8b9f131e2bdc21b044e00306414c83990e322864607108a051d663bd870f8dde2f3264b079600b01c4a3fdc6f2800f⟩,
⟨2447,0xdebed3b643a6c070026410e07102080dc060029013808002800c,25,0x369204a40acaaf0f632dfa57a83610ac6110e0de872c87a50ee65dfcbd90167086c6414c83843915ee5e6400c190e⟩,
⟨2447,0x1b22078038019209903c0180082020,42,0x6ce09130db036d0b7396fd139827344c797b20ee210d857b9905320e643803a0070056e2578502883e02ce203ca610eb31dec387c6ef191432303884bcc992c1e5802c07128e9a089c00606f2800f⟩,
⟨2808,0x1b4ed9088c043a0f207483601920b7050027c13209104380a404e009,9,0x3071ce65c247c8102820223fdc3e19080⟩,
⟨2975,0x1b22078038019209903c0180082036,73,0xca4121e32804688433110e3d5c45188e511c44bfc308139c0d242be0673985112263e58c258d9c1f5845485fc8db4158c56f85d796e7273617e484013642dfa27304e68c63200c5ec8c048ff7056e1dc474d083e02ce257821b1905320e10e457b880f29841138bcc992c1e583acc77b00b01c3e377850280181bca3894c871914323038844c7800f⟩,
⟨1102,0xd9103c01c00c904c81e00c0041,48,0x21001410aaf072e25345bf4af50ac6110e0de872c87a50ee62e7c4c78070087210d83b882b715ee059c41f095e101e530874d044e1fee00606f29905320e6438c8a19181c4228147598ef61c3e3778bcc992c1e5802c0712800f⟩,
⟨2447,0x364212807c01c80e20410148064014005,7,0xadc431882a05d8059c2da000f⟩,
⟨2975,0xdebe74049421d07903801b20c9054826010e041,20,0x2c503ff41099082202243780d0155e139a4a38b7e95ea200c00707f901b01b365dc800c1907⟩,
⟨3106,0x34d82670a003001740410180080032017,6,0x34006cc0a3614d44e685b4⟩,
⟨3113,0x1bd7d7969b049621d06482a413008702c010406e030,23,0x2bd836612500d003578808851b0b2a0680bd901b0175e56f829e84b10e805dc82da01070af4641cc870018⟩,
⟨3115,0x8841fa0cd05802b4152091,5,0x1213245053f4a7d1456⟩,
⟨3113,0x1babd7969b049622d11088741920b0054826010e07102c0104060024,36,0x11340e00615967018fc5a1810e90de139830a46110f5e17222e4836c001c2f6406c03788baf321e2a8cadf0ac60a7a12c43a0010700300ea02da057a320e6438bb9192c⟩,
⟨176,0x6c881e00e006481e00c0041,46,0x4af8c29063836703a00db4175e5b9c5cf987330e061bc87714c22964200c407898f0360366c2dd857a089c5e64bb90eb332583bd879600b0140a0d40c8b1919323c389470f8dde00303794c83990e32286460710800f⟩,
⟨1102,0x34d821d06b83241740ac0548258122087,5,0x125020264704a6e1006⟩,
⟨2565,0x358c266125888443a0fd07b03c81d00d406483001600ad054825812208702e8154032017,34,0x96713f21fbc26ec86f15001398484c28d92250c6618fc32b066d194030aca7d19071fe417e49cd98913136526855195be158c6438c8a191830f66204a769456⟩,
⟨3113,0x50018007d03c810405e020,4,0xd802e5c56b8a8b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨2565,0x6eaf6fdb21d63092c1ec0f2070035c1920b0054825812208703c81600aa0440208080032017,31,0x18fc336851b194027346158a051eae30a444388b2089c61c0c37905e1d401be826e97b23258041c00c0baf2b7c2b18c87191432305acc6a9000f⟩,
⟨3116,0xdd569b01e00e006001e40e80720300160082020,13,0xdd41cc629d453e18122f5c2e4037d8ea71c4a3cd0545800f⟩,
⟨2565,0x1b2212583c01c00c904c02440c0041,39,0x281403d8803101e12c414681862ee464b06160d522d884cf469c0d5e1b381d006da0baf2dce389477c8dde1c3e2a2c08380181b3635b02dd857a320e6438c8a19181c423794058000f⟩,
⟨3116,0x1bd7d3609281e40e006c83241300910438104070020,19,0x4178b21986f1ffa2e7c808880f034005649471772200c0060c83990e1b3657a84e696fd⟩,
⟨3116,0x69b04940f20780380192098048821c0f2072030010404000a,37,0x2132c5061bc7fe90eb21bc404429e8803101e068018c84b102b227fc5c80e1d1d4e64b06160e25200c007054581070030366c2dd857a320e64387f915ea139a5578b7e800f⟩,
⟨3134,0xdd569b01e40f007003241820b7050025812208e04381e40e406002080dc03200a,23,0x84cc37962821d63ff486f0803101e263cbcb1813140638747538e25200c007000c0f341b3616ec7f9000f⟩,
⟨2565,0xd9103c01c00c904c02440c0041,38,0x82f164330de3ff45cf880f026e64b061f10820e2e1cbc39e076d185855784e696fd2bd428141a819163232647870f8dde200c00600580d9b0b7615e8c83990e322864607108de5⟩,
⟨2565,0x6c881e00e006482600c0041,30,0xb7e89cd175e280c37d8e1d0d0a6050bd8192c2ee05dc83998b79140a366c2dd857a1c4a387c6ef10061bca641cc8719143230388479a00b0⟩,
⟨2975,0x1bd6dbe6d3b643a6c12506a02800db06482e016e09904382000e204101c00dc050011,28,0xcac11409e989e830963d74c2c906a2b084278983170f175020485d0914822bc3f4c8771923320e64387fb95ea21004378a61080f⟩,
⟨3116,0x36f9b4ed916c874d824a06c832416e09904381e40e206002080dc040011,34,0x31c835d0cb20d683350094021019587d8184f30e62e7c3610af72f625e58bbd18153028604cc089816140637e86cd8018320e64385458ff72bd4385c5c8048b⟩,
⟨2975,0x1bd6dbe6d3b643a6c12505e41e40d806482e016e09904382000e204101c00dc040011,25,0x6590d2419589aa8fb0228e613cc398b9f15e053084078af72f625d88bcb181530260060c83990e1fee57a8840048b⟩,
⟨3134,0x19d00cc05001b00c105b8264110087040010406e030,8,0xcb21a4832b13551f60451cc839080⟩,
⟨3135,0x369db2112506a02f00c905b82a413208704001e40e2038,11,0x2a187360e631e2c39788a40fd3298443787fb9080⟩,
⟨3136,0xd36044021c04101f80e806e0300100044010005,6,0x4a888703dc1a94464001c⟩,
⟨3167,0xdeb6eab69dac612505e02800e006c032413208703c81c80e2060020808002200a,56,0x19404f9404b0098004206fc6ea055d1eac28ac5b58ad709d81b743658c4026a01958bf0175d2ec60220bca02ea14a62bdc4318167101e30fcc39184e187c1b086319923200c0060c83990e3228646079a0a8b0bc83fdcaf50e172abc2e402458a03139a5bf4712800f⟩,
⟨2975,0x37adbaad6309281e40e006c032413208703c81c80e2060020808002200a,58,0xae516e4171e3c586e596c022824c340d90ba317484d605d29714227c451c880984f31ea638cb6296b730e645245780c3f298443784078af72ec45e54bbd17af2f5c5eb462f8b9f3246389400c1907321c6450c8c0f3415163fdcaf50e17139a4200aaf16fd1c3a3be05c8048b⟩,
⟨2975,0xdd56c884940e006482640f20710300104040011,34,0xc390c3f309c203c61f0af7302c5ec8bcc8b9f1858122c1a81916323264787128018321c6450c8c0e2115163fdc6f295ea139a5578b7e8e1d1df0377870f8b90⟩,
⟨3116,0x1b4ed9109281c00c905482640f20710300104040010,50,0x6a90c7402a2053025d009c013a18101b4897d0dea1a94bd8977a2fc619a83491815302213c832b11141b64280c8360fb01bf4366c7da042429843894803001815163fdc6f289cd2abc5bf421c929a086c6414c83990e3228646071095ea⟩,
⟨3135,0x13385e42800800340104070030014809004000a,11,0x1b2c19d07ba0f4a1dc4bcb181330222734aaf000f⟩,
⟨3167,0xdeb6ea734424a0bc050016e0a004c824410e08003c81a00b204101f00dc060020,13,0x16011eba409451a86561eac2a183350ad70dba1b2c54595ea⟩,
⟨2975,0x1baad9109281e00e00648180082020,55,0x3d587881601150c3d748190afd13d02c0062f8d9b140630fcbd7077610c6059c282095e101e30b094d0439086c2e7c5c80e1d1d4e0d40c8b1919323c387c6ef19231c4a0060c829907321c6450c8c0e211e682a2c0580ff72bd42734840155e2dfa28146f2800f⟩,
⟨3116,0x6f5f64226706081e40e407102080a4040005,19,0x1b743ba87ba0d7639203b8881f10c620a80c381671e682a2c4e6955e2f325ec85c8000f⟩,
⟨3135,0x3757b2212503e01c00d806482641000710300104050020,25,0x1850187c52f824580e7086c15ac70f9905320e64382f20ff72bd42734840155e2dfa3794bd9192c101e6450c8c0e21⟩,
⟨3167,0x4ce1780a002000f206802c0104060020,6,0x3658afd15b835f853e0a8b⟩,
⟨231,0xdd5ec884940e006482640f20710300104060020,39,0x195832c8fb00d243ed088a129a087210d80738e9a18be4018c829907321c3fdc4e690802abc5ec8c0b080f322864607108d9b1bf430fc616192c2dfa57a800c0de51bbc38945c80f34⟩,
⟨231,0x6eaf64424a07003241320790388180082020,64,0x2fc431d072404ba0138354873c0e630c080da453f8d7e16ea13c832b068a208a3c588360fb0175c617c4998fb412c2425c8230887087210d8497089e1186122c4b280e71b6437e86cd8c3f101e30b05c80e251bbc0060c829907321c6450c8c0e211e682a2c7fb95ea21005578b7e8de52efe6058c96000f⟩,
⟨3116,0x6c884941f607e83e01cc0e006482a413206002c0104062010,17,0x16c02c024dd04998961084810e46f2990e32286460710955e2dfa2594ae815ea⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨3116,0x6eaf69db2212503801920a904c82000f206002c0104062020,55,0x58047af09610c4a4d541ad0692012802f42418c2c1cee5c507ab8e591cbc3a447880e6c099a042032b0fb0309e638cc3991bf21d624b84b29006320e6438c8a19181c423cd05458ff72bd45dfcc15097802d8006074d09fc302c64b04e68e2521bc5578b7e8de5⟩,
⟨3098,0x1babd9169b04940e806482dc1600a004c821c100079030010406e03201800a0048020,24,0x18343d787ab89e81e201b2c266866a09e419588360fb01bf43ed08499907321c2a2c7fb95ea21005ec8c96080f⟩,
⟨2800,0x6c8b4d811007903a01b40c905b82a413208703000c0040011,2,0x5780dfa⟩,
⟨3135,0x1babd9169b04940e806d832416e0a004c821c100079030016008203701800a0048020,23,0x1a4832c93ac0cac4e408a18a252aa02e9c5d4081218344278c83990e1fee57a884017b212f06058c96080f⟩,
⟨3168,0x19d00a00304142099040010406e030,6,0x32c86920cac4d549a81907⟩,
⟨3098,0x364424a07803801920800300160082020,40,0x86c2bc04018c3f183431806160e9a101e05b04fe09781068389400c0de5320a641cc8719143230388454595ea139a5578b7e97652f646058c960ea901ce2e7c50280b01df2377870f800f⟩,
⟨3116,0x34d824a08e04001f40f2074036c1920be05e02e016e0a004c821c050020,22,0x1ad0094021018e432b13902286554021b08122346424484f100600306414c83990e1fee57a8840080f⟩,
⟨3116,0x1b7eda76c874d824a08e04001fe0fd079036c1920be05c02dc1320870380104050020,25,0x107a2e1c5558afa15ca31ea372c8df916703644d606160ea021bc203c8030018320e64387fb90802ba057a8b72000f⟩,
⟨3098,0x1b2212503c01c00c90300160082020,42,0x5388e590f841dd03b8886e02ce30b07af0f5712282e645cc0b9712823d8c60d0e2500303794c8a19181c422a2caf50e17139a5578b7e977f2f326058c960ea901ce2e7c50280b01df2377870f800f⟩,
⟨3135,0xdd589281b00b7050026412208804382040f2041,5,0xf9717323d8c94d15ea⟩,
⟨3135,0x1babda76c884940f007002641100790300164082029,56,0x156427786ce0d351a7014dc2800980104a24c43d40a2b103e28b072c8777030e30fc8171843306a6138c26184b228e4a6821c843601c021b80b38e251c46006077c8dde1c3e6414c83990e322864607108a8b2bd42734840155e2dfa3794bcc97a6302c64b06cd800f⟩,
⟨3169,0xd9169b04ce11008003c81d00d806483041520a004c821c0c0020,17,0xfea1fa65adcc390af0309c25848a38ff7210010d82b5955e0bc86414c83990e⟩,
⟨3170,0x69b028011c060828413208002080dc022005,8,0x17a1a4832b0c6026aa4d40c83990e⟩,
⟨3169,0x6c8b4d826712504401e40e806c03241520a004c821c0c0020,5,0x154818c2424caf5155e⟩,
⟨231,0xd9109281e00e00648180082020,46,0x6160f5e1eae24505cc0b9718c42e905d28c61086c15ac750080f187e366c60d0ea901ce5ec8bbf976532582e7c71280181df2377870f9905320e6438c8a19181c4202c02f20ff7140a3794af50e17139a5578b7e800f⟩,
⟨2324,0xda76c8758c1d00e403c01d00e006c0338192090044021c0e206f,5,0xe73221833d48998ce7⟩,
⟨3098,0x369db21d63092825210007903c01d00e006c03241700a004f827413209004382000d0030,42,0x48913e92d5056c8a04108c219a24504878d222158648c7fb985030ba63a8c2598f130986264c57184e27404e7c93c94193114613ca02984d21125578b7e93dd2bd44bfcc0297951d4e64b0bcc800f⟩,
⟨3116,0x375417e0bc05601c008003f81e40e407103401800b204801f00e006e018,9,0xe7b15c837502ae8e6c14c22a1851a800f⟩,
⟨3098,0x1b2212504001e00e00648180082011,79,0x49acaeb8f902e3e39cc67a8eda121e128867390cd1eba30b060d09fe1c3a3a9cc0998052fc06090c9617962f2a5e5cbc9979901c021b84090dfa273e4e8093c9419311463d8c2e984d309e612c84493dd25fe501439a8736095e318cc918e2500303be46ef0e1f320e6438c8a19181c423cd054580b00bc83fdc70b89cd21005578b7e8a051bca1db438b872e0e3c039caf5000f⟩,
⟨3098,0xd9109282000f007003240c0041,20,0xcae19583491025205610d860d0de5320a641cc8719143230388450295ea2abc5bf43b680e7⟩,
⟨3169,0xdd505c01c008003e81c80e206f034018009e030,6,0x7340dd4121c33d4676800f⟩,
⟨3181,0x3755ac60c805c01c00c104e826410e08003e81c80e2068030013c060010,13,0x1226085e328069108fe121e318421b1905320e6438c8a1918⟩,
⟨1284,0xdd56b184ce10107903801920c1058028013a09904382000f207203881a00c004101f00c003e010,34,0x3588ae1146a3d74b008f5618da6014c1305040eec3874c918e251e6827348400167101e3ed07fb801819ce4140c21984e204e557821b1905320e6438c8a1918⟩,
⟨1284,0x1ac612504041e40e0064828013a09904382000f207203881a00c004101f00c003e010,47,0x3d78b008ae11eae3588788055d1afc1dd4bef87c21c90392c3b88777030e207cc1518162f3264b02820c63151617904e68167101e3ed07fb801819ce4140c21984e204e57a8aaf16fd086c6414c83990e32286460aa4000f⟩,
⟨1284,0x1b2212503c01c00c9030010403e010,39,0x30fc41a0ea91d4e1410437080f1f68409c32b06571c4a3be46ef0e1f151602c07fb8a051bca2734aaf16fd0eda1c5c397071e01ce57a8aa40c1a086c6414c83990e32286460710800f⟩,
⟨3135,0xd9109281e00e004c824411007903801800b2041,19,0x203c2b58c3f1b363794c8a19181c421790af5155e2dfa3a9c7128ea91df2377870f800f⟩,
⟨3135,0x1b2212503c01c00c90380180082010,39,0x37e888a056b1d34203c4fe0834187e6058c960ea91d4e38948030ef91bbc387c54580b00bc83fdc5028de5139a5578b7e872e01ce57a821b1905320e1a48282190e32286460710800f⟩,
⟨3181,0x6c8b643a6c07c03241820b704f826412208703901c40d2060,13,0xdfa222815ac40788631d344018c829907321c17907fb800f⟩,
⟨3189,0xd3603c81920c105b82c01520a004c824411c087,12,0x2c50084c7fe90960ad64378803001c003017907fb9080⟩,
⟨3193,0x1babd63099c49410107903241500a004c824410e08003c81c80e2068030010407c030,38,0x7af0ae12c02339c6b10f571f2c451c2ae8f101b365f7c5430d7e1c961ddc3e10187103e1e58c1518162f3264b06318a8b0bc83fdcaf509cd210055780b3880f3228646000c000f⟩,
⟨3194,0x49419905b82c014009f04e0244110087,9,0x112329ee610cc1a9039309c6130c259011⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1284,0xd9109281e00e00648180082010,63,0x39cc3ba021b30fa5e58c71986030be604c257104514064c1c6fd0d9b20d830f863d067b07f25e24bd707761c3a31e40b3880f18ea31b461f90110d24141021b0e251c3e377800e0018320a641cc8719143230388479a00b00bc83fdc5028de5139a5578b7e876d0e2e1cb838f00e72a902eb860d15ea⟩,
⟨231,0x6c884940f007003240c0041,64,0x121e12886308ce71eac4334b008f5d185827f870e8ea730266014bf0182432585e58bca97972f265e64070086e101e61747da184b21121cd439b04af0a08552060d071e0e5c1c5c3b680e72abc2734b7e95ea18c6648c71280181df2377870f9907321c6450c8c0e211e682a2c05805e41fee28146f2800f⟩,
⟨1284,0x1b7ed916c874d811007903681920b7054826410e07003000c0040011,3,0x2bc0750000f⟩,
⟨3098,0x1b220a003c01c00c905b8180082011,29,0xda10dc203c28217992eca64b037d06fb1c4a00606f28ef91bbc387c79a00b0140a5b9c5d7846409062b18073990e32286460710800f⟩,
⟨3098,0xd9103c01c00c905b8180082011,28,0x29842bc04078af71c3a3a9cbb1179532585ebcbd717b21834389470f80181bca2814b73846409062b18073990e32286460710800f⟩,
⟨3116,0x369db21d7969b049614106c032415209904381e40e4071034016408203c00f005002200c,24,0x1cbc4dc47360f1420042dac6bb8d4506c2351c6e580c70c7e401800c0baf08c864389b194c22ef45eb4c0917ae⟩,
⟨2324,0x6d3b643ac611805c02200f207803a01c00da06c032411008704001c40d003a018008003e011,17,0xca0115258f4443891407a4243c48700a41a443f90c58189b00306450c8c04af⟩,
⟨3116,0xda76c875e5ac612585041e40f007003601920a904c821c0f207203881a00b204101e005002200c,28,0x1abc15c46bb913e2004614048a12ff0cac19886161006320e17907fb96e708c8120c563190e322864609b18b9029846018bb117af⟩,
⟨3135,0x6ea81c007903901c40d2060,4,0x1ba839e0731800f⟩,
⟨3181,0x6d3b643af2d6305e02e011007903c01c00da06c03241800ba05b02a413208703c81c40d004101e80e8040011,27,0x4b9c862954f30a04bfca2b0d5e1228195844d0b6b0d0019a84518ade15b8641cc870ff7321e2a8c241991432304d8c5c814c2⟩,
⟨2324,0x6d3b643af2d63092c42a17008f044021c0f207803a01c00d806482e013208704001c40d005902080dc02200d,26,0x2b8913e1abc61401dd891407a418fc5c58c40110e0250038009d012a0060c8385e41fee5b9c2320483158c6438c8a1918⟩,
⟨2324,0x3755af2d63092c1e40f007003601920b6054826410e0790390180082011,37,0xd3816d604282778c2c122831b461f8a032ec46018c0917592f005ec0bd797ae2f5853085c806fb1c3a3a9c71280181e685b9c5d795be158c1190c8709cc322864609b1800f⟩,
⟨2955,0x33a024b0a00104070037018008002a005,6,0x352863f0d9804202760baf⟩,
⟨2612,0xd7969b049614007903a01b00c9054826410e04101f80dc060020,12,0x1468405c83f88c00d242bd846406a515462b18adf190e⟩,
⟨2324,0x1af2d63092c1e40f007003601920b6054826410e0790390180082011,42,0x7f218741a444578052145607a4226844389670d00228c4bf06cc14683a8075486fa2f645e98bb2992c12284d8c71280181df22a2c7fb96e7175e643c55195be08c8120c563190e13986450c8c000f⟩,
⟨2324,0x6c881e00e00648180082011,32,0xdf65eb8c9617952f320380437080f1228273060d04641c4a00606f28ef91bbc387c79a00b0175e37e85028d9c2dce36d0073990e32286460710800f⟩,
⟨2612,0x37afb7ed90e9b049614007803601920a8050026412208703c810406e020,30,0x35286920d9840a0452088722181e0473607a50f8639cc72c807b0f2c1dd0165082510dc059c407801815162b18c870ea90df42ebcbcc800f⟩,
⟨3098,0x1b7ed90e9b01e40e006d03601920a904c824410e070,3,0x3a80504800f⟩,
⟨2612,0x35e5ac612585001e40f007003601920a004c824410e0790390180082020,20,0x12261b604e608251468203c60d192c0df41bec7128ef91e682a2cb738baf158c6438c8a1918⟩,
⟨2352,0x37afbabda76bcb58c24b11806d82800e006c0338192096044021c100079034018008203e01b00a404e018,36,0x277424c0993910b137615406af0f161eae29a05430ad715b82388712939b2dce2ebc55195be13986300b43181600f60adc4128ac6321c6450c8c0a8b2f32059c00c07c3⟩,
⟨2352,0x1bd7d796b1849614007903c01c00d806482a0140099048821c0f20720380180082036,51,0x35dc69c112314c222c8808867b1e2c221c349063f13761ec03080b001260244c7548ea7151617902fc8a34236a40187dc93642dce3e587fb908030f6612cc1a984c214e2730c0b07c30f2c21b877c8e25104a203c563190e32286460bcc800f⟩,
⟨3098,0x35e5a6c12585001f00d80648280132091043820008203801b00c004e01e,32,0x24a85bd4b1b8d77118041084dd8d5e0f602c0088588e21f22404434006921fee2ebc5518ac62b7c643884018e3236a4018c2e987b3096429c4e607c3⟩,
⟨2352,0xdebebcb58c24b0a003c81e00e006c03241500a004c824410e0790390180082036,55,0x262410993151948243c993910b11a23c586af0887150c2dac4518adc11c4184035c8c1a172024c03e18796104a21b84078e251df2007000c0f34151617e4b738baf158c643851a11b5200c61ecc25968619ce3e588538ff721002730c8a19182f326024c0b000f⟩,
⟨3116,0x69b04600f207003681b00c90548264122087,2,0xa5f0a09⟩,
⟨3181,0x37adac613f0998496140070036012c08803c81c80e2068030013c082030010807c030005,33,0x7bc077c60906ea180303ae243c7ae8ca42ce032804688550110e3d5845188e511c40f7030886103246389454585f9175e2b18c871914323064b05c8000f⟩,
⟨2352,0x35e5ac612585001e40f007003601920a004c824410e0790390180082036,58,0x5f00d380f36365c6a90cf514e8604c2670e732f2c5e50bc98f900f2c40440840c1a0d001a4831f8c6d17203874753992c104a21b80b38930101e30b067396861f2c612c8da90a7210027304e68e25200c006077c8f34151617907fb96e7175e56f8563190e3228646051a000f⟩,
⟨2448,0x6f5b753af2d36092c41814007903601920b7050026412208704001c408203801b80a404201e,35,0x26407ab112321c022bc1ba88b21180221c7ae88c813d02388808839d0cf61a00349063f0bf22ebc55195be02ce00604128ac61f724d90b73990e1fee60d4c2610a7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨2448,0x6f5b5e5a6c12585001e40f007003601920b7050026412208703c81a00c004f02080dc052021,26,0x1df88d10f4a221c45188e207b81a944c8077617203874753992c3246389454585f9175e059c00c0825158c6438528000f⟩,
⟨2323,0x6bcb58c24b0a003c81e00e006c032416e0a8050026412208703c81c80c0041,31,0x3a9c4898b9011c4228c44387ba0f4a1e58bcc899019ce3e58853908015163fdcb738baf146824c04370ef91c4a20944078ac6321c6450c8c000f⟩,
⟨2448,0x1b7ed90eb184960f006c032414c0a004c824411c08703801b40cc02d,23,0x6160c20929222541958331069219403d5c81408a81158443072c8e731d523a9cc83990e322864607fb800f⟩,
⟨2448,0x1bd7d63099849614007903c01c00d806482a0140099048821c0f2072030010406e021,45,0xf962d0c3ec883f8c7e0d2427a03080dd411c40e001bf037a1720264080983791146230044387a50f8601c03ba0796056e5e645458ff70bf22ebc55195be02ce00604370ef91c4a20944078ac6321c6450c8c000f⟩,
⟨3098,0x6f5b753af2d36092c1b00a004c824411008702080fc06e021,30,0x6af0d77281c448c83a1843306a6174c27184c309622c87d9107f202219ec46008871eba1a4831f88c813d0184058005f915462b18adf190e⟩,
⟨2323,0x35e5ac612585001e40f007003601920a8050026412208703c81c80c0041,36,0x2f2c5e8c3cb05010f4a14844438680114625f84710c1a17203a9cc9609902abc244c412886e101e648c7128ef915163fdc2fc8baf2b7c2b18c871914323028d0498000f⟩,
⟨2352,0x1a6c07903801b40d806482e81520a004d8264122087,3,0x52f89a60a09⟩,
⟨2448,0xdd569b041a20907001e40e40710300104074037014809c04800c,9,0x8ab0704221c6ea07a5103c20945c8000f⟩,
⟨2612,0x1b4ed9087e82820fc07d82e80f207102b010406c027,9,0xf5a13161f047ab0b8f32465ec8c0517ac⟩,
⟨3181,0x369db2111805041f60f207483681b00cd06482e816e0a004d826412208703c81c40ac04101b00a404e009,10,0x949139c15f028d0c77985130966160c2610a7⟩,
⟨176,0x36440f007003240c0041,73,0x11b518da42b06bb8c7619403e6cb430ca91a443e58c258fb91234243c853908026c808304e6099000e01dd85c80796056e387475398062f2a5e34c9617af2f5c5eb4bd617b2104a21b80b38913101e24c021c8436122836706fd0db4158c56f8b73939b01ce3fdc5028a8b01606414c83990e3228007077c9918003040186ef0e211bca387c712800f⟩,
⟨231,0x3643a6ed36092c2820f007083241500790390180082036,81,0x9bb15be3c582670f4b146829846a90c7d18ec3498b430eb31aee3e5877c0f9b137a610cc40987b195263bcc27184b1234243c96591b5215242009b2137900e808303e18432086c10102bd02b70f2c03644c78b9010dc3a9cc858350175e47b49cd8f8a2dce56f86da001c320a641c79a0a8b2f5a5e34bd6179530245eb8c0317af325664b0bd90167003620944078ac6321c27344e6000f⟩,
⟨231,0x1a6ed36092c2820f007083241500790390180082036,62,0x44d00fa1146084c267110b1aa435506af0d2d1aee3e6cc26984b1f7242a4840136426f201d03e1857a056e1e5804112cb10e610e821904361df03688258174501ce27301a811ed27363e28b738db400386414c83990f154656f879a0a8b2f5a64b0bd917952f5c059c00d8825101e2b18c87000f⟩,
⟨224,0xd3769b049614107803841920a803c81c80c0041,59,0x384cc63167f20423d587b18ca032522a187728eab0f6c22ac26408a811584b2c9bc83820674221c0380074086c10102bd07a5056e03800410e6c0f2a2178724077401ce20940b3880f32160d409cd801b1f145b9cadf0ac6320a641cc870a8b2f585eb4c9617b22f2a6048bd7000f⟩,
⟨231,0x69b04960e106482a4132091,14,0x7cc929925964e6cb7395be309a45489ae8ffa1f1464389bc94b2⟩,
⟨1910,0xdeb6ea76459fc10e88243f81a807083681b00d006482e01600a9053021c0e20410180090022005,19,0x5720b3f8ca01eac22a476a88af06e8228c04a889a2e825cfca2b146028d0435c8ae8ffa⟩,
⟨2323,0xd3608142f011c08803000f207203881a00c005a02b010406e030014009c040011,23,0x128866600a4076a031c1f1089c1a8e081c2948a3514f828ac5308d521a4c007000d8a8b2f1a5e00bf40b90⟩,
⟨1910,0xd9169b0496141078032413207903901a00c004101b80c004e024,60,0x2dda5394a71963e28ac5180a5f0f560eec45747e40a561aee244c2320685086c4a280739872309c6130c2598f522a44d309ae937927362ebc00d96e71b686414c83990f15462b18adf190e15165eb0c9617b22ef45eb4c0917ae2ec45ebc43f14b21ff403800581916323264787c507c3⟩,
⟨2324,0x34d824b0a082600f2072034010406e027,18,0x29484b10b921720693012b020e1d002bd001b320e36d0c870a8b2f585db8c0917ae⟩,
⟨1910,0x3645a6c12585041e00c903c81c80d006002080dc060027,29,0xb6b122611903c98685086c1dd80738914175e36d0c829907321c5eb0c9617b22ef45eb4c0917ae2ec45ebc43f00e001606458c8c991e⟩,
⟨2323,0xdd569b04960f00708324152070,9,0x105910065d143428ea7321c3e2843f000f⟩,
⟨2324,0x20d03c81c80e2069,4,0x1c9439e0731800f⟩,
⟨2036,0x69b049620d09b03841920a904001e40e4068033810406e026,32,0x297c424c98d87f41f7e4d748400af6160015e828105000b9635dc29b8d9b1a5026006bf0a61145628b0c8396e71b686438545981210fc52c87fd0f8a⟩,
⟨1910,0xd9169b049614107803240f2072030010406e030,51,0x347805203be07a4031c23208c8086c221c07388ab0af41df02e40bc91a8e349853e0b6b1cd805b472407f40eec2ebc00d8ac61b686414c83990e15165e80bd6177a2f5a6048bb117af1720245048980e0322c6464c8f192c2f6402c0bd7000f⟩,
⟨2036,0xd36092c4122050bc03841920a903c81c80e2068032810406c00a,39,0xef835603d2086c0ce834000e7099c15e819e077c021417204c58bc91a4c2a1853e0b6b041039b00b68e612b7c2b186da001c00366414c838a8b2f1a602843f0b9012be64385d7800f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨2448,0x1a6c12585e01cc0e106482a41000790340154070036,25,0x10772972612c4c99152134642009ae857a0b90366c78b0a7c14c23548c838aa3158c56f8c8714b21ff43e284e689cc⟩,
⟨224,0x3645a6c12585041e00c903c81c80c0041,42,0xa5f10931f7e26949ae857a0b96366c6bf0d6a1aee34a04c80e811c941fd04e6077612be24505c809131ff40380c09192c2f5c5eb4bd617b206a06458c8c991e01602ebc7c519071b686438545800f⟩,
⟨1910,0x69b04960e106482a4082021,7,0x39c21b074008c86414c83990e⟩,
⟨1284,0x6c8b4d811007903681920b705482640e407003000c0040011,4,0xa083be47c504b0⟩,
⟨1284,0x1babd9169b043a10007f83841b40c905d02dc15209b04c81f00e407003000c0040011,17,0x139c28043d4c98d8504210043787c514b22eca64b0c7a934c26f24d74c871851⟩,
⟨1284,0x1babd9169b0496140070832415209903c81c80c0041,39,0x195806013ef1b96379c70c155e0a083d785cc0b971ec61b8036c0483309610d88a900e726ba4de48f6939b00365b9cadf0ac6320a641cc870a8b29643fe87c506fa0eec2ebcbbf992c⟩,
⟨2036,0x1a6c125850023011004c0240082037,10,0x32b0633023406942fc939b003615e8c83990e⟩,
⟨2448,0x37afaf4d36092c2800e106482a4130079034010406e00a,31,0x133418e052e0d0017202e48d520d7234d027a0a0a2d965ae882c88030fe804ac5d78f8a2b7c2a2c43f07762eca5dc8c0b01070af4641cc87001b⟩,
⟨2612,0x69b049611807083401920a9048810406c019,21,0x53d137261f427a15552e7c3e6482c8803255c4e6cb7395be321c21f8a590ffa0eec43784e60f8a⟩,
⟨1464,0xd9169b04960f006482a40f20720340180082030,80,0x1f8a436c72f14fd2d0c1e04a2b0ea01d52328063f089611343be404b009f11461e3cbfd85b8011c163069400360c7e17206cc0d9b05d203b4258011a14d62de421b0a341c303d785cc0b970dc01b602fc91ed2736006cc82990f15462b18adf0a8b29643fe8bb297720af4641c4e690de13982640282192c12261be83bb0baf01c0368c6da16e7321c02c01a81916323264787c5000f⟩,
⟨1464,0x6c8b4d824b078032415207903901a00c0041,27,0x28d09658436090616e04c8057a0a085dc8c9609130df41dd81a81916323264780580baf158c6414c838da31b685b9cc8700e0⟩,
⟨2323,0x69b049614007802a013007903901a008200a,22,0x2e40d2d0100056437d977032585e5c18e80860e8015e85d7801b320e36d079a0a8b104a203c563190e⟩,
⟨3181,0x4001fe0e106c035c1a00a004c824410e060,5,0x18c31c286134b631035⟩,
⟨3193,0x37ada6c12585001e00e106482640f20720300104060020,34,0x7098f9e2d7035dcb558d5e18da3d747ab12cb325236885cc0b971ec61a1475586fb0db01be89cd8baf2dce56f86da0f3415163fdc7c5137926ba6438c96000f⟩,
⟨3222,0xdeb6ea43c00e106c03541a00a004081e40c0041,5,0x16b81eac384c5cb8f63⟩,
⟨3334,0x11807802000ff07083681b00d506482e81600a004d824410e060,9,0x139c30a24f9ca0918401c2638506f492cb⟩,
⟨3098,0x6f5b753af2d36092c2800ff070835419209903c81a00c005702080c0048021,36,0x2a225d060d0656302a604447113e714ac2b5c7090f562de65c0c6830baf00362b18545902f192c3e786bb96e7273656f87fb8f8a259610d82321905320e4d74c871379⟩,
⟨3334,0x6d3358da6c12584041fc0f007483841aa0c906002c015009904882000f20760340180070030,47,0x446491293de1134195845410150cc405d47040692150c40a06500e6c290e581cb060e6029204bc49b896bc2dda57a400d9907321e2a8c5630f34101e3e78b73939b2b7c3fdcc6018cc31fe40bc7c5135d321c4b2c9bc9301⟩,
⟨3098,0xdeb69b049614007803841920a804c81e40e407003401800ae041,52,0x1f644e70c26985127ce6108c200e131bd234186b70f5d183432587540fe41df05aac6d1174532523b947538eab175e36d05458167003664b06bc102f26f23e786bb92cb086c119063c8825101e2b18c8299072dce4e6cadf0ff71f144d74c87000f⟩,
⟨3334,0x1a6c12584001c20c90580264122060,34,0xb0a161f27ce4a308b911782610569c9ce108622a43ec88a3984d30b06144c2118413080384c6f48f9e2dce4e6cadf0ff73122626c8178f8a26ba64389659379⟩,
⟨3470,0x70832418e0b00500264122087,8,0x308661388069147203842187fb9379⟩,
⟨3098,0x6f5b4d824b0a003c01c20c905402640f207203401800ae041,61,0x89a244a228c905185811c41958af498410c201988b4790501c241a48704161d260240a0b5414872e445240b0f917222f036386830b90183463fcc6618c031363e788178d771af017e49cd8baf2dce643c55195be1e682a2c7fb8f8a26f24d74965843608c831e4412880f158c6414c83990e⟩,
⟨3510,0x6f5b753a6c12585001e00e106482c015009903c8180082021,46,0x803922527de22687ab08a315ae2b7897f88e20cac184033106922050521ca48161f22e445e07b198cc31363638683102f0bf22ebcc878aa32b7c3cd05458825101e2b187fb8f8a26f24d74965843608c86414c83990e⟩,
⟨3511,0x37adba9d36092c2800e106e03601a00b104e826411008002080e0060021,30,0xc26914730b240589051119246e22687ab08a315ae2b7847106100c7e4bfc33d85f9175e3e28c878aa3158c56f89ae843608c86414c83990e⟩,
⟨3512,0x1bd6dd4e9b049614008083841b00d0058826411004101c00c004201f,13,0xf562dda2b5c6db88e21ec62ebc30805f90cac1988c83990e⟩,
⟨3512,0x6f5b753a6c12587242800e106482c413206002080e0060021,24,0x1b70384c3491230273863103b5100830ac6264c4d939b2dce56f87fb8f8a26f24d74965843608c86414c83990e⟩,
⟨3513,0x1bd6dd483c01c20da06c0340140099048821c10207903001680ac041,10,0x6af0c6d1b443d747538b9817203d8cc96000f⟩,
⟨3511,0xdeb6ea74d824b0a003841b80c905882641000790300104060021,48,0x2d8026ec7c814801398474c4f412371eba4470b79940d308661ec7098e12309a6138c2598e3318c2c00846876a20fe404447106920cd4198832b0db7175e47b49cd95be1e682a2c7fb8f8a26f24d74965843608c86414c83990e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨3514,0xd36092c39014007803841ba0c9054027013208003c8180082021,45,0x149022ea5c88b8d123c1c045bb088e1022249a610cc28985d309a6138c2598cc160042343b5107f20222388349066a0cc419589cd8baf2b7c3cd05458825101e2b187fb8f8a26f24d74965843608c86414c83990e⟩,
⟨3098,0x37ada6c12585001e00e106482a013207903901a00c0041,32,0x11c42b5c3080f560c7e4fbc33d8dba1b6e36e46dc0db61ab23068965843608c831e42fc8baf1f145b9c6da1905320e2a2c412880f158c4de49ae990e⟩,
⟨3193,0x69b04fc24b11805e02800fc07083501980c904c82000f206802080f8052027,27,0x4c9cb63110b2d504200ad8973f139859bc3d287c21e2c221c54308a315b823885d78f8a2dce56f85458825158c64389bc98ef⟩,
⟨3510,0x1e007e03c01c20da06c03501a00a004081e40c0041,13,0xf502d8c64a4b558ea71d563d5c70a0b9817202e5c7b1800f⟩,
⟨3193,0x1a6c12585e02800f0070837419209d04c82440f20680300104052027,27,0x184063c86d81b6c5a1883298c631366244804063f24604fbc9f393e40cf617e49cd8f8a2dce2a2c4128ac626f24d74c8712cb⟩,
⟨3193,0x34d824b0a003c01c20dd06482a013207903901a00c0041,52,0x28243d40b3f8e141ab240885cc0b971ec635dcc218dba1b1c6134c2718c6313640a0846876a0d240d8833506620cac31e46e58baf1f144de49ae977f302c01d003802b70f861dc40b392cb086c0364bcc8c1a003620945630a8b101e6414c83990e⟩,
⟨3510,0x1bd7dd56c875e822107803b01cc0dc06d03581a00ce06683241000790340158082030016809c04800c,15,0x29843e08d341cac5830b068c9a07000de875a0ea732562a2cc0b000f⟩,
⟨3510,0xdebebd34d824b0a003c01c20dc064827013209103c81a00c0041018009c04800c,59,0x26ec4e609e81ebc36d876a837911c422686d10f632de84eb4a0912371abc384c709111c204435dcc61984331bc61ec6c7110a2218442cc26984e3098612c814108d20fe4044349066a0cc419589cd8baf320e5b9c6da190f15462b18adf0f3415163fdc7c5137926ba64383e192cb⟩,
⟨3511,0x34d99fc06e036014009d04c824411404101e80e8052027,11,0x46b09b21209139848943d2889a110e228c56f12ff⟩,
⟨3512,0x1a6c125850010004101e00e006001f,5,0x61011c41b602fc8baf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<100 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7e310001f003d007800ec01d0039007000dc01b0035006800cc0190031006000bc017002d005800ac01500290050009c01300250048008c01100210040007c00f001d0038006c00d00190030005c00b00150028004c009001100200038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xfc01f403e054100f601e803c807800ee01d803a80740a4001cc039007100e001bc037006d00d801ac035006900d0019c033006500c8018c031006100c0017c02f005d00b8016802c805800ae015802a805400a601480288050009e0138026804c009601280248048008e01180228044008601080208040 else 0x184030406000bf017c02f405e00bb017402e405c00b6016a02d005980b2016202bc05700ac015602a805480a8014e029005180a20142028004f809e013a027004d809a0132026004b8096012a0250049809201220240047808e011a0230045808a011202200438086010a263c042008301040204040007f)) else (if page<4 then 0x20e0418082810402060408080810001fe03f807e80fc01f203dc07b00f501e803cc07900f101e003bc07700ed01d803ac63100ea01d203a007300e501c8038c07100e115ee294c06f80de01ba037006d80da01b2036006b80d501a8034c06900d101a0033c06700cd0198032c06500c8018e031406200c3 else (if page<5 then 0x29c05340a6014b029405240a40147028c05140a20143028405040a0013c027604e809c8138026e04d809a8134026604c8098012f025c04b0095812a025204a00938126024a049009181220242048008f811e023a047008d811a0232046008b011502280448088010f021c0434086010b021404245c58108 else 0x31e06380c6818c031606280c48188030e06180c28184030606080c0818002fe05f80be817c02f605e80bc817802ee05d80ba817402e605c80b8817002de05b80b6816c02d605a80b4816802ce05980b2816402c605880b0816002be05780ae815c02b605680ac815802ae05580aa815302a405440a8014f))) else (if page<9 then (if page<7 then 0x3a0073c0e701cc039607280e481c8038c10140e281c4038607080e081c0037e06f80de81bc037606e80dc81b8036e06d80da81b4036606c80d881b0035e06b80d681ac035606a80d481a8034e06980d281a4034606880d081a0033e06780ce819c033606680cc8198032e06580ca8194032606480c88190 else (if page<8 then 0x4240844108020f041c0834106020b041408241040207040c081410202030404080410001ff03fc07f40fe01fb03f407e40fc01f703ec07d40fa01f303e407c40f801ef03dc07b40f601eb03d407a40f401e703cc07940f201e203c207800ef81de03ba07700ed01d903b0075c0eb01d503a8074c0e901d1 else 0x4a40944128024f049c0934126024b049409241240247048c0914122024304840904120023f047c08f411e023b047408e411c0237046c08d411a0233046408c4118022f045c08b4116022b045408a41140227044c0894112022304440884110021f043c087410e021b0434086410c0217042c085410a0213)) else (if page<10 then 0x5260a481488290051e0a38146828c05160a281448288050e0a18142828405060a08140828004fe09f813e827c04f609e813c827804ee09d813a827404e609c8138827004de09b8136826c04d609a8134826804ce0998132826404c60984130025f04bc097412e025b04b4096412c025704ac095412a0253 else (if page<11 then 0x5a40b4416802cf059c0b3416602cb05940b2416402c7058c0b1416202c305840b0416002bf057c0af415e02bb05740ae415c06e2056e0ad815a82b405660ac815882b0055e0ab815682ac05560aa815482a8054e0a9815282a405460a8815082a0053e0a7814e829c05360a6814c8298052e0a5814a8294 else 0x6220c40187830e061a0c30185830a06122be01840307060c0c14182030306040c0418002ff05fc0bf417e02fb05f40be417c02f705ec0bd417a02f305e40bc417802ef05dc0bb417602eb05d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d3)))) else (if page<18 then (if page<15 then (if page<13 then 0x69a0d301a5834a06900d1c1a3034506880d0c1a1034106800cfc19f033d0e52244c19e09900676177419d033906700cdc19b033506680ccc199033106600cbc197032d06580cac195055c06520ca01938326064a0c90191832206420c8018f831e063a0c7018d831a06320c6018b8316062a0c501898312 else (if page<14 then 0x7180e2c1c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d06f80dec1bd037906f00ddc1bb037506e80dcc6db037206e20dc01b7836e06da0db01b5836a06d20da01b3836606ca0d901b1836206c20d801af835e06ba0d701ad835a06b20d601ab835606aa0d501a9835206a20d401a7834e else 0x7980f2c1e503c907900f1c1e303c507880f0c1e103c107800efc1df03bd07780eec1dd03b907700edc1db03b507680ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d)) else (if page<16 then 0x81c1034206040b081410242040407080c10102018402080210001ff83fe07fa0ff01fd83fa07f20fe01fb83f407e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea8b8d07a80f4c1e903d107a00f3c1e703cd else (if page<17 then 0x89a1130225844a089211202238446088a111022184420882110021f843e087a10f021d843a0872044421b8436086a10d00568433086410c4218042f085c10b4215842a085210a02138426084a109021184220842108020f841e083a107020d841a08321ba420c0417082c105420a041308241044208040f else 0x918122c24504890910121c24304850908120c2410481090011fc23f047d08f811ec23d047908f011dc23b047508e811cc239047108e011bc237046d08d811ac235046908d0119c233046508c8118c231046108c0117c22f045d08b8116c22d045915e0116022b845608aa1150229845208a2114022786ad))) else (if page<21 then (if page<19 then 0x9a2134026784ce099a133026584ca0992132026384c6098a131026184c20982130025f84be097a12f025d84ba097212e025b84b6096a12d025984b2096212c025784ab095412a425404a7094c129425204a309441284250049f093c127424d849a0932126024b84960928124c24904910920123c247048d else (if page<20 then 0xa241444288050f0a1c1434286050b0a14142428405070a0c141428185020a02140027f84fe09fa13f027d84fa09f213e027b84f609ea13d027984f209e213c027784ee09da13b027584ea09d213a027384e609ca139027184e209c2138026f84de09ba137026d84da09b2136026b84d609aa135026984d2 else 0xaa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a105400a7e14f829e853c0a7614e429c05370a6c14d429a05330a6414c4298052f0a5c14b4296052b0a5414a429405270a4c149429205230a44148428f851e1844147428e051b0a34146428c05170a2c145428a0513)) else (if page<23 then (if page<22 then 0xb2e16582ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0e16182c205830b0416042c0057f0afc15f42be057b0af415e42bc05770aec15d42ba05730ae415c42b8056f0adc15b42b6056b0ad415a42b385660aca15902b185620ac215802af855e0aba156c2ad05590ab0155c2ab0555 else 0xbae17582ea85d40ba617482e885d00b9e17382e681130b98172c2e505c90b90171c2e305c50b88170c2e105c10b8016fc2df05bd0b7816ec2dd05b90b6e16d82da85b40b6616c82d885b00b5e16b851a05ad0b5816ac2d505a90b50169c2d305a50b48168c2d105a10b40167c2cf059d0b38166c2cd0599) else (if page<24 then 0xc30185c30b06150c28184c30906110c20183c307060d0c18182c30506090c10181c30306050c08180c30106010c0017fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f50be817cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dc0bb617682ec85d8 else 0xcb0195c32b06550ca8194c32906510ca0193c327064d0c98192c32506490c90191c32306450c88190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b06350c6818cc31906310c6018bc317062d0c5818ac31506290c50189c31306250c48188c31106210c40187c30f061d0c38186c30d0619))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then 0xd381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c34506890d101a1c34306830d041a04340067f0cfc19f433e01db0cf619e433c06770cec19d433a06730ce419c4338066f0cdc19b4335866a0cd2199c33306650cc8198c33106610cc0197c32f065d0cb8196c32d0659 else (if page<27 then 0xdae1b5836a86d40da61b4836886d00d9e1b3836686cc0d961b2836486c81572235436386c60d8a1b1034206c30d841b0461486c00d7e1af835e86bc0d761ae835c86b80d6e1ad835a86b40d661ac835886b00d5e1ab835606ab0d541aa435406a70d4c1a9435206a30d441a84350069f0d3c36e034e813d else 0xe2e1c5838a87140e261c4860b87100e1e1c38386870c0e141c2438407070e0c1c1438207030e041c0438006ff0fde1bf837e86fc0df61be85cf86f90df01bdc37b06f50de81bcc37906f10de01bbc37706ed0dd61ba837406e70dcc1b9437206e30dc21b8062f86680dbe1b7836e86dc0db61b6836c86d8)) else (if page<29 then 0xeb21d603ab87560eaa1d503a987520ea21d403a7874e0e9a1d303a5874a0e921d203a387460e8a1d103a187420eec1d043a0073f0e7c1cf439e073b0e741ce439c07370e6c1cd439a07330e641cc4398072f0e5c1cb4396072a0e501c9839287240e461c8839087200e3e1c7838e871c0e361c6838c8718 else (if page<30 then 0xf341e643cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c6078b0f141e243c407870f0c1e143c207830f041e043c0077f0efc1df43be077b0ef41de43bc07770eea1dd03b987720ee21dc03b7876e0eda1db03b5876a0ed21da03b387660eca1d903b187620ec21d803af875e0eba1d703ad875a else 0xfb21f603eb87d60faa1f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c20f821f003df87be0f7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b20f621ec03d787ae0f5a1eb03d587aa1b6e1ea43d407a70f4c1e943d207a30f441e843d0079f0f3c1e743ce079b))) else (if page<34 then (if page<32 then 0x103a207040d881a1032206040b8816102a2050409881210222040407880e101a2030405880a1012202040388060dd8201440208031004200440007ff0ffc1ff43fe07fb0ff41fe43fc07f70fec1fd43f987f20fe21fc03f607eb0fd41fa43f407e70fcc1f943f207e30fc41f843f007df0fbc1f743ee07da else (if page<33 then 0x10ba217042d885a10b2216042b885610aa2150429885210a22140427884e109a2130425884a109221204238846108a211042188421082210041f883e107a20f041d883a107220e041b8836106a20d04198832106220c0417882e105a20b0415882a105220a04138826104a209041188221042208040f881e else 0x113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a221044188821102220043f887e10fa21f043d887a10f221e043b887610ea21d0439887210e221c0437886e10da21b0435886a10d221a0433886610ca2190431886210c2218042f885e)) else (if page<35 then 0x11b831802570c3e11b6236846c88d811ae235846a08d311a4234446808cf119c233446608cb1194232446408c7118c231446208c31184230446008bf117c22f445e08bb117422e445c08b7116c22d445a08b3116422c445808af115a22b045588aa115222a045388a6114a229045188a21142228044f889e else (if page<36 then 0x123a247048d891a1232246048b8916122a24484888910121e2438486890c121624284848908120e318448309051208240c4810901120023fc47f08fc11f623e847c88f811ee23d847a88f407ea23cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e511c8238c47108e111c0237c46f08dd else 0x12bc25744ae095b12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094b129425244a40947128c25144a20943128425044a0093f127c24f449e093b127424e449c0937126c24d449a0933126424c4497892e125a24b0495892a125224a04938926124a249049189221242248048f891e)))) else (if page<43 then (if page<40 then (if page<38 then 0x1340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c90991131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44be097b12f425e44bc097712ec25d44ba097312e425c44b8096f12dc25b44b6096b12d425a44b4096712cc25944b2096312c425844b0095f else (if page<39 then 0x13c0277c4ef09dd13b8276c4ed09d913b0275c4eb09d513a8274c4e909d113a0273c4e709cd1398272c4e509c91390271c4e309c51388270c4e109c1138026fc4df09bd137826ec4dd09b9137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a51348268c4d109a1 else 0x1442288050f8a1e143a287050d8a1a1432286050b8a16142a28505098a12142228405078a0e141a28305058a0a0fe828205038a061408280c5010a01140027fc4ff09fd13f827ec4fd09f913f027dc4fb09f513e827cc4f909f113e027bc4f709ed13d827ac4f509e913d0279c4f309e513c8278c4f109e1)) else (if page<41 then 0x14c2298052f8a5e14ba297052d8a5a14b2296052b8a5614aa29505290a5114a0293c5270a4d1498292c5250a491490291c5230a451488290c5210a41148028fc33d0a3e147a28f051d8a3a147228e051b8a36146a28cc5190a31146028bc5170a2d145828ac51504ad145228a05138a26144a28905118a22 else (if page<42 then 0x15402a7c54f0a9d15362a6854c8a98152e02dc0530a96152a2a505498a9215222a405478a8e151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a14f229e053b8a7614ea29d05398a7214e229c05378a6e14da29b05358a6a14d229a05338a6614ca29905318a62 else 0x15be2b7856e8adc15b62b6856c8ad815ae2b5856a8ad415a62b48568815415a02b3c0e38ace159a2b305658aca15922b205638ac6158a2b105618ac215822b0055f8abe157a2af055d8aba15702adc55b0ab515682acc5590ab115602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa1))) else (if page<46 then (if page<44 then 0x16442c845900b1f163c2c7458e0b1b16342c6458c0b17162c2c5458a0b1316242c445880b0f161c2c345860b0b16122c205838b06160a2c105818b0216022c0057f8afe15fa2bf057d8afa15f22bd857a8af415e62bc85788aef15dc2bb45760aeb15d42ba40e68ae815ce2b985728ae415c62b885708ae0 else (if page<45 then 0x16c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b16942d245a40b47168c2d145a20b4316842d045a00b3f167c2cf459e0b3b16742ce459c0b37166c2cd459a0b3316642cc45980b2f165c2cb45960b2b16542ca45940b27164c2c945920b23 else 0x17322e605cb8b96172a2e505c98b9217222e405c78b8e17182e285c48b88170e2e180580a05192c038028205b8183431e45c28b8417062e085c08b8016fe2df85be8b7c16f62de85bc8b7816ee2dd80f1834916ea2dd05b98b7216e22dc05b78b6e16da2db05b58b6a16d22da06dc8b6716cc2d945b20b63)) else (if page<48 then (if page<47 then 0x17ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e985d28ba417462e885d08ba0173c2e7447e872717382e6c3888b9a else 0x182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff17fc2ff45fe07ee17f62fe85fc8bf817ee2fd85fa8bf417e62fc85f88bf017de2fb85f68bec17d62fa85f48be817ce2f985f28be417c62f885f08be017be2f785ee8bdc17b62f685ec8bd8) else (if page<49 then 0x18c6317862e8c5c18b6316862c8c5818ae315862a8c5418a631486288c50189e31386268c4c189631286248c48188e31186228c44188631086208c3d187830ec61d0c39187030dc61b0c35186830cc6190c31186030bc6170c2d185430a06138c26184a30906118c211840307c60f0c1d1838306c60c8c18 else 0x1950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64a8c94192632486488c90191e32386468c8c191632286448c88190e32186428c84190632086408c8018fe31f863e8c7c18f631e063b8c7618e831cc6390c7118e031bc6370c6c18d631a86348c6818ce31986328c64)))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then 0x19d0339c6730ce519c8338c6710ce119c0337c66f0cdd19b8336c66d0cd919b0335c66b0cd519a8334c6690cd119a0333c6670ccd1998332c6650cc91990331c6630cc51988330c6610cc1198032fc65f0cbd197832ec65d0cb9197032dc65b0cb5196832cc6590cb1196032bc6570cad195832ac6550ca9 else (if page<52 then 0x1a50349c6930d251a48348c6910d211a40347c68f0d1d1a38346c68d0d191a30345c68b049c1a2a34506898d121a2234406878d0e1a1a34306858d0a1a1234206838d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf519e833cc6790cf119e033bc6770ced19d833ac6750ce9 else 0x1ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d491a90351c6a30d451a88350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d351a6834cc6990d311a6034bc6970d2d1a5834ac6950d29)) else (if page<54 then 0x1b5236a06d38da61b4a36906d18da21b4236806cf8d9e1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d921b2236406c78d8d1b18362c6c50d891b10361c6c30d851b08360c6c10d811b0035fc6bf0d7d1af835ec6bd0d791af035dc6bb0d751ae835cc6b90d711ae035bc6b70d6d1ad835ac6b50d69 else (if page<55 then 0x1bd837ac6f50de918da37a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed872b0fb637686ec8dd81bae375861f8dd51ba8374c6e90dd11ba0373c6e70dcd1b9637286e48dc81b8e37186e28dc31b8437046e00dbf1b7c36f46de0dbb1b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa else 0x1c5c38b47160e271c4c38947120e231c4438847100e1f1c3c387470e0e1b1c34386470c0e171c2c385470a0e131c24384470800f81c1e38387068e0c1c1638287048e081c0e38187028e041c0638087008e001bfe37f86fe8dfc1bf637e86fc8df81bee37d86fa8d061be837cc6f90df11be037bc6f70ded))) else (if page<59 then (if page<57 then 0x1cdc39b47360e6b1cd439a47340e661cca39907318e621cc2398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307258e4a1c9239207238e461c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a10e071a0e331c6438c47180e2f else (if page<58 then 0x1d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e931d243a447480e8f1d1c3a3448a0e8c1d163a287448e881d0e3a187428e841d063a087408e801cfe39f873e8e7c1cf639e473c0e771cec39d473a0e731ce439c47380e6f else 0x1e0e3c187828f041e063c087808f001dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee71dcc3b947720ee30d0a3b887708ee01dbe3b7876e8edc1db63b6876c8ed81dae3b5876a8ed41da63b487688ed01d9e003c75a0eb31d643ac47580eaf)) else (if page<60 then 0x1e8c3d147a20f431e843d047a00f3f1e7c3cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f271e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b01923c6878c8f181e2e3c5878a8f141e263c487888f101e1e3c387868f0c1e163c287848f08 else (if page<61 then 0x1f083e0c7c10f811f003dfc7bf05981efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db07b58f6a1ed23da07b38f661eca3d907b18f621ec23d807af8f5e1eba3d707ad8f5a1eb23d607ab8f561eaa3d507a98f521ea23d4024a8f4f1e9c3d347a60f4b1e943d247a40f47 else 0x1f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08c7a1f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f911f203e3c7c70f8d1f183e2c7c50f891f103e1c7c30f85)))) else (if page<68 then (if page<65 then (if page<63 then 0x200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe616143f947f20fe31fc43f847f00fdf1fbc3f747ee0fdb1fb4045c7ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc4 else (if page<64 then 0x207240e081b9036206a40d08199032185828248189030205e3638817102d205840ac81510292050409c81310252048408c81110211260408080f844e203c407480e101b2034406480c1017202c405480a101320244044808100f201c403463a900c027e402c80510092010401c80310052008400c0989002 else 0x20f441e483c107720ec41d483a107320e441c0837906e20da41b0835906a20d241a0833906620ca4190831906220c2418082f856820ba417082d905a20b2416082b905620aa4150829905220a24140827904e209a4130825904a209241208239046208a411082190422082410081f903e207a40f081d903a)) else (if page<66 then 0x217042dc85b10b5216842cc85910b1216042bc54e10ae215a42b085590aa215242a085390a6214a429085190a22142428084f909e213a427084d909a2132031884c1097212c425484a109321244244848108f211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b else (if page<67 then 0x21f043dc87b10f521e843cc87910f121e043bc87710ed21d843ac87510e921d0439c87310e521c8438c87110e121c0437c86f10dd21b8436c86d10d921b0435c86b10d521a8434c86910d121a0433c86710cd2198432c86510c92190431c86310c52188430c86110c1218042fc85f10bd217842ec85d10b9 else 0x226e44d84571135226844cc8991131226044bc897112d225844ac89511292250449c89311252248448c89111212240447c88f111d2238446c88d11192230445c88b11152228444c88911112220443c887110d2218442c88511092210441c88311052208440c8811101220043fc87f10fd21f843ec87d10f9))) else (if page<71 then (if page<69 then 0x22ec45d48ba117322e445c48b8116f22dc45b48b6116b025a45a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a09140227e44f889e913c227644e889c9138 else (if page<70 then 0x236c46d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3234446848d0119f233c46748ce119b233446648cc1197232c46548ca1193232446448c8118f231c46348c6118b231446248c41187230c46148c21183230446048c0117f22fc45f48be117b22f445e48bc1177 else 0x23ec47d48fa11f323e447c48f811ef23dc47b48f611eb23d447a48f411e723cc47948f211e323c447848f011df23bc47748ee11db23b447648ec11d723ac47548ea11d323a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3238447048e011bf237c46f48de11bb237446e48dc11b7)) else (if page<73 then (if page<72 then 0x246c48d491a1233246448c4918122f245c48b4916122b245448a49141227244c4894912122324444884910121f243c487490e121b2434486490c1217242c485490a121324244844908120f241c4834906120b241448249041207240c481490212032404480490011ff23fc47f48fe11fb23f447e48fc11f7 else 0x24e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c931126124c003e892f925e24ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a249249209239246248a4910921842c24844904920123f247c48f491e123b247448e491c1237) else (if page<74 then 0x25604abc61592ae255a4ab095592aa25524aa095392a6254a4a9095192a225424a80256129f253c4a7494e129b2534039c94c9298252e4a5894a929425264a489489290251e4a38946928c25164a289449288250e4a18942928425064a08940928004c449fc93f127d24f849ec93d127924f049dc93b1275 else 0x25e04bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b525684acc95912b1))))) else (if page<87 then (if page<81 then (if page<78 then (if page<76 then 0x26604cbc997132d26584cac995132926504c9c993132526484c8c991132126404c7c98f131d26384c6c98d131926304c5c98b131526284c4c989131126204c3c987130d26184c2c985130926104c1c983130526084c0c981130126004bfc97f12fd25f84bec97d12f925f04bdc97b12f525e84bcc97912f1 else (if page<77 then 0x26e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b1136101ac4d809af935e26ba4d709ad935a26b24d5c9ab135526a84d4c9a9135126a04d3c9a7134d26984d2c9a5134926904d1c9a3134526884d0c9a1134126804cfc99f133d26784cec99d133926704cdc99b133526684ccc9991331 else 0x27604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd139927304e5c9cb139527284e4c9c9139127204e3c9c7138d27184e2c9c5138927104e1c9c3138527084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb137526e84dcc9b91371)) else (if page<79 then 0x27e24fc09f793ee27da4fb09f593ea27d24fa09f393e627ca4f909f193e227c24f809ef93de27ba4f709ed93da27b24f609eb93d627aa4f509e993d227a24f409e793ce279a4f309e593ca27924f209e393c6278a4f109e193c227824f009df93be277a4eec9dd13b927704edc9db13b527684ecc9d913b1 else (if page<80 then 0x286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f2 else 0x28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a2600a500b6512ca2514492890511ca2314452888510ca2114410cd85100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432))) else (if page<84 then (if page<82 then 0x295c1c2ca5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f else (if page<83 then 0x29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af else 0x2a5a54b0a95952a2a5254a0a93853a2a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef)) else (if page<85 then 0x2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e else (if page<86 then 0x2b5a56b0ad595aa2b5256a0ad395a62b4a1614ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157a2af255e0abb95762aea55d0ab995722ae255c0ab7956e else 0x2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac57541fb15d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b001f656bcad707ed)))) else (if page<93 then (if page<90 then (if page<88 then 0x2c5658a8b1496282c4e5898b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb else (if page<89 then 0x2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c else 0x2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a0409f16802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c)) else (if page<91 then 0x2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab else (if page<92 then 0x2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb else 0x2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba8974f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b))) else (if page<96 then (if page<94 then 0x2f585eacbd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c else (if page<95 then 0x2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad else 0x305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed)) else (if page<98 then (if page<97 then 0x30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d else 0x315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d30f861ecc3d187930f061dcc3b187530e861ccc39187130e061bcc37186d) else (if page<99 then 0x31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad else 0x325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6400) : wantedMask i=outRhs i := by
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
    · by_cases hh87 : i<5568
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
      · by_cases hh93 : i<5952
        · by_cases hh90 : i<5760
          · by_cases hh88 : i<5632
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
        · by_cases hh96 : i<6144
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
          · by_cases hh98 : i<6272
            · by_cases hh97 : i<6208
              · have h := outPg6144 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6445, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank51829) j)) : ∀ i<6400, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
