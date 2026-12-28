import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
    let pair : Nat × Nat := if page<103 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x19f182028040301c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c190c05022f8501eb04400c307f090107201f0c031c0f140d0f050303c520020518031d0704042a03061201020c07031b02a201d920010f040b0909025b33a10401a4040c030306090203b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d060330f948496f09010211080301b55b34ed1112130b0d080302bd33d2205b39050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e051007040802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050131ba1f200908703c070104b43284380c022806016e0c020424050103ad010503a938040321050130a303b357201d050133d00180020232aa01bd30263d301a070102e9019e328f180809372024190a010c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d11b010209040c080101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,520) else (if page<2 then (0x8010233e5091728030185060331c6041721070f79070333e50642030e7706033c01031c01030c01032f8502b301e11e080408070103db2fb103a3105420180702110e050c140b0d070230a403e121120e150807021b02bb1601b119100f070330fa01b608043607090106080a03260a09080405039b0832080715030507090106010102a101a916320107100313090233fb01b601073a07100f05090133c618474004023c0102039d300c03240502328c08670303202002021c0102300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020d0210010e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12040735b90210010707060301e007090b040401bd01d70713040501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf050a12010e11300c0236d7032404282506023484671040392f060304872f8603b240280504049d2ebc03ee100f071a071907210b0201c0300f031e0502318a018040200404318a0180411f1805032eea1b02bb166a402010180902070802022a0a0903090903378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d031503050900,528) else (0x5b019d329b7c11050332c701af0f030534ab0186020635aa07083a040401af1138030402a301af1237040401c03008030401c1300707040336f22d0b04180502018732ff38019f09110e082109032f8502bb01c1030636ff0108061910060333b62f091728034620080502bb01af14030602bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f1111080301af11200110050301c1061910010e0602019f1c44030333af01fc0d375b20060401c01b0204019f300c24040334e8251f030302e932fd41250a30170c11090303c51b020437241b0a0e0c060301c0201c03040301e11c02041c0e1b010205033a03d61a02010c060201fc030309040204b52ebc1c03a90188050301c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301b632f5306e3a0504019f2138030401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803378a010603c0010603bc042510040331863b040801991c0c030c090101c020100304019f2127090f0503080425110709030c03090a0101e02f32a5570801910843080201e01008073c050238010220200202180102300103101008050400,513))) else (if page<4 then (0x1c12e020432f003f63018040432f004b7020504a80f070304020f010609050301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18040436e3380505120106070204872f8503ea0c38050336f60c142404032d3488713e2e020a070c040a0237820c2c0202050236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e08100202420a0201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a026237070708121a02040121020f0d010201f72f8502b320600187070233e31a1050040230871b028301804e12100146090233fe07020e040501a708020707020f070334b30186020635b20712010e050301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0802100f11270b0230b501eb190d1b28112608023192743b18040432c51b03cd0214100807191f0a0236da0c44030336e605300f1c050233fb300801c7040301af0848030301e333c620205009112e080301cf210b0420050334a601b730030401c02718180c050600,597) else (if page<5 then (0x2d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b02151e13090236da28020636fa081904060e1f07012d01f931866f1c042c251c0902318a018008391f1806024330df7a064021060331850185241802021c0401170a02019d5b30e672020c2f180f0a100b02318a018040200f05035c02fd31d9780f19170a0e0903328a0e1808060c1711080404b32e31de082b151404060207091b0d01318a01801f2216221a070136de180c0c2c050236e313090314050301bb140204601f03060b0c240702000636eb3c03100402038c0441060e07060236da25033503180601039538040612030315080132fe7c04600748060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d05022008781f040301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e12030333c6112f0a0707031e08100609081b0204011e120236d70711112e05032d33fb01b7030533fb42025a19050533f9300186013018060301c00120030410570a4f270a0e07032d35ae45030401c038020436a05f210707050301c039020401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a200304018e1130030533b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f090714050700,564) else (0x2fac028c183f18110e321808330b0131b87a060859050201f92f8503b3372a05023293441b1204022f33e21a10191106025a31952020210f30070331b87a0640170a060204872f8602e940040431b83720206901320701038c0c090329050436f2010603a410020510038c1c09031904062d090101f730cf018010313706023192740c2f04042f853f02fc260905040c0c041804032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b04190902319360206711050231f320700804024331d9021c1f061a0a072b0a0101805b150c030917070236da301d0328050103ad30ce3017100801a0070230a502f160123e050232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c20060234f10807051b05021f01402830050332f003a64107142406032f8502b30180030531b87a064017050331b80180400116050301b728081804023485120807110f060201c11e02042e33e77606041706042d33f901af0508150e070401ef010801bd2001b608120807120e090230a402f1017930050302a301af30030401da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050433df01f8020501c01f0811040302850804032d050403860d01021906071108070a0231a93001873a080624070101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101b11ab6020201b31ab502024020050300,560)))) else (if page<9 then (if page<7 then (0x35d5404504080f5c070102b343020402db1b3d41040232df02db16422819060201b632fc2040180f13070202f63d380952050101b42d5a2f338c08403d06510a0102ba33bd1453245006012e2d30fc03b33806064f080133a31812025a18040849090132f3041d137b050236da15020433af01fc0c181b4d0c070436e303090318050236e313090308050207080309150306022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa04018301072107022d34b2042054111f070236da01050006038c0c0c030335a60b010705050336da1104031c050235a9083860040331924f10150338060333a34f0c10180502028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de010503941d07030336e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a4180403113f06012ebb02a7287c0408100f30090231865b20083d1b060231865b200838061a0702318a0180083817050232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e940412833050800,561) else (if page<8 then (0x2ff1f2c030121060436d10107038b01070387010702ff40201008060107080002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e04061001d01707010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120c030201de020e020d0504080210260201c601090608030d0f0b1024020206110004872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c1304032ef1029544201807030c0d1c0a0235a90838510f5c050700,557) else (0x2d31fd018e11411e010925410a055b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080330e601c020110e050301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070234b37e08320107071f080201c0011f18040401c02117070403018e3217220404018e32201801060f02080900180802021e01030e0103060240030102a301c11e190722060120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05021001e10707090712070130010220200202100102380103180802021e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d060101c0200717010e06020180311106080a0601380102180102101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c3008072101070a00,388))) else (if page<10 then (0x328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a70a0e0a073007022ee91d02b2776226060204872f8503cb3f1117060234a6019d1a3a0404019f1111200e10060232f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060131bc03ee0f022c040f07045a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a1006020e0220190c04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060230e002cb20510f0729070232a0260b0f28120f17080230a102bb01c00f210503019d5a2eac02bb01c0160a1008030199040b21041d06046001900f091f1a0f0f080202e933e30b30160a070a080301c0011f030532dc01c0160a10010e070201853b2112040301b730850482290408070c080336cc1b28110810060402eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a0907017a0204080554270808010a290609060516070201c020100f0306060101ac29040803041d070230e60180402010050303d730dd2702601e0809340d140b02019f2808210f0504080800,616) else (if page<11 then (0x348701bf02080720060201e1170106051b0602039b043e030301b5019d31e17e38030e070230fe03d20f3a040301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d20f3204042d31d602a301c0040530a402a301be0230050402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c0300807031e060132934030080c05022d33a95001a807210f20080333ae297738040433ae29018827040401b70a2618040335ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a7080623040501af30081104044e2b0190030501c030020501c1010633c6404510052f0605019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c0300f030401c038020501f0080703021c060130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb0180402010060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a18050236bb040d0b49071117080101f82eac03b3180f0709182b160a0133b82f1041055b06032eea03bf1d2536050332a701802018050b071831090301b531de01f0070e1925041207130b0230e60180053b2310060201ca30e65f21053b280b080231e628180f14040903080230e60180053b20110215080900,572) else (0x2a060903020418060a09000180010103ad02040847050232a91d0203080542030210100202180103080840030120023e030138082003012d31f11302b4110f121806080a5e0c03400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d07010838020262010320180202300103101002023001031008080301400103200206030120100f077d050220040202020204030131b108473f0402201f0202300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090101e010020501e30d0807033e060133fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719070232a91d12420728080700,414))))) else (if page<18 then (if page<15 then (if page<13 then (0x33b0010132bd010104a6010104a20101049201010180010136b867020130010124010122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020032dc50301f283f060103860d010202033030080131f3120e3e3a260601039f290204032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c0222203005040385012120040c060330040305022206012d33f901b7280818060201c11e020f0f050201b728080a0e0502039b2907090805020187339f380186210811070336ef1008071108060333a75e3303042d33f901df030535b1290205339f38018621040501c01f020536ef1008071207071f080130bd02b81e01402841070401af30081107051a070101e0130507052b060233ef0f071208071917080230a403e102380710060201c0012e030432f004b7020536ef380709040301c0330507040235af722909040536fb041724040f06012f8602b277094044060201c12e0907050a060133ef0f07120f191f070201c0270a030401b70930010e050334a601af1127110718070201f00807030213060235901d04387f0702180f090236fb1b0a1a0408070a0800,447) else (if page<14 then (0x27e6010020d0603018060100c03050302bd60120306028e01801f020a020109080232d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b02403641009020405170a0236e60c241421050103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad010603a8010603a5010603a00106039d01060398300c0309050202fd31d3018104081a1d110203180b01542b030608030904140901348401bb0b152411060101c0201c03030e060130e11c02d2019f031a1c03040d0a0133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020433ad01bb25030501c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090135f6018023021d02070206090201c020100f03020c070036c6010134e30b0200,522) else (0x18060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e0301400808030131c6011a031f0612760802043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e0c0800,409))) else (if page<16 then (0x31ad0c7403020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b1210f0531050431b11041156f050301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a0108010201bd410118040110300202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a010180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0e0800,410) else (if page<17 then (0x379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d018317280602018d33170a1e05022f8502bb019f241d17060233af010340010320080202020602020401030201914d030a12020408090101bd12111f0905060101bb14111f090502018d33201f050311070030a302da40080199050131ef400191030132af010331d94002032eef038a20080189050131e601025b31b9018003012f851a0380081f050231d3250b151b040f7a080131ad3f017904012f8501bb01af141d280602318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb0196193128017709012eef03aa08137605012eef02ea404604022eef03aa083e4b050101e001f831a60304290713383e0a0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a040233a53e5403022f33e2431127050132ae01801f08194808200801038a10086f0c050301c0300f03021c060132f43865540707190701019e2f85038a100189050202be32f3180741710602180a5e030233bd09681804023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070130a20390030710046e060a0e0a0131e1010431c3202001850c100600,535) else (0x40010310041c03012f8502b36120105e06025b30a302d2081603176038090234d438651a3a0503019d23310e040234e90103400103100103019d339702043381010432910186020408783e09080502368f3d2338040334ab303d3b040401b6231820040331e6052310080712070709020206020201c0300b030304041803010f0919110f050336f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a201042eac03b337400402103002022f850104432eac048a030330b801c00197030320200202200103101010030132bd61020c09085a061f0504380c0232bb7010124e1f090137090233946d13601f03150703018060071805132907025b5b02a52ebb02e640290e29081b06180d026e2f8502bb6858050402a13220071701153a20100a0233fe070920040433fe071a030536ef180f18040302e9019d5b3285091816110803309f01a90f300a0e060330b61801a83f0a0806090f090132dc01af180f0a11060234a6019d5408060a060240010320020e030132d05c643e0d050132de01851a280f1d060201c00f30030533ae29018f2003061b070230df03d10408070c060236eb3c0309070502400103200402025b358b6654040402bd308702f640260a300911180a0332d001db1012040333b82f10083e5b1107031801851306020721100803040a020c110f00,500)))) else (if page<21 then (if page<19 then (0x18d2a1830040213038c0502160204122b0902328f201030061d02051e090231a769772010050201e32d34c7071148060360019b042216210707024028170505180605080101be1d021c010207070201c02018070302140700368f01010180010104892fd901c91f0c05070f1a19274f0c011b02d1018903031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c030133d817091f180e2b1708025b01f730f00180600102250f09021b03d129030320010310010333e70607040817262b0f080a0202060202040438030132c51b02ce7c10201030080132ac245b2008194926080133c401032e3380061277050233cd010333ae4f02033398010432911802040612370303019d2f8603ad022b40060233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050101f00f05051e0503338d08310f0e2a18070330ae38018005231008071909024330b70180403f0a071f080140010310021e03011b01db767a0f05043b1c110a00,460) else (if page<20 then (0x41c027204016001010801020440020128010124010135ad7e0711312206011e01011001013808020104020603012fdb01eb260303308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c042407011d01893209040336e4010534d4010503a10105039137020432fc7d033404045e019101f807050c2c070407061b1c040401c3040218040503019c1c0c14060314070236e33903011305020395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060250741c1f030e20100f0a27241c0d0336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080301e00b0218041405070333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c030306140700,452) else (0x180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f09081009080120180803014001032001030204040301308501e033540403201e02023808020201c03e01050c0187060338010318010302060203012ef203801908051b0f2a1f090201cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280a050108080232f11b03d21230070713080101804038030401804137030401a907030e2a07060301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060132f901b221070402018e301d1f0204031608000180010131d21603071007080a72150a00,469))) else (if page<23 then (if page<22 then (0x2ed702f4407f04013394170a0e1805022eef038a201004022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a307700502019d329118106705022eac03a31027040303a310081f40050210081f3010050233c511081f310f1907012f85028b43250b370e083f0306080c0230fa5f202021050530b765202003183f0a07180a01018a31d502d2380199050230a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04021709180502521b07022eac02eb48572005060231df40037a0403401073030301c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d90661040240400202780103380820170400,511) else (0x2f8602b201c10e111f060131cb272105540502348818103060050334ab087016092a060201ff050d1e12050201a0070a07200503318a018d330f080a060202be32ce2e10511f32070301f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef070f103105025001a807121e20060201872d31bc03a64838060301b70a1618040210010235bc03072a07050232c401e70a08061006010830481f07120f070132ef01032eef03905a030331d9023b400402083802022f850104432eac048a03032eef03bb4f030320200202201808030101e00f1003021329070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f111008022f8602a3101c018b1d2b090709016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f2305050133b101b704261a05020180403f111305024001032004020201c02118020405010180601f060b35060201b90720190602060131b2018040271d050201c02007170105011908002f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef02f043030230a3038a02022505022eef03902303022eef01052eac03ad02040180180600,511)) else (if page<24 then (0x39a01050396010503920105038f0105038b3c03091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e031b03031a080033ac01a70201018001012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411030330a50399380809074807010232cf01f807110e06025a33d7790807090741080134af1301870302028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e030333e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020201ff061220040234c2087803030851271f0402590e20030302ea33bc1f310718060234b3770f131628060132be0e03773927060132c40180402707050232ac01b0103f030202210801329118020333ae06126f04024001020820190300,434) else (0x180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e30050230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603921c02011130060134d4350321040136dd0105039f3c0309181a0600,425)))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then (0x36d703221d031e060131ce01bd0a4651121107011010020101cf10200315050233a73d230731070c0701028e34be23073107050708012020040301018061021c03063803080104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f60260a072a06026003031903061a031c090232f64721053b07120703038d02420418050232d001933202200612070236d7251d0e040334c2550b1f09080f0306080a033292050b1f1812060434ab0801af030501c03f0a030435ab020183180917090107110a024001032002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b1b0600,480) else (if page<27 then (0x4001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070132c72b4c0917050136da22020501091b1d03091307013192740c052a110719080232f10e224e30120e070232ee10317f050c060235ad019d020601c11e020635ab0201801b20050408080235af019b200a071106011b01cd01ff0c271d060240010302100202080810030134ab02130d0401328c084f0303202002030132bd6f20044d1f093808020180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040101c03f020501fe0105040810060134b1100f0301039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030102bc32ef0f2120252e033d090134d66b0407390501200103040838030120010304100202020e0202080830030133ef01404411270601038c0b0606052024070140010204201d0300,484) else (0x32e102c908018841050230a102bb01802f18050330e60180063d0419060235af3c4738040301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f3009050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030601c31c20030605030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050334eb420201bb04042d34e93f08380180060402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c5738200a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070201c10e3005050e090701308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c020208083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d231f080135f7661f1a0605020204020235b2024037031c23031c1f0a00,516))) else (if page<29 then (0x328c082f0303202020030102b1261909080503019d309101c046030770070234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c0202080810030113381070040233840847090847190721090032e002da10176940060102860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070132e6018f0838111f09013709010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f09010707020180601f0309053007010180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101b543319742021c3007032d33e960220e0706020180601f0a0806290701018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c070130c0743b141d07180a4c090235f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f0602432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b00503018041023c0a0502018040013e040433b301ff21213610300505170a0135f7630c10061d030a11090103f031bf3c474910200700,562) else (if page<30 then (0x2f310020d0207086d08016a0101018b01c0182718050427041418096706014302a50915202202090d660a0132b80103432eac03b303032eef02f043030333ae2802032eef0390230303028f31c1180b2d113707022f850104712dfe03bb03032eef03900204052b0203328a01042eef03b3020430a402f043030428082f030231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11e321111273f0a010180023e03010180010320043c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040231ef200a1b0312060304080f200a1b03080a090332b80908460402404002022f850104432eac03ea030330a3039a08480403020437030332880105020c2f2020210600,399) else (0x30b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d0807032607000180010150010108010204400201202002011801011401010e010132936e0c090401400102380802013c010238080202040402014002022504002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060202cd3e050330050401b70a260a0e050201af12020501b70a300707050235aa1237010605060101c0300807030224070001c03f0307040302ca4302043f03010607018f06010180010101f83197053d027b060101f82fdd01ba261c02017a080102d0182a067805012ef01902b12821071709080232b801037131b102032eef02f04303032eef039023086f210600,422)))) else (if page<34 then (if page<32 then (0x32fd4071030232911868030201b433c30c045905022e70329f205118060131fa1076030232a302046d040232ec3f050507100103025f130b0133b209710303370920510612060107051c170a1e080a500f0a0130c702b30130070184060233ad0704057b050233b80104329b0e7203023384101a25630e060131fe01c828010e090315160a080b0132cf30100183040233977902026f32aa20590605012f31e030100185050232d201042f32a5047c040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002011001020801020240020106020601051c2107012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c030135f66107080901062011090a01041ad00202041acf02024001020180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f05027032a0043b0408074904140a0230100202300e0202380802023801030801f702051a08270703080602270400,415) else (if page<33 then (0x38d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030133d9018a2e0b040240010310040429040035b1102001a104012f8a02b80335030403018f080130a102da400302018731fa020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080132ec3f0604170f02670801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060130bc018801b147040431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a096009013288380401050203190c015f0b0133c6225e030101e15b7131f01008081031070809400d01329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819280900,502) else (0x10010308043c030132ac018047183805012f33d6018008652a060332bb0718030332c20810030332ee10305709050333ef070f0207073107012d31d701d201f90621060234af020c640707020612090235a3070708040e2f070135a3070f12012e060135e301032d35b8020310010308010301e334dd020434850104358c010533d70186020435b1010503970801200402021e0202041c020202bd01f830fd2028180e2a18090201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f182004022d33a901f807051c171808014001020810020133cb04086a061018200f090130ce018f100216093107022d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030334ab010433de4f070908050130e203e7070841050230a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70712300707290700,471))) else (if page<36 then (if page<35 then (0x301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b0401349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d70187040202be32f408285f050235b2721d030235d3010334b3771003022d35b0020331d90187020334dd01820203080802022e3584080186040333a75e020334d001045c018734ce030433f601045d34b1020533d701050377020401b633a54f0f040334b3010533cf087e030435aa0708030334d8010433fe010435b1010534a901860107040301e334ce09030433a10291305602060140080110010308023e290400,402) else (0x4330b701a2021c050431907f20081905042f9f01f1651d071e080a080530b85868170a1e1101073f0a03018041023c040333cd450f0a13123807030e0901090e0f0a070201b50c1e2505050234a77c0708070218180107300b00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d50478081205142008011b01d12c047c5010010f040a0109190e01400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c042d0300,422)) else (if page<37 then (0x31f3120e78040101f00f03020438060132ac0180471831050132e102d10711090404301f1011300c015b33b301f00708050433b301f00906031e060201f00f03021c05022d33f82b027c0f06042d33b101f1020c05040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f106080a040301f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f030535ab027c020d09060435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919021d08012ef102a138080f21070f29180a0231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201e332d701f00f0a1806070201f00f0c18041906011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f040234a5021b682117060201ff030607110f060202e833f60810180811070132f10e224e220e120e080101f730e1019f0838110f092e090231c211102f221602020716160a0c012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f05040180430c300404048931e1045c040534a50c6f2020030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b013289201d54040230b75901820717070e0b49090232e15201ff212136103a080203ac30fe0860051208090e11120b0235aa080801b0040335ad023c7f0a07300700,616) else (0x33ae010431b7183703022dfe02ea2020040302ea20190730050230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac35050517481710080118181f310f0501018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050101800103400808030134a220204838050301f9328f0302050e031509281f0a06310e00,424))))) else (if page<44 then (if page<41 then (if page<39 then (0x3f070304090712070201b7182603057a01b71b230a050401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d01818080a0e1f490b0901338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b010488308501e805264c090701712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb018d02200e3b07080201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c43740310400,522) else (if page<40 then (0x35901b027c0e050435a4020b0136050235aa4048030436d70106030436d703041e2005025c33c6211f51171e07020404020130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a210305712200137080004b1010133b601023388010232cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060231b601f80303120d060232f94307090763060101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f51506010f060231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f060102b2232005110603070a560a016b01f50a0e03010f0c54090102e707070703100603101a070707030d070408102b07110607030e520a0101c0380601052b0602018701a60f08200a07070a180a0201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f070710050302b803152a040501cb38071704043c01071e21070709071251360900,513) else (0x1908652304045b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07012f8a02b811033567060232a01908052a05032d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e2122110701338c42061f38050202bc32f301830810200602339640191602081f07022d33a50601f9060813070301ff0e0a091d050201ff0e0a0c1a050231b8220e270307050207222f0b032d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e050333cd01831809040301e332cf018078180e0217080234a50185180a1605023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d0702420180360710020f1a080201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a30201960265020c3604370b00,553))) else (if page<42 then (0x1b632cf018601084048070415090b015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c2705050710690b013801c705132005050717620a0140010308200202041c02021010600301348d402056040201f82fa102b007051c4d070231f81117180e050233a538020332fc5110030332fc5a0706540501029f06012e1207071b07090202a620202906015007012f33c60e02304842070132862502901027261341080101b633c906067b050201b72d33e810560503060240030131cb2721051a3a060134b30f0840040434b3171030191633070132f102047818050235ad020183030335aa103048040335ad018104113105010801030210020201f807050c013006012d35a4060807042f070131cb2726030331f927091d2b050202bd48070b2629060101f831d8040410183e3222090135aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b072106022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0208105a06200806025b33cf0f20202916100221370b00,514) else (if page<43 then (0x20e30030108200202021e20030101ff0c1014140501329b0e67030202f033105704024040020238080201018002060301040101019d31de7a3f0139060031bf0450280a3e060101f80703020c050231d9780d030301f807060b30050101cc308501ff111027262a290901018732cf01f80711050434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050235a3010608040435a307030507120602339e3111710e050301f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0404018831bd1b02ce2c083818080702100c0234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f100503018732cf01f803065b32cf7a027c071107045a34c9070f020e0220080131b80180080633050201e332cf01807b04080713080235aa20204811050301f807050c040335802d0183030501fb04080911050201f9020421040334a240480f12050318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073005020199070f030401990707080120060233ef070f10040301e332cf7a027c07110e110902019d07030c12050301ff03110d0f05022e348401800870100612010e110b0132a4200180410f0f050c08010230fd02cc060857193f09380a00,531) else (0x1fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc031113041906012eef028b018523183f05070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030135d52020460b062f070101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c0311110b01020909090101fe011110031a0607016a02140504013c01023e0204030101fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b030801023b0200338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050132ca02022013050101b4019e31d00818395f080709013381067a030232fb40710302019d309101c0490710055b080231e03709180851063a080001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c0101081030390400,506)))) else (if page<47 then (if page<45 then (0x1f05020a0f070a110e0901470c01061220112a460601019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012ed44302b348282021070133d0110d0317071a02033b0a0233c93f1113043906020110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c20030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060132e15201f70811102f48080335aa08384b15050301fe0109080d061d070106080a09061a060101fe0111150219060101ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e0101820501018001015a32910410400501380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101e230ff02ce030503090e0a0f1130011e0322100101fc0303011d050201fc03030618050201e233cd7c011310203c0800,539) else (if page<46 then (0x19d3291020231fb010232e61b0180030131b7057b030133ac067a03014302a403043811060204111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f410704650701030108151b071a070201c03f03020405030c0c091b07050401fd0f3005020218070201c03f030e04032d3001c00f050427070502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040230f301f92620040501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae1810085005015d01c0011a24070a0b1b09025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c3f28080a0a021f031d0a071111070802019d31d1180e200a0709180147400c00,564) else (0x1b630a102db275005032d33c901ff090305301f08191f0b0101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a1a05012e33fb081006591106100902018732cf01ff11040434d00f02070719060130850386202048050234cc0c0c0c040235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101fb0411030301ff05030911050201a00f02070a050234b3010601e332cf018602770f120116090103880c11030d050201a0070a07070613070135af018912030301ff180414040201ff0408030401ff090315040335af019704050f050234e04b027c071e0e0c08012d32ab335301ff0513095710250b0c0133d85101930418050233cd7c070304019e32a929061f050333ef070f10040333d101970204018732cf01ff1107071107022f8502b301800e32050334a506780e040434a70183071a040301ff0503190f050203d930d90180030531a831080199040301f90611110e08060134b21001800303104828101807060133ef070f02101106410800048a0101338301022d338102022f32ff0180400400,541))) else (if page<49 then (if page<48 then (0x33f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a937290707092749080101b534a504770402028f33c90e030301e333cf086f040235b205135f040203060a0937284007015b34b60864023e060103105f04040202023c030102060202040438030135d806185f0937060131d240330233050135ab027b030334a50477030333d018061a0a36060335b2050c101d031d0713100a02020e0202040c0202080802022d33e0450183030506022d35aa0302033006012f33ff018a7503010d2b080135d80677200402021e0202041c0202081802021010020201ff03020c0720060134b2101769040201b630a102db180f30391f410900,409) else (0x32f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a070132fa02b007050b28510702338440370303403106022805015c34af0a40390622070101f0080703040602060103021c07013393014039090f060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800103200103100404030110100202100e0202180103080802022d328402a7080642570703180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c0411050131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408450400,387)) else (if page<50 then (0x35b101050393010534a906018001070120070110010308021e030110010308041c030134a220018018040130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce020433e7671f030335bf010434e801045b34e60204348e010433cf0197070110050101f801061111050201f80712060a050220010308020e03013680361c0d040120010308040c03011b02cc02018c04031b02d1018903031b03cc020c200502081802021b02d1019903031b03cc021c0403101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f480800,390) else (0x1e0100f030501e01c020601f00c03030638060201f1030c15080403050c300a022d34a30f05100f03011909035b33c7030c090c0606030c1124400d0131a75501f003090806035501f00309040502c5080403053d060201e0100f0939050233cb110b44123f060133ac0c0d08073e033c080102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d1030218038666030230b71b02ea105705022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e0302339d010e0c15073e070331fa01e70642143d024c080001800101181b02d1018d22050120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b04000180010103d931e101870302019d31d9503f04025b01b333c6221d050235d301032d35a8020331e17710030235db01032d35b0020334dd0182020334bd02730303368237020308010301e33398360108050201e333d70186030333f60f020333cf06027e040435aa010533d50277030532fd284f0708050333fe010433cf010532f50187070120490600,481))))))) else (if page<77 then (if page<64 then (if page<57 then (if page<54 then (if page<52 then (0x1e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030120010310010304400202083840030101e0100b04033e3b070101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070120010304020e03015b34e60407090501200103040808030131d501e0100f410116200802600103041c020210100202700103100c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c030938404c0800,432) else (if page<53 then (0x2020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b09350340080101cf0e101244050202ab040a1401063e070202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e0109184e0600,424) else (0x33cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f30201800301038d04030c15050104030b010312060101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a3103e060701359c01022d34f102022f33d4019d0302349901850202349e01042f33f1027e04022f319702b10e02070702070f43300c02329401e01f0908032d013f0a0a0235c601035b34ed020303a6010403a30104039e0104039b01040397010403930104180402621805030804020a040333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030333cd025b03030204570303100103038666091010050104a001020180010320020e0301181b03d11d04020180010320040c510400,367))) else (if page<55 then (0x2f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c910782105012d5b34a22068040b12080101f807030e10050101ff03050907090601442eab01eb01d0100f10030609012f2ec1047c040232f3710b071d0458070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d10410401411f02022eef02b33d43081722070106022003011c0101411f0f130401080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f80601111056060001800101080102042002011e0101101002011808550300,395) else (if page<56 then (0x4041803010210020208081003016020025f040001fe0105040810060101fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e1003016020020234cc010301f931e1280305090b0703041c0403011c03eb0202018001032001032eea03e7051902025d070035af7c06030301fc03030e105c06002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e05012eef02ea40103605017c04020202022003011801013282042502861a17490815090135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef0383303705026020020234817a1808590500,391) else (0x201fd050705020529023e0a0102ad0c130903080c24080231e901e01f0908012f070302b00e011009020d070401e01f090b042903070231e901e0280831023d070101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f0702080907064002083108011f03020c121e0109082e0a0101a91f060b33112c070131e901ff09081f121407021f090b042c120602072818030331e9202810019719201b040e0a020e1118111f0806070202b150070a030c052b08011f0302043807030e2809010711070c050711181909021f050c03071f0908010e0a1818080231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f0803011e0a0737080a0702011e05020b150a10050a0901270d0134c20103135a26030118039a4d021d050135ab0d12090803111c241c0a0130fc02d31868040233950161030201e333ed01035e050235c109373118050134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e3249040301ff0302040810060135a90f314908050333de09680602060a070135ca67070108090601045a1c030435ca6e0804020460070001805f0200,583)))) else (if page<60 then (if page<58 then (0xc02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012201bd23020408111408020828180e2a050101b534a50477040232c402ee110d2a260a20080102021c030135ab027b080402020602020404180301280102020e0202040c0202080810030108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e001270404300702018601ff06030f29060203110b0903050c2408024101e001020b110908080401e31c0903050f210702030319090305141c40090131e901e028030602b00e1109040430070302b00e011009040b29013f600b00,419) else (if page<59 then (0x1e333cf0187030334ab0186020435aa070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102080802020602020131a101fc01021804021e410f0901670d0001e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd018d020234bd01042f34bb027e04022f34b0082063050231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b0104039701040393080402640500,378) else (0x33ce1040030333de202037040231ff01d808100305074101150a0233cf0878030301b732eb40030434ce0f314906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04006b01002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231e82020030331d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd0203018934b102032d358b0204018934af0204018833d502018004023591010435b110400303359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a070033d108018703010180010101e32b33a408285f0601019d31d93003032e01e033ac28203f060132fa2b4f030232a91d1210040108020e03010804020202020c030133cf050182030232fa2b57030201e32b33d44f0403080802020394070108040110040202020204030133d70277030333a74f0f01690500,414))) else (if page<62 then (if page<61 then (0x30f701f80f0b0c41060233e607014021050134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f1026104010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f6204028040135ad01042d35ab027b10050102020c030135ab027b030332ad18039a4b080502020602020404087104005b34df020234b301025b34b1020201e333d7018003015b34aa020301e333ce1079040134b1094039040135ba60020201e333de40192005013197402a1e021601a8180702021507090f0b1611015b34ba71030235a920020432eb0e122049050235c14031080401018934b17e030233d70a027202700600,432) else (0x35af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e030235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04022b03033e110801018119d60205018319d504027c0406017c01030202027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050103852d133f040102ff330d103505011b02da20401705011b01b201bf110f0a100f0a0d7a0b00018001011c03c9020232e1038b3e08040102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e333e60701035e060130fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090134a60a031817090c34080135bf01032d34ba0203018934af0940040235c12020310401018931ba37383801c00f1917090810280d0133ca020c090d03201d23780a00,491)) else (if page<63 then (0x2ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f38070504180805090902580801d8080305080304082c0d0c030f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a020b0c2f0703041d040101870a0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d0226040101c0300807040201c038060121050102cb26190908101a070102b41c4417040101c1071110380706023f050507110613070101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c010702d81a0f110805052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e01008070301860600018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c00,478) else (0x1a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f019907110406019907070a100f11300802010e0a0f08071907035b34a1030903150c07050a0a280c027501af020f31050401c0032e03045001af110709170a0e08030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a06042d32fb020732a101c00206018801b60207019f0a30030502890107019d30a902087901c02e020807060301f10703042105020804030d090204251c09020a350505070709011709020f0402b70a040305072c150a022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c00137030401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca04180704021a1a080502d7021e0218050211080230891b1b02b6120709040b380a032eea1b516a018f10303008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f090810060401c00f120f0f050301b101e2071001030b090101870a00,541))))) else (if page<70 then (if page<67 then (if page<65 then (0x281703070717060302ac2237030402d9082010040402e120070305308a01c02804030907070302ca20410304100f39030402ca46030711050412200706040308019f102024050402ca49020501d70a1a04040302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a0906330503038902081a040305070201ac1029081705030a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af181910040422070818090f060332fa29080a0e10080703200b0507030503070801019f1031030501c020020501af18191004041c140c0309040f070302d90830070805030c140c100309030505090104010102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b70a040c040b410101870900,438) else (if page<66 then (0x2a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d191f090202aa0e3a080403029e18290e011e0602081c0c030430bf02b1090e19020420080332a101c02718040301b709310e040301c0013703042f8502d911181905045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030401913f0a03050707310307050504060e030407090f1907090f070201c31a020501bd0a160a180503019f1038030401af1120070a050301c0200717010e0602028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0201b70a3e030302d1121e030402b7071107110504510291100f300503018d0401cb0424050331d0281703071e060301af121f030418021717080a01870700,506) else (0x1b70107019801a618022f050402c9010602bd3102050f3003070e050402b30141030502c901061001b038030501e901061001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e050401c2272103052101fd020903130220051701060c0201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a070703029d08081512020902010301210c0201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f030f080107070a1f121e0603210707050b05030185019f07183a0504019f2237030401b201bf1029040401c02018030401e10e0907040301d007021e021d02050d01870a00,428))) else (if page<68 then (0xa0e020807190707035b31f8087901b73304020906031f0c0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c050302af2d11010907060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f010417011807010c10030503042c070232f002070509110703130a13160c0101c020020501d7091e010513060101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602019f180c142805021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e05032d32fb020632a101c038030402c9070829040432a101df19030401c031020502d9210205073012030501cd01db02060e10019f3b070707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c0010633c907210f0405100801061205041e01a20137040502b00106071a1a0717080301b0071831040401cf18022f09071201870800,491) else (if page<69 then (0x80802021e01030e010306024003015a33951102023e060101e0100807053d06012d34a10714041404113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060201b531d101ff1818050401f709190f0818060232ae01c3020631f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07025001a807210f05044f01b0220e12050301b728080a040302b1070831040402b8081021090e060231a402a50106050c38070301a80705020a020e28080302bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c110304030c0c092004080703070402a5030701c107073b04042d32f901df03050a0e02080712060401c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e0103060220030102ba0503071e230602080d100f2005030117020807081807032d32f901df030501af300205061b0f030502ab180208071907031f01870a00,466) else (0x1a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f0702308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a010401ab020208291b0703019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c05040c141c030903030204090118010331bc02e7070729191007080349071001060e060201c0300f0603050101a7013711031c060202c9102f09070f0602318e0d1a0a0e0a0e0703018d0401bc04120a04100b070a0201980401a403101904060207090f03040201881000018419d40201018419d3020101e0070c08044206011010020218084001870400,543)))) else (if page<73 then (if page<71 then (0x4001032004020202020401890400328101d10f100405040309040305070702328101e01009020441070102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503018801aa070f1226060302920f0807190503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f291207072106012d32d901e007090b0422080201a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a08060906020830030213050402b13f030e0703060702182703020c07050418090101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908032f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6290605019801a60a0e020807111809033602c9020601bf1001b0102f050402e707070a070917090f090402b401071001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c9102f030d030e01880800,538) else (if page<72 then (0x80403210405150318090c0806032d31f202b8030e2a0707071f0a0102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b118271107091608010711200a0e050302c9100f190710060202bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c9270304080403210318060301e130be02e80f020f06037901e702080e180602029107090f191006030e2908030213090f080202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b000201f72f8502d32f0502080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c0301083802022001030818020230010310100202300103100808030102b30806011f2018070201c02010080701890600,444) else (0x32b0010101fc02017004014001010207150604030105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e3012040202140201019f1c44030232ad01bb0b1524050201bb0520030332ad01bb0b1a1f0502019f340204061d1f021205011001012718020201be4102030105041b24050401dd0a020401e00718060e050102bc230817070d060101e01f090b0401019f1041030301c719100f040234c12a0711020c06025b59338d071130060318010307071a210e090708080201cf0828080706060104010102018b020031a502a50e02023330070102a6070315021902082d090102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c02220401030c18090318060201e130f602b0080711060202b1070831090e060202bb37020402e3070908040202be1e020407240c030402bd01070289100807040401fc031503090f041908030289180705140503328801cb0806012f060401e130be02e8030501cf291108071f018a0700,441))) else (if page<75 then (if page<74 then (0x2001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e0110b0309060201e0100c03030638070102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301bb0c020501c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b020401bb0c1424040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401db21020501e01c03030608060101c020010f010e05070101c020100f040301cf1810030401e0070907080302018c0800019d32c6018b0300,390) else (0x2e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe01091b040240010320010302040c030120080202040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e202204030183019f0d1e1321060401c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004031c01030c0440030120023e018d0400,420)) else (if page<76 then (0x2a430200303040418030131ef0103433196400302103002022f85038a0203202002022001031010020202a40f05042c0f09031009012f8502e3100305071910080201c03f0505080f0f070140010320020e0301030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f3003022306021018020230bc02be12030732fa0a0806020f2007032f8502f3270810050201fb04030d040240010320010301c0201908040202060202019f3030030304010301ae0201db120f0104070202ed060a0303050202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e03130702328302ec12020705060101bb14111f09050201b718111f0503019107003698010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050102a70c103003020c030d090101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030601900a00,480) else (0x30c190308040d28080102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c030132c503020c102f06022fd81b4f01fd020903090c20130b02400103019d31f62a0303100103019d32970908040233c90718180404018901b532fa11090f19070331c401c02e0a07050202061801910400,430)))))) else (if page<90 then (if page<83 then (if page<80 then (if page<78 then (0x38080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a0106110a060111052b08010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad180403113001940700,407) else (if page<79 then (0x1fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232812001c7110719060301a701c106110720110710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020202a8021e1d0a0e030808016f01f8070701190f080918070b01400103200206030131d902cd041844050201bb061f011e0502018b0201c03d07040602110902400103200404030131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d05050e08090201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308101003012020020233b501032018080301400103200103020404030120200202201e0201970400,432) else (0x20200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c050301a907070a0e4106011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030102b003040729050220010308010333ef010401b53393020402af1801100402020e020202cb09070303040c020202ab28020402af010602a81d0708043001990700,364))) else (if page<81 then (0x2f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c06010303220311050202b41c0308092706014001020420020101f90309020c0c04290802100102030c0918031d0310080102c3101904060e060202a4301d0309070601202004030101e01f030609022d070260019c03211d041b070260019c0328280d060201bb06200304018101c11d03160503070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050101e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906019b0700,431) else (if page<82 then (0x20e0202040c1001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c0305020b0109180f03060803018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e200505071007014e01fd3f05130502018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02030102cf031d031b01019f070001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f019d0700,480) else (0x440020102bc09040330050120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102bf010302b445020202c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002ad030c030402ad080403180425070102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090101c0012f0107070602010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140101001a10400,368)))) else (if page<86 then (if page<84 then (0x2b70819030402b7071109170a0602020e0201291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007090805015001a8070a083706022e308d02c91f04032e32cc1804020b06030f0c180419050201f81206091711060231c401b60a1f120707070101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e0807060201b70930030401b70a2f0b040301a6070034fb0101500101084001a50300,413) else (if page<85 then (0x1001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f803042106020191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331f302b0070718050331d101f807110e022f070131d101f80721012e060102b007071107042d07012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb0708171120080102a80c0c030302bc080403211b060101ff06023018050133b301024001020810020102b007070a070702200f090101990721030302b0010632ab01f807071a21060202b1060502310a0e01a90800,419) else (0x503050410080f07020c09070c0805030c091305030c110701030c0903090c140c08013702b0030606090329020a01b00b000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a03341001ac0700,404))) else (if page<88 then (if page<87 then (0x3b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e080206080a0f0820060101f00f03061b0502030309090c0c03070232b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1401b00900,433) else (0x1f80705030401ff03020c040301e10106070a050331d101f8070a07100602042501f8030601e1010601c1010601a90702055b31cf01f80106110e0703019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a5070304050402b70302021811060202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b110701328801c206030513200601b8090006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b107210f12060101fb04030e27050201ff05011b1d05020204110d0403020418061a050232ab01ff070a07050401ff11010609050301e404180504050302b7070a070702170a0801083802023e0208030101fe0105011b05030501050c070320070201fe01061c021d060201fe01051c0719060201fe0105012a1107070101c40408090c200507014001030204020232a701fd02060635010408014c0401fb030b0a2d030801400102080201b70300,496)) else (if page<89 then (0x1ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e0709050201ff040d0b0520060101fc030c0c0a1f060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850390020102024003010401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005015101f90802160a06080f090101f9060a1719050201ce02110e02170707014f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611102001b80800,485) else (0xc0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101ff04081014050201ff0c1c080c050101ff081c0c0801c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe010908102001be0700,395))))) else (if page<96 then (if page<93 then (if page<91 then (0x2be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d001045b33ce1f030302b70718030333e8070110040120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301100404030110100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c040801c50400,323) else (if page<92 then (0x2004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120010304020e030133e804070904012001030408020202a103180d03080601041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308082001c90400,344) else (0x20e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f806011110050133cc1c04070401040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b0010502a504031110050133ca1e020302a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e01d10400,337))) else (if page<94 then (0xc010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108101001d90400,350) else (if page<95 then (0x1f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020202b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040801e50400,305) else (0x35ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9028f0200,276)))) else (if page<99 then (if page<97 then (0x1c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b10200,278) else (if page<98 then (0x19901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d90200,278) else (0x1900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d02fb0200,279))) else (if page<101 then (if page<100 then (0x6701016401016001015c01015701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194039d0200,233) else (0x3801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb0200,216)) else (if page<102 then (0x2d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902002b2ff10200152df702001804e702003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b03f10200,252) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c90200,75)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6544 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6544, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1320,0x33460d80588240116037,59,0x22b456a88e80a24143c7590c320f461eb43d48302044800080650528318065345580f52058011e816b84290b0a16f841314f81da83c3852d8c4c14660ce8cb5923f2ca6261c91609f617064fb491699701e505ea8bff980c331e6624cc0997c32f254d8cb51238247248e85280eed⟩,
⟨1470,0x674411608001b80c0052025,23,0x237447408ba0dca1e8c3d589f615aa1b64c0b198f33126604cbe19792a6c48e091c877e17064fb4916923a⟩,
⟨1320,0x19a306c02c4116037,38,0x46e88ba0f8020e43c6078e0b7c2b5436c8bc3110c3b8440e13150a502940c0b17ff331e6624cc3998132f865e8cbc953632d448e491d12380efc594c4c389f617064fb49168eed⟩,
⟨2611,0xd3783c007003701800a4014008,6,0xcc0823332f83ca0cbc8eed⟩,
⟨2611,0x78026012208b01b80c0052019,16,0x4665ea07938a6314660b6419d197b32ee3ec880909f617064fb49168eed⟩,
⟨2640,0xcd108c4162098048822c06e008,32,0x25141530353025704d613ccc6018c6243c1df85f28be617be27d85c188152fb0663ccc4998132f865e44058a33262a16184c39012260a594c9f6922d⟩,
⟨2651,0x360162091045818406e008,35,0x2ac0b628c4c0b7817485e189f6170620b4bd50f0e04625f60cc79989330265f0cbc880b14664c544c39012260a594c9f6922d067416183bf194d14a014a09160eed⟩,
⟨6544,0x6701b00b1048822c06e008,52,0x1020d506b506660b9c48cc6260cd2121e4c7899205451c4c000010d06a604ae09ac2798be517be27d85c188151e1c5f9411897d8331e6624cc0997c32f20ce83bf192a14a0398072d0a5b101628cc98a85860a5048b04c39012260a594c9f6922d⟩,
⟨6544,0x360162091045812406e008,54,0x7778920123e3554481915114be3d487c785d3192c487490f0bdf17063ca0776197a1e1c61b411897d8331e6624cc0997c32f20ce83bf194d14a039684058a33262a1618294122c130e404898296532b7e398052d93ed245a62ecc4a18bd314e62f8cc80eed⟩,
⟨2640,0x1b00b1048822c06e008,40,0x28821998487827e0d7c1a987260e26263c3130cc80e5a14b664a8528077e17ce2f7c4fb0b83102a3c38bec198f33126604cbe1979101628cc98a85860a5048b04c39012260a594c9f6922d⟩,
⟨1643,0x3841b00b1048822c0c0037,51,0x19acaf606662e2a48cc722090f0d7c1a987250e4d1c4c2f9c5f209f6102a5ea8cc48f0e330265f0cbc98a6315262f0c529928314e454498f0c4c05b40ce84058a33262a1618294122c130e4048982921d243c2f7cb298b8327da48b417f0a50⟩,
⟨1643,0x1c20d80588244116037,38,0x55816c50b782f0c335994a314c454498f121d243c2f7c4fb0b83105a5ea8787198132f865e417f0c4c05b4294019d080b14664c542c305282458261c80913052ca64fb49168eed⟩,
⟨1643,0xd80588244116037,51,0x1778390071919d03468669131d263835548a898a9329a2ac0b6285bc178639683358c4c05b40bf85281856331e3c38cc497aa330265f0cbc882d101628cc98a930520240ce890e921e0efc261c5ef965313ec2e0c9f6922d0b0c14a09160eed⟩,
⟨2640,0x1ac907003601920b104581c40a0037,53,0xcd2286e493403d817b1218243c00005450434095c27998c0329a578012116c5302c5f60be585bc331e2f0ccc48e5c2f54660490e877e1f6440484c38be717ca2f7cb2989f617060b58214866b32d21618294122c06743c6064b15bf2eca4fb49168eed⟩,
⟨2651,0x6c8c1e00d806482dc16208b040018406e016,36,0x329462f4af004f32a2a095c96497d82bac663c2de1989247248e03bf197b32ee3ec88090be717ca2f7cb2989f617064fb491682d6085219accb485860a5048b019d0eed⟩,
⟨5612,0x2000f0070036019208b03000dc032011,32,0x185e178427e06431b24095c21c83a507545fb0bec020c331e000829506be0e56383008f05930efc65eccbb8fb2202427d85c193ed245a0b5819d0c96⟩,
⟨6544,0x6eaf5919a2058822c0c205001b8064022007,38,0x94b145e31823e18c5d88f81a321a9827984fb041c083012b8244302c5f60be5998f243c1df8cbb8fb22024261c5f28be617be594c4fb0b8327da48b416b033a248065e4cbe021a⟩,
⟨6545,0x6eab64411806c032416e0b1045818406e016,35,0x5778b6218c01bca36202798d5f0bcc176812b829208721df85f38be517be594c4fb0b8327da48b416b04290cd665a42c3052824580ce8bd4197b32ee3ec88090eed⟩,
⟨2640,0x3801b00c9058822c0e2037,56,0x11b224e449808f807320ca800a020e041a1b64122024230285f20c3518632fac5f54be997d2332266407950a5b043400080bd997c14a012b05e195ec2b7e5d943bf197b32ee3ec8809098717ce2e0cb2993ed245a0b58214866b32d21618294122c06743c6064b0eed⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨2651,0xdd503601920b104581c40c2037,70,0xa140cd10ccc51741c502821a32005056a020e041a1b64122024230285f20beb17d5113e095c96484f3324a6364c5d92270d4c08681098002248005eccbc997c33023caccc49239247448e03bf197b32ee3ec8809098717ce2f945f30bdf2ca627d816b058624580ce878c0c9617862e0c9f6922d095810a433599690a5029e873e8a50⟩,
⟨2655,0x37560f0070836016208b030814006e015,43,0x297c2f512c93302003cc6e1990244e6528c5f0002257c4afc27980e30a0248e491c0be517cc2f7cb298a7a1cfa09d816b05e60ccc0c006dc84392fb00ce8cc784290cd665a42c3122c17064fb49168528⟩,
⟨379,0x3601920b104581c40c2037,55,0x652855818bd2d8a49342de14362f54660445d8cd232f801e803d817b0000086812b8a5f0ccc0c006dc843904845f60be5998f14b612b05e19238243a1df87d91012130e2f945ef965313ec2e0c9f6922d05ac10a433599690b0c14a0916033a1e3032585280eed⟩,
⟨2651,0x7e83841b00c9058825811606001b807801a005,24,0xd4c49007cc9979317633489198e250ccc01e403d901224722f9c5f30bdf2ca62e0c9f6922d085219accb48528⟩,
⟨2655,0x1bd7cd103f41c20dd04580dc032011,8,0xccc0c00a208df906742e0c9f6922d⟩,
⟨5160,0xdd583601920b104581c406e017,49,0xf5206b22f2c0c586661f4e573cc950e4c14be355411e8a5b121e00002a284ef0a5c14a810d054c20241df84c38be717be594c4fb02d606742940adf8e6002f65f2cbf2981608725f60cc78586245810a433599690a502e0c9f6922d⟩,
⟨5612,0xdd583601920b104581c407c037,52,0x41c346412219812d5035547a90e4c12062f2c52f86e5121e65dc7d91012130e2f9c52815bf1cc005ecbe5981609f60008071994a317a6498c5e04f304ae50a0bec198f0efc0b58214866b32d20ce84fb0be50b0c14a09160bdf2ca62e0c9f6922d⟩,
⟨5160,0x6eac1b00c9058822c0e2037,50,0x1b8838a19a465e445d000f0d4c237491a8ad51f0c27e450488e80d7c57b0c608e253176199827980e309e013dc12b94282fb0663c91c923a24701df85f38be517be594c4fb0b8327da48b416b04290cd665a42c3052824580ce8528017b⟩,
⟨5612,0x6f5f5919a208003841b00c904581c40c0038016806402c011,18,0x1b8838a19a2389433304f009ee095cbec077e17064fb491699771f64404816b033a⟩,
⟨5612,0x3601920b104581c407e037,74,0x491186a1a32334475f97d52d505b68a8102571c9a394096484f3324a6370c5e18c631826310c611465246a3e14af608a50d4c15144fc8a0911d02ca035f123924701df8cc3197e130e2f9c5f28bdf2ca627d85c182d6085219accb485860a5048b019d0f1814a056fc730017b27da48b4bd40eeb32fe65eccbb8fb220244900cbc997c33026624a140eed⟩,
⟨6545,0x11007e83601920b104581c409a037,38,0xb540e4c32543464a208fa7041c1998001038700f6091012104a80efc65dc7d91012130e2f9c5ef965317064fb491682d6085219accb485860a5048b019d0a5002f66604cc49428⟩,
⟨6545,0xdeb04641b00c9058822c0e2037,40,0x2b9e2f6c726090c2dca5a987128cd133223df848718142f905f58bea998632fc65eccbb8fb22024261c5f38bdf2ca648b04fb0b830a503c6052815bf1cc005ec9f6922d33026624a1415ec⟩,
⟨6546,0x3601920b104581c406e015,61,0xe92124a2948c351876302660483728bdb1d7e3d4ca8104a825923344c6e0e25318062f833304f309e013f827d923924701df8774997e130e2f9c5f28bdf2ca627d85c18586245810a433599690a503c6052815bf1cc005ec9f6922d33025ea0cc48eeb32fe50a0cbd99771f644048af60eed⟩,
⟨6547,0x33442670ce05002300e104c024011608003c81d80e206801f00e0060005,13,0x1233161824300c10b8327da48b4cc3197e32f665dc7d91012⟩,
⟨379,0x4601b00c9058822c0e2037,70,0x33303592466296cbf00bca3022664c5ed8ebf1ea6540896498c631b262ec9130f9900001a982a5821a0a9809b41320257087248e491c077e1dd265f84c38be717cc2f7cb2989f617060b58214866b32d21618294122c06743c6052815bf1cc005ec9f6922d2f503baccbf997b32ee3ec8809124032f265f0cc09989285057b0cc90eed⟩,
⟨379,0x1b00c9058822c0e2037,3,0x6644bec017b⟩,
⟨2640,0x1a6e0b8050022008b04001c40d004901b80c0022008,11,0xe6445289340db209403bf0b8327da48b41a404a2⟩,
⟨2651,0x2320d8058822c0e2037,71,0x199814012330d4c3df891a8bcc17b82940c6018c62a083d0c6f285cf0ba617482f105d00bd6121063f04a2104e4900625997932f85ea0cc0847b32fe3caccc498142f906090c3517fc331e5f58bea97d22fb048e491d1238330c65f8cbd99771f6440484c38be717c82e0cb2993ed245a0b58214866b32d21618294122c06743c600bd8eed⟩,
⟨5160,0x33a19a211884601620980458180070008,18,0x94506a60a9809b412b84f33180631890f077e17ca2f985ef965317064fb49168586⟩,
⟨5612,0x1ac8ce807802200ff07083701b00b104581800a0037,26,0x68c824e0d4c5194b770e501c981df8cbb8fb22024261c5f38bdf2ca62e0c9f6922d05ac10a433599690b0c14a0916033a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨6545,0x34dc11006c02c4116081038814006e028,47,0x297ccc795ec3302396c7c30f5217a03d4ca810f4a329a64a8a140827248048e491d12381dd265f8cbd99771f6440485f38be42ca627d816b04290cd665a42c3052824580ce852d8bcb179a56fc7300bc317064fb49168eed⟩,
⟨6546,0xd37836016208b04081c406e00d,42,0x1021a00f2095c33304f31f4e6300ca68702121e3d48cc4998132f83968cbc90120efc261c5f28bdf13ec0b58214866b32d21618294122c0674296c5e58b281616594cadf8e6017862e0c9f6922d⟩,
⟨6547,0x6f581b00b104582040e2037,38,0x920142832f26534cbe165c330257985ed99891efc2f70cc79653330c65f8cbd99771f6440484fb02d6085219accb485860a5048b019d0f1814b62f30adf8e6017862e0c9f6922d⟩,
⟨6548,0x36016208b04081c4090037,39,0x3d48a811981285065f04139240187c312c6261239247448e07d9101217ce594c4fb02d6085219accb4817b14b62f2cadf830d332639805e18b8327da48b42c3052824580ce83bf0987⟩,
⟨6545,0x1b00b104582040e2037,22,0xcc8999209440d20cca030d2f96664c7300bc306741df85c193ed245a261c2c3122c085219accb48528⟩,
⟨2640,0x1a6e06c02c415208b0388180092037,41,0xa5030da6058be5998f1ea63204a810f4a0ba63ba4cbf197b32ee3ec8809098717ce2f90b298439332256fc730194d2850490052d82d6085219accb48586067414a04fb0b8327da48b49160eed⟩,
⟨6546,0x1a6e06c02c415208b03881800a0037,50,0x1cc88a507b424d036c8244048424ecc3698162f963d48769198f1e3e5404cc48f2c2f546604cbe0c4b14a01df87d91012130e2f9cb298f1802f66644adf8e60329a50a09200a5b05ac10a433599690b0c0ce829409f617064fb4916922c⟩,
⟨6547,0x65204ce0c804582000e203701800a4032011,18,0x627198f062c09e4229030d0efc2e0c9f6922d32f665dc7d9101205ac0ce878c0eed⟩,
⟨2640,0x69b81b00b104581c40c0037,45,0x16e12de439307268e5c19a43468cbe04a809543554625999214a0209ccc9992a2850398091c923a24703ec8809098717ce2f7cb2989f617064fb4916996805ac10a433599690b0c14a0916033a02f6296ccc89240⟩,
⟨2640,0x34dc0d8058822c0e2037,48,0x3180547441384f30b7808cc12b97aa33020868cbe00021bca377062580d90bb817485281239247448e03bf0fb22024261c5f38be517be594c4fb02d606743c600bd843914b6161891604290cd665a42940b8327da48b4cc88eed⟩,
⟨379,0xd8058822c0e2037,49,0xeef126824d4c3695ce331e3794ca695bf1ea466246b514281cc03970bd519810b9c174c2e904a204a83bb0cbe0c8218980c64cbd197914a0664421c8a5b02f6594c4c389f617064fb491682d6085219accb485860a5048b019d0eed⟩,
⟨596,0xd3787e01c20d806082dc0f0070,8,0x2ba23d48782997a33025ea8cbe1979⟩,
⟨596,0x34de0d8058822c0c0037,41,0x8fa14be389872616ac1898174c12a194d325450a0adf8a4f1cb439804c38be717be27d816b033a29f03c380bd965308725f60cc79989330265f0cbc8586245810a433599690a502e0c9f6922d⟩,
⟨2639,0x34de23006c02c4116037,32,0xdc0596cb01994d0efc261c5f216531e1c6058782997a02f63d482f3025408725f60cc79989085219accb48b8327da48b42c3052824586604cbe1979⟩,
⟨202,0x1a6f06c02c4116037,40,0x1941a98000128a04341530135825709e66300c630a4f0ba4095021c97d8331e6624cc0997c32f248783bf0be517cc2f7cb2989f617064fb491682d6085219accb485860a5048b019d017b⟩,
⟨596,0x19d0cd108c42300b104c022c06e008,19,0x4a28353054c04d6095c90f077e17cc27d8c6304f331802f942c30bdf2ca62e0c9f6922d⟩,
⟨2639,0x34dd9a211882c413008b04001c006e011,43,0x1f4c26803020f461b94452832a05741144159080b29f01b6478618142ff8663cbeb17d52fa65f6012a04f331801df8cbd99771f6440484c38be517be594c4fb0b8327da48b4cb482d60b0c0ce89200eed⟩,
⟨2640,0x2320d8058822c100037,59,0x5e2c7c2977114125e0c37295ff2e6e0ca844d16bf08a20ac86258318101665f077594f82f506604cbf8f0c33126050bfe198f2fac5f54be997d80efc6618cbf197b32ee3ec8809098717ce2f90b2989f617064fb491682d60b0c0ce8ca68a4f019405ec214866b32d214a09160eed⟩,
⟨2651,0xdeb08c02800d8058822c0d2037,34,0xbc58f852ee21b70bc18f7e2bfe596cb9b889a1da21df8cc3197e130e2f9c5f20b83329a5ea0cc4880b29f03c30cc7997b32ee3ec80bd965327da48b480900ca⟩,
⟨3622,0xdeb08c02800f906c02c4116037,29,0x178b1f0a5dc436e17831efc57fcb2d97371e141df8cc3197e130e2f9c5f20b832ca64fb4916817b329a5ea0cc4998f32f665dc7d91012⟩,
⟨3622,0x6f582800d8058822c100037,46,0x5970ab30dca13f827d82570a6a39802f30f531c4c61dcbfe047a14b61df8774997e130e27d816b033a149e10e45280586245810a433599690a502e0c40594f81e18663ccbd99771f6405ecb2993ed245a40480650eed⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨3622,0x37ac0d8058822c100037,50,0x268832a0a6c095c79c010e0274050c07195ff000c3c28bfd82b130246044713080b29f03c30cc7877e32d648fccbd99771f6440484c38be717c8594c4fb0b8327da48b416b05860674653452780ca02f610a433599690a5048b05280eed⟩,
⟨5160,0x37afa6e08c022c10003701800a4032011,19,0x34f80580e602eca00181869239247448e019d04392ffe1b64c0b077e17064fb49168eed⟩,
⟨6545,0xd3688c02000f006c03501700a903801840b2019,12,0x2be83b5c62485e80bcc1748cbf197b32ee66107870eed⟩,
⟨2639,0x1b00b1045820006e005,61,0xb0a1efe1b9491985451cb63980cc89358257c62ec7cc854c0ccc095c048017e01c602445f38be517cc2f7c5f209f605ac0ce89200a4f08721b64c0b077e17063c207950f0e29f0209ca140e2614a010a433599690b0c14a09160987247448e491c00ca2ca64fb4916817b32f665dc7d91012⟩,
⟨2639,0xd8058822c100037,56,0x332012c070a945e246a4a587c306a63182282435f18bb0dca13cc27d82570434000852799811e1c3c20a7c0827285060587130a50247248e891c121e0efc65dc7d91012130e2f945f30bdf2ca627d85c193ed245a0b58214866b32d21618294122c067405ec92000ca⟩,
⟨2640,0xd9108c01e00d8054822c10206102c80e0060019,17,0x165b1892242473085d232fc65eccbb8fb220242ca0b298b8327da48b4ca68eed⟩,
⟨2640,0x2300d805882a4116037,51,0x355472615ec14be3dfc7c30bd417aa3b5ca7f15bf1cb6398052817cb33025ea4cc78f0e1dc43c20a7c197e32f665dc7d91012130e2f9c5ef965313ec05ec527843917064fb4916992a04a8490006502d6085219accb48586067414a09160eed⟩,
⟨3006,0x4601f00d8058822c0c0037,53,0xd632e5c2ef872696ac0bb009e07c505eb11343d4ccc30ee932fc2f9c5ef9653149e10e45c1992a04a8490016b04290cd665a4786017b3308396ccbd99771f6465f0cc09989331e0c3473013ed245a202c528101201941618294122c06741df84c38eed⟩,
⟨3006,0x2300d8058822c0c0037,40,0x2f065dc4aff95d01e142ef872d97a83312663c18695bf1cc01df8cbd99771f64261c5f38be41706594c9f6922d02f6653412a124005ac10a433599690b0c0ce8294122c1016294080900ca⟩,
⟨596,0x11806c02c4116037,44,0x186e57fc7a88d87331e0c34bb28bc50bcc17686e085d2177c202c528194d04a810e43bf197e32f665dc7d91012130e2f9c5f20b832ca64fb491682d6085219accb485860a5048b019d017b248003285278eed⟩,
⟨2640,0x23208b038019007c03701800a4032011,33,0x21a0a1e00083d480b81d640a8c3ee0c3213ec2e0c9f6922d300c5f4879583181dd665fccbf088305645ff0bea82d60674663cbec197b32ee3ec88090eed⟩,
⟨3006,0xdeb66884620e104582040c20440120044010005,15,0x199801a8fa71be43df85e28b8327da48b4cc3197e32f665dc7d91012⟩,
⟨202,0x6c02c4116037,50,0x7300bbe00000890bb2830204c630303d28a5009e6630052d82b2101653e078618142ff8663cbeb17d52fb009505858b28149e03280bd82d6085219ac2c319690a5027d819d077e32f665dc7d91012130e2f945ef965317064fb4916922c⟩,
⟨379,0x2320d8058822c102008,45,0x2800d4c199891a8fa7318c6534b2d8f0a262a3e147bf0f511e182f185e28d4b1eb22f0c5c19653330c65f8cbd99771f6440484c397651cc027bc06513ed245a5f20bea996932d44900cbc997c33026624cc797d8⟩,
⟨596,0x1baa13308c42f011c08803f41620900458200052019,55,0x2a982f30f3811343d4cb18965632b0642466296e52dd4334414384300d0019987d3921d247a3ba4cbf197b32ee3ec8809098717ce5d9473005c005b20ce8214996909e66300cb5124032f265f0cc0998917ca2f7cb298b8327da48b496498de247048e444f8eed⟩,
⟨1320,0x35902660cf044016208b00c8044010004,12,0x4880838254800e042600083bf09872eca39809f6922d⟩,
⟨251,0x23108c82c412008b04000d8052019,33,0x1cc01f604e800e052812200950c63077e130e27bcbf017d32f905f54c3c17d60b802e0c9f6922d05b20ce8214996932d44900cbc997c33026624cc797d8⟩,
⟨596,0xdd507e02500e106c02dc13009004580c0052005,27,0x3aacae807dd11343b440a1811132d648fcb29997e1dd665fccbd99771f6417002bb997932f86604cc4901217064fb49168eed⟩,
⟨1643,0x6ea84600f906c02c4116070,28,0x2f065dc4aff95d01e142f9c5f20b832ca65d944f793ed245a5ea0cbd99771f6440484f2997932f86604cc49239247448e0065194d⟩,
⟨251,0x2320d80588240116029,51,0xc0c44d0f530cd63c6096498dc318814a012a194d01f610a45c18ee932fc261cbb289ef27da48b4bfe17c82faa3baccbf997b32ee3ec84f29239247448e0065196932d4490044f817b05b215dccbc997c33026624cc797d8202448b019d0eed⟩,
⟨251,0x11906c02c4116029,36,0x44a3a4800107a502220abc150089d262a03ec16c833a2ca665f84c397fc2faa3baccbf997b32ee3ec82e0057732f265f0cc09989331e5f60809122c17064fb49168eed⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨251,0x8c836016208b,58,0x5d209160bcc3afc7a994fe318c14a006c84ac02f63c3416b14f80852209c40e80fb32d265a84f28577248065e4cbe0eeb2f506604cbf998930f05f20c35198f2fac5f54bec1239247448e019d0b832ca63ba4cbf197b32ee3ec8809098724585d9473009ef01944fb49168eed⟩,
⟨379,0x3344118058827c12008b02c0064010007,20,0x257c3e6433305010a9809d010b0271202448e491c077e17ca2f985ef96530b802e0c9f6922d⟩,
⟨596,0x359011006c02c411605000c8044010004,24,0x9e6095cc5e020f31840910294077e130e2f945ef965313de032807d85c017064fb4916800232d44900cbc997c⟩,
⟨14,0x1ac807903601620a904581e00e206800c8044010004,41,0xf851a5648d400718c629fc24587a9986b331e5f24be5825409582e0cb2999861dd265f8cbd99771f6440484f29239247448e0353021300045d944c38e6013de03289f6922d248065e4cbe0eed⟩,
⟨14,0x6d381e00d805882401160680140064010004,36,0x2f96663c12a0f0c1a7c00382f3017b0d4c084c214996932d4209c920197932f86604bd71987247248e891c197b32ee3ec880909872eca39804f780ca27da48b407d8002⟩,
⟨1643,0xda7eb1c1e0070,4,0x2f523b707710eed⟩,
⟨2639,0x2200f306c02c412008b0388064010004,15,0x12b012a042932d265a892017742f545e28bc10e6013de03289f6922d⟩,
⟨2651,0x6c8f4dc0f907903681b00b104580a0032015,16,0x318013cca8e996a104e490091c923a24702f9c5f28bdf2ca62e0c9f6922d⟩,
⟨2651,0xdbe83c81b00b104581c40d002800c8044010004,65,0x145d0d483458279990b31806520ca68ab02d505b1468d0c4c32f2296c6f28f500bbc179821e027104ae22ec77c8212041c083c1cc998112682458122023d04a812b01099238243c48f491f877e130e2f945ef96532eca03ec2e000022f96609cc36998f32fe65eccbb8fb220242f0c73009ef01942e0c9f6922d⟩,
⟨14,0x1e00d805882401160680140064010004,54,0x352128a0432153012b84f431806318ca68ab02a6866047a8197c0bde65e8cbc953632e065a8cb4840b0852296c527866b2f96663ccbf8eeb001c48e491d1238243c48fc3bf197b32ee3ec88090be617be594c73009ef019403ec2e00b8327da48b40010eed⟩,
⟨2651,0x668c33c0b1045806402e007,12,0xd484a2810c854c243c48fc5f30bdf2ca62e0c9f6922d⟩,
⟨2651,0x1ac9d4ee68c2200f907403601620900458064010007,35,0x4a58a2e8d1a0d4808381098244085234f827a027104ae296cc6018c6329a2ac0cb8196a243c48fc3bf098717cc2f7cb2997651cc027bc06500fb0b802e0c9f6922d⟩,
⟨3006,0x6b2734411007c83c81d00d805882401160780388064010007,33,0x15f41e3463002798257041e09106f284ac1ad410a414919690efc261c5f38be517be2f90b29922c2eca39804f780ca01f617005c193ed245a3cb0cc41981⟩,
⟨3006,0x1ac908803c81e00d805882401160710348064010007,12,0x32f254d852d996a177c3b047691239247448e07688eed⟩,
⟨3006,0x8803c81e00d805882401160710348064010004,15,0x950256042932d265a8920197932f82ef873009ef01944fb49168002⟩,
⟨14,0x3c81e00d805882401160710140064010004,48,0x244c15300078257042613cc21498c0318c65a4a7f196a104e2794920197932f8660475f9989331e5f2c5df1239247448e03bf197b32ee3ec8809098717ca2f985ef96532eca39804f780ca01f617005c193ed245a00080070eed⟩,
⟨14,0x1e00d805882401160710140064010004,11,0x663cbe59775149e5e28bc1000e32f665dc7d91012⟩,
⟨14,0xf006c02c412008b0140064010004,30,0xbd8d3e001e0950109842932d265a8920197932f85f2ccc0998f1e1c3c30007000232f665dc7d91012130e5d9473009ef01944fb491680fb⟩,
⟨2639,0x8803c01b00b1048022c0f007002e01580a805002400a0010005,53,0x1436249a3344333007b014e090821498c032d25778cb50ed8104e27949200c4b32f2379478f997c2fca357c79519812f52663c76b8f0e1dc43c3091c923a247048743bf197e32f665dc7d91012130e2f9c5f28bdf2ca62e0cbb289ef01944fb49168eed⟩,
⟨3006,0x668823811006c02c412008b03c01c40b805002400e0010005,36,0x32942ac0b6298bd1ea44934bd51981286c65f045d8cd20ccc3130cbc807a00f6029c06c8242085265a491c121d0efc261c5f28bdf2ca62e0cbb28e6013de03289f6922d⟩,
⟨3127,0x6744280110058822c10006102800e005001f00b8044010005,16,0x15ac2b5437287e800f40f38055823d011248e83bf0b832ca64fb49168987⟩,
⟨3622,0x37afbab118838412008b04001c40b603e01c00c003e010,5,0x3fe1f4e19b84879012⟩,
⟨5612,0x37afbabcd188c44480f9058825812008b04001c40b603801b007c028010,26,0x9ad12bf13b80ff8af304c60d6826945840e262024261c5f28be617be2f905c196532eca39804f793ed245a5f94c6318e4⟩,
⟨3006,0x6f5c2200d805882401160710140064010005,54,0xcc495ec186e1a907cc994a329054745580de51ea41778bd519811dcc65f06261979104c54d8cb8196a177c6058bf29012247248e891c123f17ce2f985ef9653023a00fc6e08dba1a7c00f8730176513de03282a6025701c603ec3bf05c017064fb49168eed⟩,
⟨2639,0x110078036016209004580a0032008,31,0x65a4214996a01b24900cbc997c33026624cc78bbe149e047401f826401c6175c6dd0d3e007c00382e00b8301f61df8730176513de03289f6922d⟩,
⟨14,0x78036016209004580a0032008,19,0x65a4214996a01b24900cbc997c33023c20cc4998f2f96293c0070e6013de03289f6922d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨2639,0x118838416209004582000e205b028005002000c,37,0xcee1260334874594361bb43dfc9268fa707fc0d50809121d0efc261c5f28bdf2ca62e0c9f6922d2fca61b4cc79989330265f0cbc953632d465a42149238247248e8c600eed⟩,
⟨3006,0x26611882c412008b038814008801900a0040018005,27,0x3e9c7bf83fe09da03d02ef0d6a149e4048bb2998f33126604cbe19792a6c65a8cb48429247048e491d0bc31cc02e0c9f6922d⟩,
⟨1519,0x69bc4940f807802c40c2019,7,0x17bc7a90ed21e1c6604cbe1979⟩,
⟨3127,0x1a9d0e403a01b00c904401c40c2051,6,0x8dd0d1a19a4348066d997c⟩,
⟨3006,0x4cc23105882401160710280064012005,8,0x177c01b003004f4318010a416b033a⟩,
⟨5612,0x36a1ac90e403a01c20d80668324110054,9,0x16922ef035ccb3b1675236446d4b531981⟩,
⟨2966,0xda86b244cc1fe0fe07e83d80f907803901980b104581700a004d,30,0xb200ef91cf25cd049c96582c5a58645cb0cec2a843a6091d1238130e2f9c5f28be62ca65d945e18f0e1cc02e0c9f6922d30da663ccc49981⟩,
⟨14,0x3c01b00b1048022c050019,78,0x8da968e2d5059601e08f7f073633b877a09301d163a9c5cb0cd22bd8293c2ef0dbc1b74175c10b020100042ef827a0c3731fa6554c99195a329c6300ca599493290653455805ef30da2f0ccc78f0e33125458cc08eec32f83130cbd19792a6c65c0cb51969081610a416b02da05fc00388091239247448e019d077e2ca6261cbb28e6013de032807d85c017064fb49168eed⟩,
⟨1268,0x36a1a9dcd107201d00d8068032416208b04401c8032011,47,0x3c68c60168e0bcc13cc68d027104ae0838107800200f6091011e84a719a446d4af6098717ce2f945ef8be42ca65d942e017aa331037946b5029201f60b5819d122c0efc39804f780ca17064fb491697cb331e6624cc0997c⟩,
⟨2639,0x6c8f3441c9079036016208b038016c032008,23,0x17981370ddb09e66530c6018fe31f663e8c7f877e17ca2f7cb29922c1cc027bc06500fb0b802e0c9f6922d⟩,
⟨3006,0x6c8f344189079036016208b038016c032008,22,0x2f3026e1bb613ccca618bc312c624cc49077e17ca2f7cb29922c1cc027bc06500fb0b802e0c9f6922d⟩,
⟨6544,0x1b50d4ee6881e20e806c032416208b04401c8032011,21,0x4f42d585d945278d6a052403ec916077e1cc027bc0650b8327da48b4bd5198132f80b5819d0f18⟩,
⟨6545,0x8c044011606102480c0032011,14,0x1078244000409c4250811d0ba41df82e00b8327da48b416b033a⟩,
⟨14,0x1b00b1048022c050019,43,0x13d0b5616c1189866447c60bbe149e5f2ccc799891ad45ea8cc082921dd865f016b196a32f43ca0cbc840b102c202ca7c0f18001c404819d077e1706594c4c3922c2eca39804f780ca27da48b407d8eed⟩,
⟨1268,0x6eaf344231070826011608003880f8070030,9,0xfa71218243c8090b8327da48b4c0b198f⟩,
⟨2639,0x1b00c9058822c050019,64,0x26b4277092295e60ccc1ad026306ba161013d0353128a0bbc1530137025705fc13cc8a518c031c86318c54994d15605b1498f121d243c1df84c38be517cc2f7c5f2122c2eca03ec2e0082d260a17bccb508152f542f0c78713151cc027bc0650b832fca663ccc4998132f865e440e800e2ca64fb4916923a⟩,
⟨14,0xd8058822c050019,24,0x62031642e90c4c149e2f0c787198132f865e440e9315001c48e819d0b832ca6261c73009ef01944fb49168eed⟩,
⟨1268,0x36460d8058822c0e2019,54,0x10c86a600044a2809d054c09aa095c58404f309e86300c63194d2ba265a84f292401ea426847908f27110c22504428bc3247248e891c121e17ca2f985ef965324585d9473009ef019403ec2e00b8327da48b416c8ed10618663ccc48987001c1df819d0eed⟩,
⟨591,0x1b23d3707e41b00b10458200032017,46,0x3728ad6079c093c1220d3e04dc1a982798f9931806520ca6901224721df84c38be517cc2f7c91617651cc027bc06500fb0b802e0c16c800e06745f2cc0b198f331210a4cb4996a24804c5478704f42ca64fb4916854c⟩,
⟨2639,0x6c8c0f20690308104052019,6,0x2e6088830f4663ccc48eed⟩,
⟨591,0x6c8f4dc0d8058822c100019,35,0x13cc12b98c0049e6534af0196a13ca490091c923a24702f9c5f28bdf2ca603ec2e002d91da23d48527830c331e66244c3877e0674003873009ef01942e0c9f6922d⟩,
⟨3006,0x6c8f4df9d006c02c4116019,40,0x1f1866405df04291ad465a4163196a202448b073009ef019403ec2e00b83113e0b6476893151e1c13d0b2993ed245a3ca0449030c331e66244c3800e0efc0ce8cbe19791dd85eb4cbd0eed⟩,
⟨6544,0x6c8f4df9a206c02c4116019,40,0x8526640cb48f2811243bb0cbd0f8c312e65345581970177c3d485278e6013de0328cbe19790b802e0c768830c331e66244c3877e0674227c00713151e1c13d0b2993ed245a40489160eed⟩,
⟨1268,0x3647a6f06c02c4116019,68,0x7fc020403d8fa719a42ee0af607dc1b74175c012813a028600f8071800014b6664060891b21f1863f4c4b994b329a2ac0cb80bbe2d583bb0cbe086e112465e87941979202465ac91f922c2eca03ec2e0089f05b25f2cbff8ed1262a3c3827a16531ea4293c186198f3312261c3bf033a001c39804f780ca17064fb49168eed⟩,
⟨591,0x1b2306c02c4116019,39,0x13ccc60026e329a3704af0196a049e279492004f41ea4293c768830c331e662491c923a24701df84c38be717ca2f7cb29922c2eca39804f780ca01f617005c193ed245a0b64007033a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1268,0xd8058822c0b0019,30,0xc6092263176003c279854c051609b813880470efc2f945f30bdf2ca648b007d85c017064fb491682d9001c0ce8cb5124032f265f0cc0824f⟩,
⟨2639,0x23007903a419208b03c00c0052019,12,0x331e3d4418616c41da20ce83bf197e32f665dc7d91012⟩,
⟨1320,0xd8058822c032015,61,0x131508522274294030c2f96663c7758f511ea0577852798c1318062ec27980e30efc65f84c38be717ca2f7cb2997a813ca48e491d123832d265a86f28d5f058c4900cbc922c05b20ce82e005af001c2e0c07d997b32ee179862585d209e839804f780ca27da48b4cbe1981049e3ec88090eed⟩,
⟨176,0xf806c02c4116019,60,0x133a1b940970ad60fb802c00a1825408524c5444b889d06186058bff97cb331e3bac7a88f50247248e891c077e32d648fcb29997e130e48b02e00b8305b2003819d17a81e5465eccbb8fb2202465a4cb5124032f265f0cc0824f1b8234f8bb285d20bcc13d073009ef01944fb49168eed⟩,
⟨302,0xdebe68836c19c05b82c412c08b02d80e006c029012007c028008,21,0x4c60d001998923135a13ac1f8414a17ff2fca48744c38be617be2f905c196531cc027bc9f6922d⟩,
⟨596,0x1b4ed9086d82500f905f02dc070030014809002e008,5,0x15e31d5614ec14f8294⟩,
⟨2639,0x4620f706c02c4116019,70,0x48606c524a23e14b8815e62bb64874cc30be51bca370427a176530245fec12a0eeb32fe663c09718c01abe0b1891605af1cc027bccb5013a00000864353128a318c153090f0bdf2480639005802570a5003ec3bf09e532f265f0cc0824f247248e891c00ca05b20ce800705c017cc2e0cb2993ed245a261ccbf197b32ee3ec88090eed⟩,
⟨302,0x23106c02c4116019,65,0x4c60d001998923135a13b8293cbf017fa04a83baccbf998f025c04e800002190d4c4a28c6018e4318c487490f197e130e2f985ef8be42ca6279491c923a247065a86af82c6248065e4cbe1981245816bc73009ef0194093ccbd99771f6440482a602570a5003ec3bf02d9001c0ce82e00b8327da48b40580eed⟩,
⟨14,0x6c02c4116019,38,0xafa15f32d8804b80580c4b0ba413d06f28d5f058c4900cbc997c2f50660412785af05b200382e0033a32f665dc7d9101217ce2f905c1965324585d9473009ef01944fb491680fb⟩,
⟨176,0x3f00f906c02c4116038,43,0x1f7875402af1240247c62c82fc189820585e196c51dc83b4c7688ab01eb42e0cb2989871cc027bc06513ed245a3ca0cb8196a0b0c3bb0cbd17aa2ffe61b4cc79989330265f0cbc8577001c40489160eed⟩,
⟨251,0xd3782000f206801c00c0052008,15,0x1f7c7458ab30f4a1ebc15782a02ffe61e8cc79989330265f0cbc8eed⟩,
⟨302,0x3380e104c022c0f207103401840b6030014809c030009,21,0x12331bb41568745867a0fa40bc4cb5923f331e6624cc0997c32f215dc8090bc417064fb49168eed⟩,
⟨302,0x3a41b00b104581e4070029,53,0x93a1d6834f85598aa61d161ebc3d8878c025c62f0c52914a263c3b50626042905b60b9c17f00fb0674261c5ef96532eca1614cb5923f1e505ea8bff986d30f4663ccc4998132f865e45560ed117882e0c2bb800e202448b073009ef01944fb49168eed⟩,
⟨302,0x1d20d8058822c0f2038,28,0x122a31307849516104c04b891c923a24702e0c4c38e6013de03289f6922d32d41618bd5198f33126604cbe19790aee0038809122c⟩,
⟨591,0x7f039c0d806482c411608003881a00a004d,40,0x2d50345868d0eaf1a523e1874c0e8b124c33b0494121e247a2f9cb2997651e503bb0cbd09341df2245873009ef019461b4cc79989330265f0cbc8577001c4048916098717064fb49168eed⟩,
⟨753,0x4600d8058822c070028,59,0x3a60b3b0dda197c5a986620cd2049e3bd049a0c4c155812b048a8ed21e1c53e02148826103848e491d1238243a48f4b2989872eca1614cb5923f32d41618776197a30da663ccc4990a322065645e20f5201606534cc0997c32f215dc007101224582e0c73009ef01944fb49168eed⟩,
⟨753,0x23006c02c4116038,49,0x24f186e334878715ec262a313021482db05ce0bf854500fb111e0bc40970bc41ea402c0cac994d322063fc19d0b832ca6261cbb28e6013de03289f6922d0b0a65ac91f8eec32f461e8cc79989330265f0cbc8577001c40489160eed⟩,
⟨1268,0x6c032416209104581e40d0038,24,0x5fc452807d931e102a261c5ef96532eca15dc809196a0b0c003891618a905e22f105c18e6013de03289f6922d⟩,
⟨1320,0x118836016208b04001c40d005c02d814009a011,42,0x1b083870c321a0091a88f30ab43e187458fa71194249849289280efc65ac91f97650b0c3ca0bf298c6122c39804f780ca17064fb4916893430da663ccc4998132f865e42bb800e202448b04c38eed⟩,
⟨1561,0x3f01b00b104581e40e206f036816c070028,32,0x15aa1fa057008cf11da3dfc487923a2ca6261ccb50586310e2f107300dba175461e8cc79989330265f0cbc8577001c40489160b8313de03289f6922d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨302,0xd806482c411607903881a00a0038,82,0x4f217152e4656dc8e8947d2c6257b04d2992632b063f02251908320c6424c83855a19885b947d386192d4c33482940dba1de82ea849a0916243a48f44c38be717ca2f985ef8be42ca65d942c30eec32f46058c3698c631c804b8545187a331e6624cc0997c32f237945560bc425923c6091c123931bc0bc422b042909e81614cb5923f1cc027bc065077e0aee0038809122c17064fb49168eed⟩,
⟨302,0x3e01b00c9058822c0e2038,23,0x12b0097042909e83af873009ef01944fb4916858532d648fc7940f52330265f0cbc8577001c40489160eed⟩,
⟨1268,0x1e20d8058822c0f2038,26,0x16b80fb1d98205821494f8262a0ce8b2989870b0a65ac91f8577202465a82c3000e24582f105c18e6013de03289f6922d⟩,
⟨302,0xf806c02c4116038,22,0x626012e122a3c3827a0f521706261c73009ef01944fb4916998f33126604cbe19790aee0038809122c⟩,
⟨1110,0x36016208b0388124070011,52,0x1f0c1a7456d86c10dca2b5856a88d50fd022e81cc825006900b6022b1239247448e019d077e2ca65d94cb505862f966058ca400b0025c320848f986d331e66245e18b83130e316473009ef01944fb4916998132f865e47940577001c40489160eed⟩,
⟨1110,0x1b00c8058822c0e2038,38,0x9268e730ab4452833d8f8f102a4c1421484561904313090e898717ca2f7cb298b832eca39804f780ca27da48b42c2996b247e15dc809196a0b0c003891618a93180625c1788eed⟩,
⟨1268,0x3601920b1048822c0d0038,35,0x8940010e8b02741e9415782a005fc452898f0815130e2f7cb298b832eca27bc06513ed245a65a82c317ff331e6624cc0997c32f215dc0071012245862a41788eed⟩,
⟨591,0x1b00b104581c40d0038,48,0x1d3059d84978cbe2d4c33106690ef4049e24d0256042909e8487491e89872eca1614cb5923f1dd865e8c36998f33126604cbe19790aee0038809122c32166520c831955329202c00970bc31cc027bc0650b8327da48b422b0eed⟩,
⟨1268,0x8c44420f90708324152098048022c1000710320140060018,42,0x1058002070e023c2ad165f1f4e3dfc6770cd229463bd0bc194b112603a60745877e1706594c9f6922d1dd865e8be597e530da663ccc499552d8a6604bd5197c32f215dc80904290b0a65ac91f8eed⟩,
⟨1320,0x1b00b104581c409a038,51,0x2e5867e0ce81dd865e8ca7195a329064c8caa8f181d4e13d025604290b0a65ac91f8826247048e440e0885049e3ca0cc0997c32f215dc809123a32d41618b298456178639805c19949016004b8178800e2eca27bc06513ed245a48b04c38eed⟩,
⟨1561,0x3f41b00d0058822c0e2038,39,0x3d80b8b974a2cea3dc8a3e8cbd2cc05b9491d121d247a2f9c5ef965317065d944f780ca27da48b4cbe194e32906418caa994932526530058012e08ac334829419790aee0038809122c⟩,
⟨2002,0xd6483f01160710328184070030,14,0x57e0df116103dfc4879653310e663ccc4998117862e0c9f6922d⟩,
⟨591,0xd8058822c0e2038,44,0xc325a983e90cd20a5013d02560429104c2070442824f08ac2f0c91c923a24702e0cb2989872eca39804f780ca27da48b42c2996b247e65a82c30f28330265f0cbc8577001c404891602f1329202c00970eed⟩,
⟨1110,0x2310fe03f41f20f107082601160610180060022008,21,0x23d094e0e1c669055a2cac3e9c3bf196b247e594c9f6922d2f96663ccc4998132f865e42bb9012⟩,
⟨1320,0x6701c20c9063826011604d00c004401e00d,17,0x168e1a3448c8107055a00040e1c03d996b247e594c9f6922d32f865e42bb9012⟩,
⟨1320,0x39019c07883a01c20d8064826011608804001f40b805001800a4030011,31,0x2ef074d8d841d3057b065a0cd20a5008f412204540efc2e0c9f6922d1dd865e8be59887331e6624cc0997c32f215dc80902d7067446d4b560eed⟩,
⟨1320,0xe406701e20e8070836019209804582200fa06101800a4030011,15,0x46e86690d1a094e12a42940df132f865e42bb9012178a2e0c9f6922d⟩,
⟨176,0x6c02c4116038,50,0x44904720a503dfc22b02d71f18205821494f8262a3b4c787024f31fa6554ca5994901603d68097189731800bc419d1653130e5d9473009ef01944fb4916858532d648fccb505861e505ea8cc79989330265f0cbc8577001c40489160eed⟩,
⟨302,0x23106c02c4116049,59,0x3e9c7bf855a131e132056a87e8073208d0128034805f6247c641033a0efc261cbb28f282f9661b4cc7998909f426705608ab9156e12b078714f8104c48e091c998132f865e42bb90121cc027bc06504291038217c0580b83247465a82c3165327da48b42c2800e32d648fc9160eed⟩,
⟨591,0x23107e836016208b,66,0x7b017172e9459d47b9147d197a5980b7296a619a410c0c949955320c65382ad194c329265207d39524243a48f45f38bdf2eca39804f780ca1dd865e8bf2998f331213e855b0f5215706604cbe1979104c48e091c84291038217c0580b83247465a82c3165327da48b42c2996b247e31300970577001c40489160eed⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨302,0x118836016208b,54,0xca495ed09e83a6057e0df11efe093c626012e130e2f9c5f217651dd865e8c43998f33122ad855c8f52157012b078714f8104c48e091c998132f865e42bb90121cc027bc06504291038217c0580b83247465a82c3165327da48b42c2800e32d648fc9160eed⟩,
⟨14,0x36016208b,43,0x2bf06f88f7f1d305490a8f994d025c3c38a7c08261ea42ae442f8ab8156c02c0c43998f33126604776197c32f465e4cb505770b0c003873009ef019448b08091239247448e05f38b832ca64fb49168eed⟩,
⟨176,0x1a6fcbb03e41620a904582000c205c,24,0x2d701c8062604ac060c3c3821494f8260a0ce83bf165327da48b44c38dca001c6158cc79989330265f0cbc8eed⟩,
⟨202,0x1a6fce883e41c20d9054022c0e2061,15,0x8d017e0c591bca3130b9c96b806742214794198132f865e440b0eed⟩,
⟨302,0xd37e7441f80b1054022c0e2061,25,0x7900b7c27bcbb280ca15fa261cbff998f16143d486d50df1178a2e0c9f6922d1efe66246e5000e330265f0cbc8816⟩,
⟨591,0x19d113384a011608001f80c0052011,10,0x18107d80b7c56fc4f7833a10be2e0c9f6922d⟩,
⟨176,0x69bf3a397607e02c4116061,33,0x89208e45ae0bb2824f08524c54787012e0dd6217c40b00b01ea436a85e28df10efc2e0cb2993ed245a261c6e5000e2ffe663c7bf9989330265f0cbc8eed⟩,
⟨302,0x1ac9ce8838416e0b1054022c0fa037,13,0xbd410823d48b5c0905102c2e0c9f6922d130e0038cc08eed⟩,
⟨176,0x34df9d1cbb03f016208b,29,0xc4c060c5ae05e60a461e1c10a4a7c1305025c56fc4f78e5a1cc002c07bf833a1706594c9f6922d130e37280071989330265f0cbc8eed⟩,
⟨302,0x34df97605882a4116060,26,0x1830bcf18985ce4b5c0a461e1c10a4a7c130506742e0cb2989871b940038cc0997c32f239684f795bf1cc04fb49168eed⟩,
⟨302,0x34df9d1cbb02c4116060,23,0xb9c21482c0262a3d4852316b8120a205809709ef1cb43980b2993ed245a261c6e5000e330265f0cbc8eed⟩,
⟨704,0xd37e7441c20b1054022c0f2061,19,0x3130b5a02db1bca03ec43c0ecc17880ce84c3800e32f865e442f881617064fb49168eed⟩,
⟨202,0x1a6fce887f01fa0e105882a0116061,29,0xd4d06345ba87870892189858b406516b81ea40b0073b033a130e2f94b298dca001c663ccc4998132f865e442f881617064fb49168eed⟩,
⟨753,0xda86b273a226711803f41f20c9058822c0c2029,33,0xf0e0f205e0075617710b7c5864af18e6a2ba65824b6296b72f6448e84c38be717c82e0cb2993ed245a0038bd517ff331e6624cc0994d32a665644f795bf⟩,
⟨202,0xd37e7444600fd05882a0116061,28,0x1d981bec5e20f5205e224144f79765019420583bf0b8327da48b44c38dca001c3bb0cbd181630f4663ccc4998132f865e4cac8eed⟩,
⟨753,0xda86a743f81f807e83c01d00e004581840b0050,26,0xbbc15e32dd25754669165f148c33a06fc95bf13de1c80bb2877e2ca66158cc7998917863c38cc0997c17064fb49168eed⟩,
⟨202,0x34df9d1cbb08c016208b,35,0x2a6455c0de51ea45ad0b5c02f12a2c31301830bc309583c3821494f8260a0328cac994d06742e0cb2993ed245a261c6e5000e1dd865e8cc0997c32f202c00970eed⟩,
⟨753,0x6b241e00e106c8324100041,9,0xa99157037947a916b42d703728cc08eed⟩,
⟨840,0xb10548260116018,46,0x344055a1ad449346ea8df90e441c801788c4c060c2f0c2560f0e085253e0982833a243a1df84c38be517be594c5c193ed245a37280071856331e6624cc0997c32f204b8c6000ca32d416182bb90120b0a65ac91f8eed⟩,
⟨1110,0x4ce0f90588260116018,40,0x287c49342ad068011f03e18ae996c52d6e48745f28bdf2ca62e0c9f6922d001c5ea8c0b198f33126604cbe1979016004b8c6000ca0aee40482c2996b247e56fc48289ef0690261ccb50586⟩,
⟨1110,0x2670588260116018,28,0x1d981bec5e20f5208ac1df85c193ed245a261c6e5000e302c61e8cc79989330265f0cbc812e32d416182bb90120b0a65ac91f8348⟩,
⟨176,0x588260116018,29,0x67b11245ae02ad0f521f4e0b00bb28456102c0d20065012e01606604cbe197932d415dc2c3058520244fb4916996b247e261c0070eed⟩,
⟨202,0x1b23058822c0c2018,40,0x1898110c250866a05001a987cc98920aaa3e38c0b17cb29f0663c7871989202448e44c38be617be594c5c182fe23963994214996932d429984f797651cd84fb491691ce229a003891080b0⟩,
⟨302,0xd3703c81620a804c822c0c2049,32,0x1ea0219c649887110de11bc4139239247448e0cbf197b32ee3ec880909871b941284214996932d429984f797651cd84fb491691ce229a00389108eed⟩,
⟨202,0x58822c0c2018,69,0xf862ba61b3835886a61f3262ec331028215a81c883718e6a27ae32182421856304e6058be5998f1e184748a7c089f025c1284625997932f83ca8bd41981019410a4cb4996a14cc27d8adf89ef2eca39b07329239247448743bf197b32ee3ec8809098717ca2f985ef965317064fb49168dca24420bf88e711cb229a00380580eed⟩,
⟨302,0x1b2207802c4116018,42,0x5ed8a1530f0663cc129827090828fc6aa8c86094a2e0c4c38dca27b23890214996932d429984f78e6027da48b491097a81e543794718997b32ee0328625997c330247388a6800e01603ec88090eed⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨302,0xd9102c4116018,42,0x2500d550ce21a987cc98920aaa3e38a7c012e189665e4cbe0e31330248e4cbd99771f6440485f30bdf2ca62e0c8e593d927983890214996932d429984f78e6001944fb491691ce229a003891080b0⟩,
⟨176,0x2c4116018,61,0xe4f2e8e5d247bf8f861aaa2f505ea82800cd41a98b86992826783e64c4a9896312415547c718162f9653e0cc78a461ea46624097196932d429984f793cc279c4f647300e24019447288e591ce05fc453491080b0202448e491c098717ce2f945f30bdf17c82e0cb2993ed245a37280070eed⟩,
⟨202,0x6c8c1c20b1054022c06e028,23,0x5ae05230c4c262a202c20590122ca610e45c193ed245a0b6811897d8331e66246e5000e0efc02c019d0eed⟩,
⟨302,0xd9182c4116060,36,0x2a6c3130cb516b832d2291821494f8260a032820d82da046210e418697d8331e662491c923a24700ce83bf0fb220242e0cb2989871b94003805809ef1cc04fb49168eed⟩,
⟨642,0x7802c4116060,45,0x4840944322062596b81ea22890784197e130e396cc1217c82faa61e0beb0eeb32fe663cbec0439085265a4cb5124014c665e4cbe19810be85ea009700b013de39806e5000e17064fb4916997b32ee3ec88090eed⟩,
⟨302,0x2c4116060,45,0x16b81896227818c02b2101653e01410eeb32fe5ff0cc797d52fb010e416b042932d265a8531924032f265f072d97a8330204b84f78e6006742e0cb2993ed245a65f8cbd99771f6440484c38dca001c17d00580eed⟩,
⟨642,0x38016208b03e80dc052011,41,0x7a3060400503ec00fc08a21b8c3740bc506741df84c385c0025c56fcbb297fc2faa6050beb0f2b32f665dc7d9101232d265a8920197932f86604cc4998f2fb010e40580dca001c2e0c9f6922d⟩,
⟨642,0x3e41920b1054022c06e011,47,0xca822888f8178c3e14ae98f7e050465a4cb5080b248065e4cbe16b633026624c0a17fc331e5f58bea97d32fb010e419d077e1706594ccc3197e32f665dc7d91012130e3728058012e2d7256fcbb296b8001c4fb49168eed⟩,
⟨642,0x3e41920b10540240116037,20,0x3312663ccc0830d32f8102c20902822eca5ae064b033a0efc4fb49168fb22024261c00700b0⟩,
⟨704,0x1900b10540240116037,32,0x630202c625997932f83baccc0997f33125ff0cc797d52fb010e4214996932d4241419d0b8327da48b4cbf197b32ee3ec880909871b9400380580eed⟩,
⟨840,0x2320f805882a0116037,30,0x413997910b865f05e20eeb33023d4ccbf998930f0663cbeb17d8247248e891c0b8327da48b4774997e32f665dc7d910121b9400380970eed⟩,
⟨642,0xb10540240116037,16,0x5b2102c118843906900a08160101206741df85c193ed245a372800700b0⟩,
⟨202,0x5882a0116037,59,0x33480d8915e161e48bc48606e502f2150400004b7042c13c86b996b32d62313017f05b9046256fcc0b17d82eca2f0ccc780ca1e1c6624bd5198132f865a82f79979102c209c5199315050448e491d1238067448783bf098717cc2f7cb298dca001c17d02e000b017064fb4916812e⟩,
⟨642,0x1a6fce803e41c20d903080e003200a,14,0x16d02c6189835ccb5c171c2e5617d0bec198f33126604cbe1979⟩,
⟨642,0x5882a0116028,37,0x6a602f60a2c00102d60310102c98a85ef05045f60cc79989330265f0cb51979102c209c8091239247448e019d16531b9400382fa05c001602e0c097176513de03289f6922d⟩,
⟨704,0x11807c02c4116029,36,0x10c22f107758f5332fe61dccc797fc2ffe0a5010e800209fc00f8138826506161df8774997e32f665dc7d91012130e372800705c017064fb4916812e05b202c019d0eed⟩,
⟨704,0x7c02c4116029,34,0x3ef8ba31b5c1ec807d8bc411343d4cc3c17fc331e5f58bea97d805803ba4cbf197b32ee3ec880909871b9400382fa05c017064fb4916812e05b202c019d0eed⟩,
⟨840,0x8c82c415008b,41,0x2251d2400083d2811105401ec84378c4b32f265f0775998132fe6624bfe198f2faa5f60cbf197b32ee3ec880909870be817005c182d901600ce8b5c02c005045d944f780ca27da48b40070eed⟩,
⟨202,0x2c415008b,38,0xcc797ff33120a50cc2021d1ac60008279003e04e209942d7830b06905c70b9582c005b20a08bb289ef01940ce83bf197b32ee3ec880909871b9400382e000b017064fb4916812e⟩,
⟨379,0x1a6e08c02c4116008,19,0x5eccb5000f24804c1406516530432000801f02710b802e0c9f6922d1b9400383bf00b0⟩,
⟨379,0x8c02c4116008,25,0xd732e385caccbe05ef32f205ecbb284f213de0994118833a0efc372800705c001602e0c09714f80194594c9f6922d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨379,0x46016208b,61,0x124d317650f81ff0f990dd603d02a185410a98000025b8216331e13c8adf89ef331235ccbb299812d6e5accb5896b832f831302f799792a6c65a8cb4842905ac0b680bd9012247248e891c033a243a48fc3bf098717ca2f985ef8dca001c17d02e000b0170604b898294f80194594c9f6922d⟩,
⟨642,0xf907002c4116014,74,0x79c1500318c13407c29296072a266447c0e00002856fc4f787220dc65d9490f198632fc2f985ef8dca001c6148bea0f2b2f5065eccbb8fb2202408f4007820c0dca0ca8106824409585f20bea82d600040364214996932d44900cbc997c33026624be9833a0efc2f0c784198f2fb053e098280ca2ca604b82e000b0130e6050beb017b17064fb49168eed⟩,
⟨704,0x2c4116049,33,0x484191065eccbb8fb22024261c6e5000e30485f20bea84ac085265a4cb5124032f265f0cc09989025c3c20cc797d802f653e098280ca2ca64fb49168eed⟩,
⟨176,0x3e416208b,54,0xc6098bb252c13cca2e02822d6c5ae090f197b17ca2f985ef8b83001c34641071977001e083012204ac0efc261cbe417d505ac02c019d000201b210a4cb4996a24803c20a7c13050194594c9f6922d025c65e462582c032f86604cc4998f2fb005ec7d91012⟩,
⟨14,0x16208b,43,0x24585d20ebf1ea602c0256042932d265a8920197932f82f0c77599811e1065fccc4987830d4663cbeb17d52fb005eca7c1305019404b86e5000e130e2e0cb2993ed245a3ba4cbf197b32ee3ec88090eed⟩,
⟨176,0x369c11904582000f207103401600a0030,14,0x5d2093530f061a8beb17d517064fb4916997e32f665dc7d91012⟩,
⟨202,0x1a6ecd1046012008b03881840b0038,31,0x4af8a178f9924685150333054c0a022794007827404e210bc21c828b05ac161806c8e65202448e491d123806741df85c1965327da48b42149969⟩,
⟨302,0xd9166882300f8078036412008b03c81c40d0030,25,0x9021bca28b07188586087227bc72d8e60019410a4cbd99771f6440486e5196932f265f0cc08ab817064fb49168eed⟩,
⟨379,0x1b4ed91668812208b04001e40e206803001600a0030,59,0x19a83530557229662f0b3218a51f0a4708921032c104e1b6449a8934063a6054c3517fc30f261dcc3a187a0b72298c512041225f256fc4f78e5b1cc048e491d12380674487490f077e1706594c9f6922d330c65f800717a81e5465eccbb8fb220244900cbc997c330202c025a8eed⟩,
⟨379,0x1baad9166881f00f006c822c0a0030,56,0x2346312441382da05b20bf814586a6246c6354c6098a9314c62909218e771ce45238bb289e513de298c2c30e6502f604b80580ebf1e182f6c91c923a24700ce890e921e17064fb4916800e1b945ea0920197932f866047a98ee932fc3baccbf997b32ee3ec88090eed⟩,
⟨642,0x1b22cd104601e20d9048822c0c2019,39,0x468c624882705b40b6417f028b0d4c48d8c6a98c131526298c5212251cee5238bb289e513de298c2fa1239247448e019d13ed245a00386e517a832f665dc7d91012248065e4cbe1981⟩,
⟨704,0x369db22cd103c41b209104582000f206803080d8060018,56,0x2e983df87c28b020d661a183531815310432e47b9122930f261d4c3d190627ce630454c18a531483794340122527a44f241f68e771cec39c8bb289e513de48e491d1238247a6618cbf197b32ee3ec88090dca248065e4cbe198115702e0c25a92df0b0c594c9f6922d⟩,
⟨704,0x1baad9166882300f8078836412208b04001a00c2030,67,0x4a58a328b311f0a5d9435306e511f056fc33506802346155cc6a98bc318262a4c5318a5314847089211530104e0c60c0a97fc30f261dcc3d0a1f08240b0096f8586050448e491d12380674487490f077e2ca666180070dca2f504900cbc997c33023baccbf8ab81ea63ba4cbf197b32ee3ec88090b8327da48b425a8eed⟩,
⟨704,0xdd56c8b34411807c03c41b209104582000d0030,38,0x353066a245260541f698c130f216e4c520a63143e104891292f92b7e27bc72d8e60058012d45c1965327da48b4cbf0dca2f504900cbc997c33023baccbf997b32ee3ec88090eed⟩,
⟨840,0xdd56c8b34411807c036411608003401800a0030,30,0x2420c4b2f9060909e498770b0c287c21c89ef1cb639805c193ed245a65f86e5197c33023baccbf997b32ee3ec88090429058005eccb48eed⟩,
⟨1091,0x6eab5399a207c03c41b209004582000d006102800dc060018,52,0xcd41a982ab922931786304c6a18d3234856fcbb293c9239a544062588271222121018198152f906090bfe187930ee287c91c923a24700ce8b29800e1b944900cbc8eeb32fe2ae07a98ee932fc65eccbb8fb220242e0c9f6922d085265a42c30eed⟩,
⟨840,0xdd56c8b34411807c03641160800340140060018,35,0x1210be4182430ee2a606f28c4b27a44f24bb289ef088616186e5197c33023baccbf8ab81ea63ba4cbf197b32ee3ec88090b8327da48b421482c002f665a41a40eed⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨840,0x6eab6459a208c03e01b208b04001a00a0030,46,0x95f142f1f325150a4706660a98003c28089e513de0a2c13a0271012810bc21c82d60be80d2021482c0247248e891c033a0efc594c6e5196932f265f0cc08ab81ea63ba4cbf197b32ee3ec88090b8327da48b40bd8eed⟩,
⟨840,0x3755b22cd103e01b208b04001a00a0030,49,0x18ef32b251a8b178e762c703e1474b948e1cc05d945d48ba71d3427944f798781746286455197d62fb00d2091c923a2470594ccc3000e1b943ca8cbc997c33023baccbf8ab81ea63ba4cbf197b32ee3ec88090b8327da48b40bd8eed⟩,
⟨1091,0x369db22cd1052025011007f83f41e20e105b828011607903401600a0030,43,0x4690624882705fc12101818280085219983531225246648dcc5418bc31aa6304c7798ee31d663b0c75146a247248e891c033a170665f8cbd99771f6440480071969248065e4cbe19812c70594c9f6922d⟩,
⟨1091,0xdd56c8b34411907c03c411608103401600a0030,43,0xa0016b06660d4c1618a14842d24684bf49d604432f906090bfe0f8a17ba5f54bec033a2ca66618cb4924032f265f0cc08eeb32fe56fc7ac8e5b17882e0c9f6922d1ea63ba4cbf197b32ee3ec88090eed⟩,
⟨1110,0xce866882300e1050822c0b0037,8,0x872161821693ac1706594c9f6922d⟩,
⟨1135,0xdeb03e01c20db05b8280116081,21,0x18ef27d851a8ba617492e8e58e07c50bdd247a2e0cb2993ed245a6618cbf197b32ee3ec8809000e⟩,
⟨1184,0x36459a208c03e01b20b704582040d006002800dc060011,25,0x484304e5f2c2378c4b279238c42c30439096a2e0c9f6922d32d2115872d997b32ee3ec8809124032f265f0cc08dca⟩,
⟨840,0x1baad9166881f00d904581a00a0030,49,0x11a3238454c0413831a08de635471898a9314c298c91284120852128022b04431cb656fc4f78bc41eb20d2091c923a24700ce80070dca32d25ea0920197932f86604cbf8ab81ea63ba4cbf197b32ee3ec88090b8327da48b40bd8eed⟩,
⟨1091,0x36459a207c03c41d00d904582040f2048,34,0x9f515932e985d24ba38f8a17ba5f6021c85862d544f242090e531cb627bc5e20f59247a2e0c9f6922d330c65f80070dca2f5065eccbb8c4b32f866047d91012⟩,
⟨1184,0x99c2320e106d822c10007903b81c80b0030,24,0x24785730488051c13342cb82a595bf13de594ccc3197e32f665dc7d9101215702e0c9f6922d30f05f5879d0eed⟩,
⟨1184,0x364411907883841b60d6068022c10007903481600ac05502400c0050019,41,0xcba1efc33446bf0ce11cc012806fc84be1818200854f8aaa30f06168beb97d62faa5f48bec121d330c65f800719811e5465eccbb8fb220242ae05c18f181da25984b2993ed245a37942790d83⟩,
⟨1184,0xd9166881e20e106c822c1000790348120060028,44,0x2342279491282fe082410a41370308085e12802790d632e2036702c316b02d645aa89e4833a0efc00386e5196933085ea0cbd997724802ae05c193ed245a209c91d1239247065e4625997c33023ec88090eed⟩,
⟨1189,0x369db22cd103a01c00c9054826411608002c0140070030,32,0x285e1998331066d0d7c1a9891598bc31826350c6991a4239a48745c1965332fc65eccbb8fb2001c4900cbc997c3302385480909ef2b7e5d949f6922d⟩,
⟨379,0xdd56c8b3440f806c822c0a0030,83,0x6418a671788198a5a4828e16ea19742cb82a58f3a29b03df813417771afc360c27914f12d4e35646688dd519c237e4391072013346148c3c05bd2fa85f58be917d808720b586ce0586094a1048adf89ef1c2a5d9425004431896209c648889e1da20d200bd9239247448e019d121d247a1df8b299986001c3728795197932f86604775997f15703d4c774997e32f665dc7d9101217064fb49168eed⟩,
⟨840,0x6df02000f2078834019e0cd06482a411604e,12,0x1a0e64f0b7b95822eee53c4cbf197b32ee3ec8809000e⟩,
⟨1268,0x6df36459a207883801a00cd06482a411607902c0138060011,43,0x19a43530662245662f0c6098d431a646908e6858608725998b3389f217d60d2090e9653330c0038bd4124032f265f07758ab8170638544f795bf2eca4fb491696c332fc65ec68c998132ee3ec88090eed⟩,
⟨1268,0xdd56c8b3440f8078838011608002c0144090030,33,0x18792ffc2170181889a101613d066884a709521048625833a170665e4cbe19811ea63ba4cbf0eeb32fe65eccbb8fb21aaa385480909ef2eca4fb49168eed⟩,
⟨1268,0x3755b22cd103e01e20e006c822c100030,26,0x16004291432128464884f417063728cb48f2a1ea63ba4cbf0eeb32fe65eccbb8fb202f6385480909ef2eca4fb49168eed⟩,
⟨1268,0x1baad9166881f00e006c822c100030,17,0x4120958316478604f413de3854bb293ed245a65eccbb8fb2202465f0cc0817b⟩,
⟨302,0x3755b22cd103e01e00d9064822c100030,56,0x2342209c4f282d905fc298c921826e061004b8beb1878153013c86f28d632e2036702c316b02d644f2491c923a24700ce890e921e0efc00386e519842f504900cbc997c33023baccbf8ab81ea63ba4cbf0b8327da48b46aa817b09e83afc786197b32ee3ec88090eed⟩,
⟨302,0x1baad9166881f00f006c822c100030,36,0x2dc432dc9e60e31314a298c92189ef19a210b42148e6018a8128862c8c4b025c3c3090e921e27da48b400719692f5065eccbb8fb220244900cbc997c330235540bd84f4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨704,0x3755b22cd103e01b208b040012406e030,46,0xc930e4f196e5bd0b710d1919a24f30718849f093c12842c304290b720b0022b0a1917063728cb48f2a248065e4cbe19811aaa05ecb30812e09e8594c9f6922d192c3244775997f1ea63ba4cbf197b32ee3ec88090eed⟩,
⟨704,0x1baad9166881f00d90458200092030,21,0xcb9320c6294912842918a6128473b148e1cc027bc1600c9627da48b4cb499811aaa05ec27a012e⟩,
⟨1184,0xda76c8b34417807883841b208b04001e4090030,24,0x9402184553197e1b942ae05c193ed245a360c6b196b02d6436709e48c4b32f86604cc2197b32ee3ec88090eed⟩,
⟨302,0xdd56c8b3440f806c822c100030,39,0x39804f78282082410a421797d630f012802790d631b381618b5816b22792312c160012e09e83728cb4998432f86604775997f15703d4c774997e32f665dc7d9101217064fb49168eed⟩,
⟨704,0xdd56c8b3440f806c822c102048,18,0xb618443189665f0cc0997f1ea63ba4cbf0bdb32f665dc7d9101217064fb49168eed⟩,
⟨1091,0x6c8b34412907c036416e08b0408180092037,21,0xe3108de161822b05b92fac5ff4bff8b8327da48b46e5124032f265f0cc08e5b32f665dc7d91012⟩,
⟨1135,0x1e40f1074038416e0a9050026412208b,7,0x63548d198a9314c4708912800e⟩,
⟨1184,0x36459a208c04001e20e806c82dc15208b0300144092037,33,0x19251c9e3418b7a16e21a32334424f849e085211bc9e70e310b0c11582dc8b8327da48b46e519692f504900cbc997c3302355472d997b32ee3ec88090c96⟩,
⟨302,0x6eab6459a207c0364116030,54,0x6808d1919a2127c24f042d291851c0ae60f8a17ba5f602501530104e0c6022182c01cb63944adf89ef17b62f107ac8f8b025c35540bd9239247448e019d0b832ca64fb49169986001c5ea0920197932f866047a98ee932fc3baccbf997b32ee3ec88090eed⟩,
⟨18,0x3755b22cd104641f00e106c82dc116037,46,0x9013f0f5a13406c184f21ac636702c3047e2d605ac89e4841218962668648889e30f02864beb17d52fa63728cc20f2a32f86604775997f15703d4c774997e32f665dc7d9101212c62544097165317064fb49168eed⟩,
⟨379,0xd4e66882300e106c822c090037,11,0x161821c93c90824312c7d9101217064fb49168dca⟩,
⟨704,0x3755b22cd105202300e106c82a411606803000dc062011,44,0x2dee3434b7a16f01d563464116822b00040b4402c84a02cc23c3078382d8092412d419d121e247a594ccbf000e1dd665fcadf8e601bca38c42c305b902f665f0cc08dca17064fb4916997b32ee3ec88090eed⟩,
⟨1091,0x2f208b01f00ec07003700f8074020004,17,0x2110a1e0e9428284f604360024001077e300c5f98c3a17e02f7661d44cb8614⟩,
⟨704,0x3755b22cd103e01c20d9054822c0c0037,78,0x65380811e6c360c260034e024803902218614132e0ca047108bf14841a988d2055724526354c5e18c131526298c5298a42384490421482c00674487490f077e001c65a4bd40ab812a2254c22b124032f23244c3c98472fc061d4c12187714603baccbf8963025c594c7a98ee932fc379471885860b7205eccbe1981002456fc7300dca17064fb4916997b32ee3ec88090eed⟩,
⟨18,0x1baad9166881f00e106c822c0c0037,62,0x29c81d80090007030a04430d4c48a4c6098a4244a0fb421482db10aa211c23b883a12ec202c16017fc2f7e5f982c3187730e816e45180c9102f6115800915bf1cc00ce83bf0dca32d25ea0920197932f86604775997f15703d4c774997e32f665dc7d9101212c6254c097165317064fb49168eed⟩,
⟨704,0x37adb22cd105f82f816e0b003c41c20d904581e40c204901b80c4030010,56,0x11b023986938b2514b83e1475c974c2c5258e07bf0b020e3c1a186298cb91ee464189f398a53148490c1f68429243a487891e877e330c65f80070dca32d26604bd4096312a2254cb298b8327da48b47390e761cee39bc64b0e65279c4f309e9058632f665dc7d91012⟩,
⟨704,0x6eab6459a208c03841b208b03c818406e031,55,0x14404cb8229043e000819402d100b2120416c04a108fc0b006f28f0c27a43994c2a18243104618cc0318880b0c61e4c3c187730ea61d0c3d05b9146032440bd833a32fc3728cbe19811dd665fccbd99771f64404855c096312a6594c5c193ed245a29e873e8eed⟩,
⟨18,0xdd56c8b3440f80708364116037,55,0x134c2790997146e22942c307ad1d48120423f16b02d644f24401041218962810648889e30f06168c030a1914405f58bea97d2058029e873e80121b943ca8cbc997c33023baccbf8ab81ea63ba4cbf197b32ee3ec8809096312a2254c097165317064fb49168eed⟩,
⟨704,0x364411907c03841b20b7050022c0f206102400c4032011,49,0xf7e09b258e03d6895510043ce854f82681514360c2790d632d605ac8625877e330c65f8cbd99771f6440486e519841570258cb2997d830b45f54c3c17d608ee1248452848108fc2e0c9f6922d32f265f0cc082d6067436702fa0eed⟩,
⟨704,0x369db2208c83e01c20d905b828011607903080c4032011,21,0x43d1b5c2e8c64882c032fc65eccbb8fb2202437284b1965317064fb491698242faa61e0beb0eed⟩,
⟨1091,0x369db22d3685e01c20d904c82000f2038,12,0x153032446f28c4b27a44f24cbf197b32ee3728cbe1981⟩,
⟨1184,0x1b4ed6408842320dc06c834011608003c8184092019,25,0x2d1184e314c6d70ba319720b686488c9606742e0c9f6922d32fc65eccbb8fb220243728c1217d530f05f58c830eed⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨704,0xdd56c8b34411907c03841b208b,61,0x11c72346209c76888611514360c6b196b02d64312c25018d531526298c52924308520b006ce0586088661e0beb121d243c00386e5196933085ea0775997f15703d4c774997e32f665dc7d9101212c604b8b298b8313ca48e491d123832f265f0cc0948e1ce439d873009ef00244fb49168eed⟩,
⟨1184,0x674334411808002dc14008b0308160092019,17,0x14540cc21a98280828b04e812fc16d033a243a2e0c00715c02ca64fb491685f4⟩,
⟨1241,0x6c8b344118070836416e0a004581e40c2019,42,0x41391a122a010a416c82fe085e0a482790d632d605ac862584a01b3817d091c923a24700ce890e921e0efc00386e5196933085ea0cbd99771f644048920197932f8660455c0b8327da48b473c0eed⟩,
⟨1268,0x6df3645976078838416e0a004c822c092009,19,0x11bca980429104e0b6016d9239247448e019d197e2f5065eccbb8fb2202465e4cbe1981⟩,
⟨1285,0x364414804581a00c205a02c0134092008,12,0x1abe08b05fc800205a20b380298c5332f665dc7d91012⟩,
⟨18,0x6eab6459a207c03841b208b,65,0xd191a1c08ac614000205a201642508429244a6430c528cb719a2141427a1824192261dc6f28c4b1e18110c9e913cc279239942c304d9058039dc73b0e72291c39804f289ef002448e491d1238243c48f46e5196932f265f0cc08eeb32fe2ae07a98ee932fc65eccbb8fb22024258c097165317064fb49168eed⟩,
⟨704,0xcbb07383201600a403801a00cf050022c1000680308160092008,16,0x253e30a070002d10e4412842149243243a487891e877e32c84fb4916800e⟩,
⟨704,0x6c8b2ec2200b005201e20e0050026411606802c0124062008,27,0x141466889692db035541600d190d501a98915990c318462943bf19771f644900cbc997c3302258cb298b8327da48b470a9012⟩,
⟨1268,0xd9105802900e004581a00b005002480c403a008,18,0x6af8c220d1025a416887220e401df8cbd99771f64258cb298b8327da48b470a9012⟩,
⟨704,0x1baad9166881f00d9050022c092008,66,0xb4c929f2d423800c8b990b0e4e6298c52171b1bf2490c68c8cb90852315462984a11aaa13d02ab990631780b0090e921e247a1df8cb2000e32d2660464b182430ee6150c3c0a301e1839942c305b914323244775997f12c604b8b298f531dd265f879509ef2eca37285c193ed245a3854009197b32ee3ec88090eed⟩,
⟨704,0xdd56c8b3440f806c8280116049,51,0x6354c5311a4248254c0214882705b00b6c17f02c0247248e891c033a243a4878007196932f265f0cc095bf1e1839942c305b914323244775997f12c604b8b298f531dd265f879509ef2eca37285c193ed245a3854009197b32ee3ec88090eed⟩,
⟨704,0x6eab6459a207c0364116049,41,0x6740ccc1a9825093a2246810b0160058630a816e4c3c0a19146032446e50f2a248065e4cbe19811ea63ba4cbf0eeb32fe65eccbb8fb212c604b8b298b831c2a40484f7976500244fb49168eed⟩,
⟨840,0x36f9b2208003c41920a904581840a2011,12,0x690334468c84a709523554cc097a832f665dc7d91012⟩,
⟨1268,0xd9166881c00d9064828413208b040014007803b,35,0x130034404f61ac617e0bf017e630a2614033a06140ccc4e889e293c30efc2e0cb29997b32ee3ec86e519841c2a40484f7976527da48b43531234248065e4cbe1981⟩,
⟨1307,0xdbe6c8b3440f107003641920a9050822c10007901f00f0076011,43,0x13403d68d8309e43a486af05080a365f5cbe9852a0b7410e46ce058609e80d20353123417c61df8b29997e1b943ca8cbd99771f644900cbc997c33023bac55c0b831c2a40484cb89ef2eca4fb49168eed⟩,
⟨1320,0x369db22cd104001e20e006c832413008b03c8140062011,51,0x1eb474b84d029e2360c2790cd11ab233844b4872030a45f50be997d20b7410e46ce05860efc65f80070dca1e5465eccbb8fb21570258c4a896531c2a40484138477247448e491c0997114a120423f0b8332f265f0cc089ef2eca4fb49168eed⟩,
⟨1320,0x6d3b6459a208003c41d00e006c832414008b03c8140062011,53,0x4c00d1013d86b185f82fc05f98c2898500ce818502ab98bc0d4c63508a591a4278a4f0c8e685f40a501df8cbf197b32ee3ec80070dca330849004b189512ca6385480909ef2b7e5d944138477247448e491c08a5090211f85c193ed245a65e4cbe1981⟩,
⟨1320,0x1b4ed9166881e20e8070036414008b03c8140090031,51,0x48f8ca713eb31ae634c62313b20b0c38006fc8a7308721c88390096e2ccc599c4f909f317d614a091e877e32fc65eccbb800e1b94490055c09632ca63854adf8c4b104e11dc2090fb2202427bcbb28b8327da48b491d1239247065e4cbe1981⟩,
⟨18,0x3755b22cd103e01b208b,69,0x178925405c9cb4f99423216634c9d905862e5829cc21c896e2cce27c85f58d19069012a46aa85280a36229476c8f0c104e1204249047708fc104862582c02b7e27bc70a97650024254c4a88963025c2ae07758f5332fe48e491d1238243c48f4cb20b832ca64fb49168ee932fc65eccbb8fb2202400386e5124032f265f0cc08eed⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨302,0x6eaf64426708083c41a00c904582200b004e,58,0x68b0ef93216380059298d316422ba48d20f3a114a209c4b7048108ee11f850486e01efe3e18b6116662cce3be85f18db017d63e2c91c923a2470487891e877e1706594c9f6922d32fc0038bd40f2a32f64900c0b188e331e56fc78c041332f265f04f78d19330265dc7d91012⟩,
⟨704,0xd484001e40f1072033c1920b0,5,0x1582327c5db0c6a98d3⟩,
⟨704,0x1babd9166882000f807883801920a904c822c110051,55,0xeb41e596f91df219a835f15910d4c64f03310fa52ed86300a5c94d8234646648ce82c017883d40a7883481dfc48743bf0b83001c5ea0795197b24806058cc795c02b7e594c6aa8f181a3212a466884a7082665e4cbe09ef2eca4fb49168e15330265dc7d91012⟩,
⟨1307,0x6eac3e010007883a01a00cf066822c06e030,12,0xdc05be4b7515912b201df85c193ed245a0038c0b198f⟩,
⟨302,0x1b22cd103e01e20e006c8324116051,48,0x19745b8c35886a624566318ca0851b1da211e823b880b058004b88e713c5188c334468c8586094e12a421c8413192c48745c1965332f665dc7d9000e1b944900cbc997c33025f60bff998f0024385480909ef2eca4fb49168d55⟩,
⟨704,0xd9166881f00e006c8320116051,50,0x94f96992e545c28b8d96a21970645cc83190b314c6294c5212431a32334421604290b0c315462984a10b72312c90e921e247a65905c1800e1b9465a4bd4197b32ee3ec8920197932f86604bec198f0024385480909ef2eca4fb49168d55⟩,
⟨1307,0x1babda707381ba0db068033c19a0c904581e40d2058,21,0xeb21d562eacb478f7f253e5b8cba3121e247a65905c193ed245a65f8cbd99771f644048c3d198f⟩,
⟨302,0x6c8b3440f80700364116051,70,0x45d88dc090211f856a066a087e1998926051b0d4c48acc5e190b31826350c6991a4104e3b448e70c4610b8287466885861dae19ac73084b0094e10e4065012e0826299464b02c01aaa48e491d1238243a1df8b29997e32f665dc7d9000e1b944900cbc997c33025f60c0b187a331e004870a90122b7e27d84f7976517064fb49168eed⟩,
⟨704,0xd9166881f00f0070036419208b,64,0xce81a982ab922b09e862f0c6088a531a8634c240847e12a2469025288271da2473843e0a1d0b0c3b5c3358ee0087203282098a65247248e891c1653330a65f8cbd99771f640038920197932f86604bec187a2b7e27d84f7976517064fb49168dd50e441c807309856331e00483bf0dca025c38548090eed⟩,
⟨704,0x6c8b3440f807803801b208b,36,0x1cca3b5c2c30a3e0b72321862582c01baa1c883900e610efc2e0ccbf0dca2f503ca8cbd99771f6465f0cc097d830ac61e8cc780121c2a40484f7976527da48b40970eed⟩,
⟨1189,0x3645ac70a401a00be05d02c0140092008,6,0x6af8c2218100b441670dd5⟩,
⟨1189,0x6c8b2ec1780b005201f00f1070026411608003401600a0049,43,0x6354c5311a42a6049042160429104e0b6016d82fe094a3bac7a80a3e1baa1c883901239247448e019d121d243c1df8cbf000e2f5065eccbb8fb2248065e4cbe19811c2a40484f795bf2eca4fb49168eed⟩,
⟨1268,0x1bd7cbb024011606802c0140092030,4,0x90810a4be59827⟩,
⟨1189,0x6eaf6459a207c03c41c008b03401600a0049,49,0x18ed314e4b989208a6409e857304138f8612140c545e3096316503e2c2529239247448e019d121d243c594c00719692f5065eccbb8fb232f265f0cc097ff304e6158c3d0e15202456fc4fb05860b725f60cc789ef2eca2e0c9f6922d⟩,
⟨1307,0x364410007882f81780a904c8244116037,19,0x63b4c5392e62482299090e921e2ca64fb4916800e2f5065eccbb8fb2202465e4cbe1981⟩,
⟨1307,0x3757b22cd103e01e20b704c822c1020690308140092037,40,0xcc24d489d104440d6e10a428d86a62b98324c7d28f861ea024285e30bc412c62ca07c5921d32fc0038cb497a832f665dc7d91012248065e4cbe19812f96663c4fb0b832b80594c9f6922d⟩,
⟨1320,0x3757b2208083c41c008b0400160092011,18,0x2520f7f1f0c5998b33965327da48b4cbd99771f644048920197932f86604c2b198f⟩,
⟨1365,0xdd5ec882000e004c822c10007f02f8160092011,23,0x3e94b1c06a61efe1b38252165332f665dc7d9000e248065e4cbe198130ac663c70a90122b7e5d949f6922d⟩,
⟨1455,0x6c882c010007f83f41e20e8070026411608002f81740b0049,26,0x6688d0119c2346436506a80d4c3e94b1c077e2ca665eccbb8fb2001c4900cbc997c3302385480915bf2eca4fb49168e00⟩,
⟨1320,0x1babd9166881e20e8070022c10005f02e8160092011,28,0xcc24d489d106660d1e3dfc2d795cc1f0c1554294121d001c615870a90122b8056fcb2985860b725f60cc789ef2eca2e0c9f6922d⟩,
⟨1320,0x3757b22cd104001fe0f1074038011608002f81740b0049,30,0x9a906610ccc1a3c7bf85af2b98487400718561c2a4048ae015bf2ca610b0294124032f265f0cc085860b725f60cc789ef2eca2e0c9f6922d⟩,
⟨1320,0x1babd9166882000f1074038011608002f81740b0049,28,0xccc1a209ef14541abe1a986cb06ce1f0c14a0cbd99771f640038920197932f8660470a90122b8056fcbb2965327da48b47000dd5⟩,
⟨1189,0x3757b22cd103e01e20e004581600a0049,31,0x357c6bf071c1efe5998b3385281baa1c88390051b1da212942c305b90efc2e0cb29997b32ee3ec8bec1856331e385480909ef2b7e5d949f6922d⟩,
⟨1307,0x3757b2208083c41c008b02e81680b0050,15,0x357c6bf071c1efe5998b33877e2ca64fb4916997b32ee3ec870a9012⟩,
⟨1320,0x2000b704f8264116088,3,0x452c91a000e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨1307,0x3757b2207883a01c00d6064826411608804001680b0050,32,0x1a1a5be4b548f860da01b2036706a60a50146c70007220e40487891e877e32ee3ec80071984248065e4cbe198130ac663c70a90122b7e5d949f6922d⟩,
⟨1365,0x37579d0cd103e01e40f105b8264116088040818406e011,25,0x66126a44e8833304442b981a987c30f500a502f185e20f8b243a2e0ccbd99771f644048007198f2b80594c9f6922d⟩,
⟨302,0x36459a207c03801b208b,39,0x202c23d0a401da2146c2aa8de5239c4f1462305860872104862584a5058004b8adf89ef1c2a5d945c193ed245a3728bd4197b32ee3ec8809124032f265f0cc097d82ffe663c0090eed⟩,
⟨704,0x1bd7d9103c41d20dc068022c0c205a02c0140092011,32,0x32125dc065e95292a4e334460888270a0a0b3822a02d8247248e891c033a243a48f43bf0b8327da48b4bd4197b32ee3ec8809197932f86604c138ed1⟩,
⟨704,0xdebec8b2ec0f107483841b209904581840b4050,29,0x2db0a0a202c65c952b320c62a4c52922508520b00768833a1b945ea0cbd9977304e4ebc920197918964f24cbe19811f6440487390e76⟩,
⟨1189,0x1b220a403e01e20e8070836416e099048822c0c205a,28,0x1ea021c4649850519720b6cc83080b314a11bc912833a32fc3728bd4197b32ee4ebc920197918964f24cbe19811f6440487390e76⟩,
⟨1157,0x1a6e07083641500990458184092011,7,0x11dc405848520242e0c9f6922d⟩,
⟨1307,0x1ac8cd108c023811007903a01b80d9068032016e0a90500240116088030814003e018,28,0xc280d8445283870d0c093014186800aae32e4c5e18d4234664283bf0b8327da48b4007197905b010a4cb4833a189665f07d91012⟩,
⟨1157,0xd9166881f00f106c82dc13208b04401840b4050,49,0x14de12aa51b4a5c86b72332467492618ef31b0630028d8485085212941600e761ce448745c1800e1b9465a4bd4197b32ee5f2cbf29827331e00482fa13ba275e312c9e48fb220241a982941661025c594c9f6922d248065e4cbe1981⟩,
⟨1307,0x37afa6ecbb022c0a003700f8074022008,7,0x22941260283087e1df8be584b5⟩,
⟨1365,0xd9108c043a1a805b82a411608804001c00b0037,9,0xa4223460038bd4197b32ee3ec88090eed⟩,
⟨1455,0x19a208002dc140099045822006e01c,15,0x45d053598b10cc262f49a905570ccc487400705f42774594c9f6922d⟩,
⟨1561,0x37afa6ecbb022c0a004901b807c03a011,3,0x146c16c033a⟩,
⟨980,0x6b2043a11e06b034019008b01f007c034016,10,0x6830d1907a838001d285040efc65dc7d91012⟩,
⟨1365,0x1bd7d9108c043a1a80cc03581a00c805b828013208b04402000e005a02c00dc03e01d,39,0x4dc260013a0a0200006af9174043614cc2a603d40c28265c45288371074202c2aa866a06741df8cbd99771f644048cbc997c33025f94bf618162774594c4fb06be0d002e0c9f6922d⟩,
⟨1641,0xdd5e9b83801a808003e01e40b805b828012a08b0440204092037,25,0x31810163bac8cb8f5014e43d60a36935926b80ce8cbf197b32ee3ec8809000e2ffe663c4b1965317064fb49168eed⟩,
⟨1157,0x6c8b3440f8078836416e09904582200b4050,63,0x324c7a8031417a8202c7bf91972c7052e49730a6b271445d033489630aaa6354c5898a9314c45648ac132a244a10a430c86920b5e27bc73004850d4c14a091c033a243c2e0ccbf000e1b9465a4bd4197b32ee663c0090f182cc24ee8b2993ed245a4f389d7924032f2312c9e4812e32f866047d91012⟩,
⟨1365,0x36440f805402180d2049,12,0x1ea021c4649997e2f5065eccbb8fb2101665e4cbe1981⟩,
⟨1641,0x1bd7d9165d81f00f1070835819009904582240b405802800dc03e01d,44,0x4086c02c83d41dd618507a808a5147c20dc41d09630634155440598a423844ca891284290c320ce8b2997a832f665dcbf6182730f44ebc9201979189665f0cc08fb220240bf84fb06be17064fb49168eed⟩,
⟨1641,0x6f5f6459a207c03c41c20db06b032016e09904a022c11205a02c014006e01f,34,0x68316f42de03464127096e14f262eca1786610aae0fb43330669243a1df8cbb8fb220240038cb497cb2cc217d09dd165327da48b49d7924032f265f0cc082fe⟩,
⟨1649,0x6eaf5901fe0f004001f80f607083781b60be050024011606001b80c003a008,12,0x2e90590872786e0050e1df85c193ed245a5f2cc0b198f⟩,
⟨1659,0x1ec0f107403981c20db068031816e0a004f8264116060,23,0x48a8ab39748253e56447279239243c48f4cb2000e2cc25188c9c990e327e6310c9298c12452594c9f6922d⟩,
⟨1641,0x6c8b3440f8078836416e09904581680a0037,76,0x1bd43bd03438f72293a33449f616832db85bec33d89630ce229cc7d6976f2926525ca958f8e244a3dfcc92995e314e63e0c6a989431e258e0a5c963b318c6304c6298c43186630833094621f4a48a4a2a06a60cd239f453d121d247a2e0c0070dca2f50663c00916612774594c9f6922d27924f389e9197b32ee3ec880913af025c4900cbc997c33020bf88e50485⟩,
⟨1649,0x8003d816e09f04c8258116036,13,0x9dc31c256d0c618fa524525150809000e2774594c9f6922d⟩,
⟨1659,0x36459a208e04402000f606e03641a00c805f02e016e0a004b025012008b02800d803e008,29,0x3871972641811b98e00418277000115b401402554452828004980a0c330921d0efc2e0cb2993ed245a00386e5197932f866042149969⟩,
⟨1649,0x36459a208e04402000f606f03701b20d6068032016e0a004c8258128090045814006c008,30,0x6830d19257c093835b896e17d419ec353067124701df85c199771b944900cbc93ba2ca6312ccbe19811f64404873009ef27da48b42149969⟩,
⟨1659,0x375610007883a01bc0dc06d834017e0b704581d80c201f,20,0x327e4fa8ac88f721df22c8458f86ce178c3e18ae60b31247a2e0cb2993ed245a0038c47198f⟩,
⟨1659,0x6eaf5eda6ecd104001e20e806f03701b60d606802e016e0a004a0240116076030814003e008,36,0x1a1a5be47c306d00d901b381d5820c0004028030a0953114a0a0012602830cc219ec90e921e247a1df85c1965327da48b4cbb8fb220240038be597e52fd8663c2149969⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨1157,0x36459a207c03c41b20b704c822c0b4050,56,0x2f3c48f8ac893e8329e64f0b1c18c21f323e9491494540d4c19ec79d0671094a0b0073b8e761ce439804f786692394472c17f0485247248f4007196933085f2cbf29827331e0048b3093ba2ca64fb491693c9279c4f48cbd99771f6440489d7812e248065e4cbe1981⟩,
⟨1189,0x33e10007c03dc1e20e806b034016c0b0,8,0x2f105644adc95bb327e6510c6218c3⟩,
⟨1189,0xdd5e9b81f00f707883a01c20d905b027c13208b,46,0x4a3919d244a6360c5486e5132e2680ca38bc60fc21460add8f860a2a472c2a6145716624a2c94b121e0efc6030c0b198f275e49004fb09e5247248e891c0b831cee3ce82528e721cc056fc9e716612ca64fb4916800e⟩,
⟨1641,0x1bd7d3766884620f1070828011605002480dc03e018,7,0x18642148557244a6300c549969⟩,
⟨1189,0x6c8b3440f807b83c41d00d905b0264116050,41,0x15bb2f3c56449f61947328219a435304a5247a0038cc780122cc2594c2fa13ce27a465eccbb93af2480312c9e48fb22024279491c923a247065e4cbe19811ce439d873b8e602b7e4fb4916812e⟩,
⟨1649,0xbf01fc0f406e030810407c01f,3,0x2c803670bc6⟩,
⟨1659,0x3757af6d6466881e40f107403841bc0dc06d83581a00a004581840b005002480dc03e018,37,0xcd119cc5ba038f0bc52ee21b407bf97882df25d307c306711df23dc8ac8159127d8650433486be247a1df85c199771f644048007197932f86158c47198f2cc2594c9f6922d⟩,
⟨1680,0x1babcd103fc1ec0f207883a01c20de06e036c1a00b8050027c116061,24,0x1de837a8ac80bc5327e1a407b90f7f318c6310333123b28e04a589171457243c48f45c1800e2cc2594c9f6922d⟩,
⟨2002,0x3591a9b0bf03f81f00f207883bc10007f03d018407c037,13,0x16f71d5634647758d2714a829785900b251df265f8cbd8eed⟩,
⟨2069,0x35919a20b004001e20ee07403781b80d9068032014008b03f81840a0018,24,0x1a1a3464693871e0d0c155c65c9906318064f4ca09591243c48f43bf19771f6440480070dca178c2e0c9f6922d⟩,
⟨704,0x1b22cd103e01e20d904c822c0b4050,74,0x45286390506130012602d809ec1a2034004290aae4894c5d98a527ce4fa06af8f7214061f4877c881514122f187c306900d4c19ec25282c01cee39d87390e6013ca56fc2428c4b275e4f489e713c9277417d091c923a24700ce891e877e17063728cb499842f5065eccbb8fb220244900cbc997c33025f2cbf29856311c663c0091661025c594c9f6922d⟩,
⟨1157,0x1b22cd104601e20d904c022c0c205a,23,0x357c11902c605ac10a4141033a0efc65eccbb8fb220243728cb4924032f265f0cc085c00b0c2e0c9f6922d⟩,
⟨704,0xd9166881f00f106c822c0b4050,17,0x5b902f627bc73004850b0c0b005c193ed245a3728cbe19812fb0663c009012e⟩,
⟨1189,0xd9166882300da06c822c0c0019,15,0x16e462589ef1ca639805c193ed245a65eccbb8fb220243728cbe1981⟩,
⟨642,0xd9166882300f107083681b208b,39,0x515033086a62b80140413a028b13ca10bc16b043908520a0873784a50b8016189e91239247448e019d121d170665eccbb8fb2202400386e51969248065e4cbe19812cc2594c9f6922d⟩,
⟨1157,0x1b22cd104601e20e106c822c0c2051,22,0xc528cb7244a33442148c530942312c9e484851cde39d8cbb8fb2202465a4cbe19812e3c37941410d55⟩,
⟨1189,0xd6406442000e106e036c1b20a004581800a2049,14,0x68c8c522de832e472799771f6440486aa8c96320c6294c9418a7⟩,
⟨1189,0x6b20322100070836c1b20a004581800a2049,14,0x6830d1918a43344b9d16e2094a6290cbb8fb220245cb46aa8c96⟩,
⟨642,0x36459a207c03c41b208b,40,0x324a393c68316f42dc43464668849f093c10a491284a5192c05ec22b09ef1cc012146aa82c02e5a379414116612ca64fb491699771f6440486e51969248065e4cbe19812fb0663c009012e⟩,
⟨704,0x3757ac807c03c01c20db06b028011606002c0144092011,25,0x19251c9e3418b7a16e2149434646688ed7093e12782510d552ca665f8cbd99771f6440484f78e6027da48b464b0eed⟩,
⟨704,0x3757b22cbb03e01e00e106d835814009004581800b0049,26,0x76b8a3e12f2258c27a02c008522e0cb29997e330261e8cc789ef1cc04fb49168c861e545ea0cbd99771f6440486f28eed⟩,
⟨1157,0x6f5f69db220cc02e014009904582200d005a02c014009203b01b807c03a017,26,0x260013700d0016428080001abe45d010d85330a980ce83bf197b32ee3ec880917e5304e27d83400b8327da48b44cb8614⟩,
⟨1157,0xdebed3b64422110e86601c20d905c028013208b04401a00a004901d80dc03e01d,25,0x13e82df65bf01ea04851ee4180430a0997247a3728cc097ec192c4f386f293d232f665dc7d910120d7c2e0c9f6922d⟩,
⟨1157,0xd9166881f00d904581e00c0050,72,0x28d43e18b1c0bcd121e19a84af8ad4090a1af83530557245263b8c5e18c131506294c5212411f364708413831f1dd63b5c7a81239247448e019d121d243c594ccbf000e2ffe605872895bf13ec321879517a805804f48cbd99771f6440489e705860b722e0c0bd845613de39809f6922d2fb0663c920197932f86604141012e002465a46e50eed⟩,
⟨1189,0x1babd9103c01c20d9050026412208b03c81a0092037,41,0x18a927d84904b92174c2e92209c7bf8f86062c2f505ea8963147c48e491d12380674487490f123d1706594c9f6922d001c3728cbc997c33025ffcc3d198f279c37949e9197b32ee3ec88090eed⟩,
⟨704,0x36459a207c0364116060,47,0x629465b96e2248633446aa8c54090a3b5c25282c027a44f309e705860b72321864b017b08ac27bc730121d243c2e0c9f6922d32fc00386e519692f503ca8cbd99771f644048920197932f86604bec198f002404b81410eed⟩,
⟨1157,0x6eaf6440f807803841b20910458184092037,17,0xed7094a3994531997e32f265f0cc08e6f190c3ca8bd4197b32ee3ec88090eed⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1157,0x6c8b3440f806c8244116049,39,0x2e386f28ed70cd64f487328586094027942428c86247248e891c0b8327da48b4cbf0dca2f503ca8cbd99771f644048920197932f86604bec187a331e00481410e6f1cf00b000970eed⟩,
⟨1157,0x36459a207c036412208b,42,0x41391a105b20bf814586a6246c16184f293c90824312c24298c13148490c25a9239247448e019d121d243c00386e517a832f665dc7d91012248065e4cbe19812fb0663c0090e721cee39bc160012e⟩,
⟨202,0x36459a207c0364116048,33,0xed7019413642e0058613ca4f240bd8c4b247248e891c0b8327da48b4cbf197b32ee3ec88090dca32f265f0cc097d8331e00481410e6f058004b82428eed⟩,
⟨18,0x1b22cd103e01b208b,39,0x9b827f0443154c3b5c3358979128613d016c04a1190c032821484851cc20b00141012e30f45f60cc780121e545ea019d077e1706594c9f6922d32fc65eccbb8fb220243728cb48eed⟩,
⟨202,0xd91e68813009004581e40b0049,26,0x64285cc0878398010f89ef000409c42dc81880b0c1df855c0b8327da48b4bec182730f4663ccc482d8067410a4cb48eed⟩,
⟨302,0x2f008003c81cc0b0038,3,0x2aa87910f21⟩,
⟨642,0xd9181e40c20580248104022008,16,0x1d0c309c7520dae05a22a98642812e09422f1055c182730f4663ccc48eed⟩,
⟨704,0x88439c0ff07883841ac0d40458144092011,12,0x196e5b846520d191a10127c24f0d5532ee3ec88090c96⟩,
⟨202,0x66881f00e106c8240116049,51,0x49003530c87050013d016006623178642cc7598ea28da3e94b1c0f7f1f0c2f507ac0963141c27c05230a0f2b7e27bc7300282275c4f309e713ba01940b60809033a243a594c0070dca15703d485c193ed245a5f2ccc79989002410a4cb48eed⟩,
⟨1157,0xdebe9bb2ec1c10cf03c81d00e106f02dc15208b02800dc03a011,10,0x28d82fe0d4c468c91b000e248063bcc6a98ec⟩,
⟨1157,0xdebeb274dd9760e086781fe0f207883a01c20de06c82a411607902800dc03a011,12,0x2b2628587390e602b7e1214c768b8327da48b40070dca⟩,
⟨1189,0x6b2443a0ff07083781b60d904581e40c2037,9,0x174c27ce285873b123d17064fb49168dca⟩,
⟨1157,0x3757ac9d3765d843a0ff07903c41d00e106d83641a80a9050022c0f205001b80c003a011,21,0xbd41efe19a8b1c06a628d448d8adf8e60094a1214b8b8b832ca64fb4916800e302c663c92018c1⟩,
⟨1241,0xd9183f81f00f204581d00b0037,17,0xaaa17aa29787c3197b32ee3ec8809198815703d485c193ed245a61e8cc79989⟩,
⟨1157,0x3757ac9d37668843a0ff07903a01c20d9054826411607902800dc060011,22,0xae606612b7e4d487300666094a121490e800e32d24ee89d713d32cc23ba0b2993ed245a5c5c9e60eed⟩,
⟨1484,0x36a1b2310e03fc1f00e807082e016e0a9050022c0b0037,15,0x294c7560bac292e58e0a5c946a1706594c9f6922d001c3d48c6998ea⟩,
⟨1659,0x6dfb647ac910e03fc1f00f107403841b20b80548280116037,15,0x565050b0e721cc056fc2e6193c17064fb4916800e1b943d487760eed⟩,
⟨1157,0x3593a6ecd103e01e40e80708364152099045814006e011,41,0x15c224783ab079d15cc153e2aa8adf89631cc01214cad194e094a19ecb8b84d92474372855c0b8330f4663ccc493ba2ca64fb491693ae27a63ba06c18d7327984f387a900121dd83c7c7960eed⟩,
⟨1680,0x1fe0fd03fc1f60f1073836c16e08b,5,0x174c2b8448e89f6922d⟩,
⟨2002,0xdd5ea773a021d07883a01ce0e106f03701b60d4068032016e08b04001840b0050,33,0xcbc19a456446740ef90e3c58e033886c50d9c48f87c306900d4c3dc891b13e732b46538c60921d247a1df85c1800e30ac6238cc7997c2cc2594c9f6922d⟩,
⟨1157,0x19a207c03841b2099048022c0d2050,57,0x4eb0d1013d82ab98bb0fa430307560e86153e39dc73b0e721eb239804f289ef090a3bb06c18f1f1ae63ba09e98f2c32f8209c9200ecd1116312c62613ae27984f389e485f4247248e891c0fb22024372855c0f5217064fb4916987a331e6624009042932d203287688eed⟩,
⟨2002,0x19a208c03841b2098048022c090038,38,0x6b996b02d6465f06261979001e4a2cc6092be1cee50bca470e600ccc15302790501051627bc13a0271085e0b5821c81880b0c48e019d121e0efc2e0cb2993ed245a37282149969⟩,
⟨2069,0x1b50d91ea744cc0f107403841b208b03c81d00a2011,23,0x5bdc6868eac1a342a7c2548e771eb2398090f123d001c372855c0b8330f4663ccc496612ca64fb49168d55⟩,
⟨1157,0x66881f00e106c8240116069,55,0x3ab052995c2175851c0cad194e2b9819ec26c95bf13de20547760f1f104e3554766888b090a3b4491c923a247000386e5042932d24ee8b2993ae18983cb07740d831ae665f062593c91f6440489e613ce0fa40328bec198f33122ae05c193ed245a3d480090eed⟩,
⟨202,0x33440f8070836412008b,35,0x48f07bf8f861e742f505ea8f58154a2a582428d831bca35cc9e9997c18964f309e713c90fa403287d910121b942ae07a90b8327da48b4bec187a331e66240090eed⟩,
⟨1157,0x1bab12507002000f104c8244102079,7,0x58e07bf92e617a83d605c19653⟩,
⟨1659,0xd91eb241c20d904c8244116079,47,0x46748e114e1104e56447560ec011223b4454f8a96090a6500c7718d5315062986c1932a244a59846f28d731dd04f4c9e613ce279248e491d1238001c372855c0b8330f4663ccc492f92ca64fb49168eec1e3e3cb0bd50eed⟩,
⟨2002,0x34dd9a20d406782300e8070837814c098045816006c028,12,0x5161a9817f1236233a27944139240247248e891c000e⟩,
⟨1659,0x1ac9cd103e01c20d904582000e8069,62,0x34403090ccc35cc91916b02d6431303e90e771cc027bc52f14e12f103ab054f8aaa067465eccbb8fb220243728cc40ab817065f60c3d198f33123bb078f97aa0b0c19ec6428f2c11223d4800918c1314862f0c5298d5314c5644ca018a8244a4be4768800e2cc2594c9f6922d265403287690eed⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨2002,0x6eac380100050022c102079,12,0x2c703dfca368e5117a83d605e20b832ca64fb4916800e⟩,
⟨1659,0x6b273440f80708364116069,31,0x5e0074c0ba21d4819ec3e91590328063b8c54132a244a59847690ed1170600386e519891ea4004897c80ca2ca64fb49168eec1e3e3cb0bd50eed⟩,
⟨2069,0x3757ac9cd1038413009104581e40ea058,31,0x48cc33318bc06a86294030115000000bf86b50f7f042c09b86c18f3409fc0ce890e921e0efc003855c0b832fb05f94cc792f92ca64fb49168586⟩,
⟨2119,0x6eaf69e0e1048822c102079,16,0x31504894c77066b0fa42f2c7c58b8332f665dc7d9101225f2594c9f6922d⟩,
⟨2151,0x33440f80708364116074,65,0x9172c6451a84c297a61cec52e4a6091a11cc046648e3950531dc6354caa89ef13ca209c92018a931506298c52817b189665e4912966132f819ac79d067b1d7c22206428ed115542a9891c923a247065eccbb8fb220240038bec12f92ca604b842380ca330e61e8cc7998915702e0c9f6922d1ea400486e50eed⟩,
⟨379,0x66883220f80708364116069,49,0xe762a7c3980b1489ef2d605ac80bd8c4b261e65f0335867b1d7c3214768923832f665dc7d91012001c5f6075c8e862c702e887520867025c61e8cc78ab8108e03287a91989330e00486e50b832ca64fb491698a531526500c540eed⟩,
⟨379,0x334419107c03841b208b,48,0x102a4f40cbe174c2f4c65e4b1909e51cec51a87300f8613de2a8850d817b31dc6554c5418a5314848e491d1238001c4be479c16382cc62e887520867025c61e8cc78ab8108e03287a91989330e00486e50b832ca64fb49168eed⟩,
⟨202,0x19a207c03841b208b,18,0x73009ef1ce42918921922502f64be4065121d243c594c9f6922d001c37280090eed⟩,
⟨379,0xd9186401c009104581e40c0058,29,0x80b062a49084b18a63141e32147060e141cb4106c19d121d243c2e0cb29997b32ee3ec880917ff331e66244f7976527da48b425a8eed⟩,
⟨1659,0x69b83200f2048822c06e028,11,0x49084138a63247248e891c121d243c594c9f6922d⟩,
⟨379,0x1b23cd106401e20e0048822c0f2058,36,0x5fc09b88a992df07d04c7c9120a430cf65ea8cbe041210ae283c0970bc402f6487490f077e1f644048b29800e15702e0cbec187a331e66244f7976527da48b425a8eed⟩,
⟨2151,0x1b230f803e01e40e0048822c100058,41,0xe981d485e0026c95902b2435543900ce819a44c4050b197c1dd83b4420d84121e3e286c507812e0efc3ec8809000e30ac61e8cc7998913e02ae07a90b832ca629184f7976527da48b425a8eed⟩,
⟨2172,0x375621d0e004001e20e0048822c102079,9,0xa4e090a2f108090b8313de5d949f6922d⟩,
⟨379,0x6c8f3440f80700244116058,26,0xcbe17aa0824219c507887c328063b8c5418a402f612d47d91012331227c055c0f521706594c52309ef2eca4fb49168eed⟩,
⟨2151,0x37afa6ecd1028413208b04000dc03e011,14,0x452843f090211f833308fe27441df85c1965327da48b4c0b1240⟩,
⟨2172,0x1b23cd104001e60e006c822c0f2011,39,0x2294240847e087e19a82d788670d4c14a08e70c4b141e49005e2197c2ee83960bd5178a2f041df8cbd99771f644048c0b15bf0b0c10e44f797652fb0663ccc48dca17064fb49168eed⟩,
⟨2306,0x8003d817c0b7053027c13208b,13,0x136c31c256d0c618fa526fa48a4809000e2b80594c9f6922d⟩,
⟨2460,0xdd5e6882000be05e82e014008b03c81b00ca061,14,0x5dd068f1efe1984b1c135c243a2e0cb2993ed245a0038c43998f⟩,
⟨2460,0x1babce866882000ff07b03801520a004582000f206c032818403e018,20,0xcd4155c4c298bc31de63aca37099c17060038c0b198f13de5700ae615bf2eca594c9f6922d⟩,
⟨2460,0xdd5e9bb34410007f839c1c008b04001e40d806503080a0030011,20,0x10ce2670353090229b0209c9201239247448e0cc789ef0b0c5730b2995e42b7e5d949f6922d⟩,
⟨2460,0x6c8f3440f107203801b208b04001e40c2011,46,0xac396a719a433a06fc974c08ba2858cbe0c47148665e44ce0a171d363a68bb98e9820241df800718560b0c10e4bec0a0f10ae3b4450d8eec1e3e04b8c3d198f331221f04f809ef2eca2ae05c1965327da48b46e50eed⟩,
⟨2469,0x1a6f06c82640a8048,5,0xd6a1bca65f06239979⟩,
⟨2604,0xce8099c46010007e83c41d00e50548280116031,9,0x157b130a48e800715bf2c70594c9f6922d⟩,
⟨2604,0x36479a213383c41ca0d904582000f2011,51,0x1988c60043f14582294240847e0dca219c35f06a6104e49004d28fa51b062c3cb1c0a9f17443a187539012247248e891c121d0efc0038c0b15bf13e0594c2c304392fb0283c42b812e30f4663ccc48ab81da2286c6e50b8327da48b44f78eed⟩,
⟨2460,0x1b23cd103c41c00d904582000f2011,56,0x2c861a40cad194e2e1c635cc6993c527864ec862594d82bc85decae6197c104e285c72e0e5a1d342670bb98e9814583bb07688f1f10ae286c507812e247248e891c0fb220240038c3d15bf0b0c10e4bec198f331221f04f809ef2eca2ae05c1965327da48b46e50eed⟩,
⟨2604,0x2000ff07903c41dc0e807383641920be05b82a413208b,12,0x2c861a40b85195a329c634c9d913c527860038af214d8⟩,
⟨2604,0x33440f8072036415208b,61,0x16a12c7a5ba8abe99181a323344ac9849f093c35542420c85189628b0a96800e2f96609c2c304392fb0663c4b18f581c1865eccbb8fb220243dfc5ea197c1cb82f10bbd95e42ee621f04f80ab82ca63e185ea899c085205eccb48a4613de37285c18f5233120048adf976501944fb49168eed⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨2604,0x19a207c03901b208b,36,0x10fe11e84058a2c1d305ffccc799891cb43bb078f8e0c17882670cbd99771f64404843e042902f665a44f80ab81706594c52309ef2eca4fb49168dca01943d480090eed⟩,
⟨2615,0x4a011607903380dc052011,2,0x440847a⟩,
⟨2623,0x8003d01e20ec07403941b20c905c02c0152099,5,0x18d8233252608e714b1⟩,
⟨18,0xcd103e01b208b,68,0x239851c08cc8d5505aa121064282d8189628fca58952d104e28dc74317802f083a9c516197c1efe3e187060e5c1cb42f505ea8f581788258c4ce087c0b0c10e4214817b2b8027c052315bf13de5d9406518272ffe5f60be58ab8331e3d48cc4801232d248e491d123806742e0cb2993ed245a65eccbb8fb2202400386e50eed⟩,
⟨202,0x69bc1e80f107603941b20a904c822c0f2037,30,0x6b50de51b0638c85168bc41898290c51f800e30f4663ccc4950513e02ae05c1965327da48b46e5152d2f543a187538f28330265f0cbc8eed⟩,
⟨2172,0x69bc1fa0f107282a413008b03c8160092037,28,0x1f1a4664c4b98d82636527072d0f581788283c64b101217060038cc495052a5a5ea8cc0997c32f252c4b1c165327da48b4bc00eed⟩,
⟨202,0x1f00e506c82a4116037,42,0xc9e949e2b2047588ec119931b05260626087c01945e00bc20bac14a63a18a588ea7001c3ca0a8289f015703d485c1965327da48b4a968a461b945ea8cc0997c32f254d8cb50012247048e491d0eed⟩,
⟨2460,0x35921fe0fe07002000ff07e83d01dc0ec06c832417008b,17,0xbe22c8051b8b95172c2d685c44ba4171b2c6a58c45c1800e2c70594c9f6922d⟩,
⟨1189,0x1ac907f83f41e20ee076039c1b20c9054822c0f2037,31,0x1294b8b16b41cc05d94adf94972e3a53044ce195532b463bcc6c193d32786504acb800e2a0a27c055c0b832ca64fb49168dca2a5a5ea8cc08eed⟩,
⟨2460,0xd3783c41a20c904581e40b004d,16,0xe4033a05e20e5a2d5835543bf0b8327da48b4c2b198f33126604cbe1979⟩,
⟨2604,0x34de1fe0e004001fe0ee07383801780b804581e40b004d,23,0x3800b2007272bc82f886740bc42b7e51b872d17650efc2e0cb2993ed245a0038c2b198f33126604cbe1979⟩,
⟨1189,0xd3783fc1fa0f1077039c1b20c9054822c0f2037,34,0x9f397472e985c5cb5816b4145863b4cae993c2b2656504ce0cd22dd41294b1c123d001c65e8a8289f015702e0cb2993ed245a3728a9697aa330265f0cbc8eed⟩,
⟨1189,0x1f00d906482a4116037,46,0x27e84d51ae6266c3d696b02d6456fc6d50a1b1cb439805ea0b0a175828587bf84a5331e662455c0b8327da48b4bb9977b09b23a9074c0eec32f43d485230dca33020328bd5197c32f254d8cb50012247048e491d0eed⟩,
⟨2460,0x36fda9dcbb04001fe0fd07883a01c20d906402f817009004581a0092030,22,0x65e157d29163348a381594093c355427a0429243a00386e517aa331e6624cc0997c2c70594c9f6922d⟩,
⟨202,0xf806c82a4116037,56,0x4620bec2c28e32133848f04238f3a1cb42a0c5c58f581788258c7600c4c1486129426c8ea41d300328a9689f0148c0ce83bf196b247e37287940eec32f45ea8cc38ab81ea42e0cbec187a331e6624cc0997c32f254d8cb50012247048e491d15052ca64fb49168eed⟩,
⟨1189,0xd6484001fe0fd07b03c41d00e406f036c1a00b0,5,0x174c2b145deccc097aa⟩,
⟨2460,0x34de100078834013809004581d00b405802a8110070019,13,0x3fe0d1610bc27584f220240038bec198f33126604cbe1979⟩,
⟨2544,0x69bc2000f1068022c0e805a02c015408801d,9,0x4eb0d1613d8007198f33126604cbe1979⟩,
⟨2604,0x353a10007e83c41d00e106f03701b60d006482e014009d04582000fe061,30,0x6938b201662346877c946d1ee45608ac898ee27d86504c5f8fa72466404891e988e331e6624bb9957c2c70594c9f6922d001c5ea8cc0997c⟩,
⟨1189,0xd3783f41e20e807083641700a004582000f2061,50,0x988194119a43e7c272099c09e4156851609f01f0c12946b98de52d605ac8b5a13c91d80303079d0aa615543a9074c157c2c704048cb5923f2ca600386e50eec32f42ae05c193ed245a61e8cc79989330265f0cbc8e721cec39dc73c0eed⟩,
⟨2460,0x34de26607e022c0f2058,11,0x37c46d50f7f33126604cbe19791cc03d649f6922d⟩,
⟨1189,0x69bc1fa0f107083641520a004582000f2061,10,0x252952d33025ea8cbe19792a0a594c9f6922d⟩,
⟨202,0x7c036415208b,54,0xc54995922a0597817d82fe1de80b4469c8f3818b22e105530c4c17543ba076902f11e1c12944ce0e781cec3d64a470e602eca27bc065121d243c594c0070dca15703d485c193ed245a609cc36987a331e6624cc0997c32f254d8cb50012247048e491d0eed⟩,
⟨1189,0x6c8c0f20710340160082029,14,0x3d7878c0fbe2a984258a9c15502f2c55c17ff30f4663ccc48eed⟩,
⟨2544,0x69bc1b208b04001e40d0029,29,0xc4c05b65ad014b17651bca1f7c3d789ef10ea2a586d70aa614360ce86e50f2815702e0c9f6922d2ffe61e8cc79989330265f0cbc8eed⟩,
⟨202,0x3e01b208b,54,0xa3803f62d545b0423d03191efe3e1872d0e5113de0c345ea0bd51eb02f107ac896313e019ac25288161d980328bff998f1ea46624cc397aa330265f0cbc953632d400486e51239247448e019d077e32d648fc5c1965327da48b4cbd99771f6440480070eed⟩,
⟨2544,0x37af9d113383fc1fa0f2078838417c0b8054022c0f2030,23,0x51c01fb16ac2d8211e81868905102c3b3019d077e32d648fcb2993ed245a0038bff89ef2a6c48e091c923a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨2604,0x1b23ce8832411608103c81d00d0058,60,0x1f444db0b4914b6299a5e20a4b94d81e743ab05528a9d157061e8adf8eec32784eb091a147031c462b4ac998d832825650b560f0913e039687288bc41eb03d644b19653331e5eb4cbd1536247048e491d0f7f17a819ac5e5998732f665dc7d910121f0c2f545c193ed245a66240070eed⟩,
⟨2604,0xd91e74419208b04081e40d0058,57,0x133714e24d44a62957c29623ae474c0e861d483ce05161429275864f8a3815942d5800387c589ef2b7e58e07940eec1e1227c072d0f7f17a83e185ea866b330e65eccbb8fb2202439445e20f581eb2258cb29998f33125eb4cbd1536247048e491d0bcb17064fb49168eed⟩,
⟨2172,0x6eaf4de0f107403941900a904582040f2058,19,0x1f48c7793ac293821f0a588f8b13de3d64b1c0f7f17a8594c72d0bc417064fb49168c4c⟩,
⟨1484,0x1b50d9184001fe0fd07c03c81e20ee074039c1c20c805f02e016e0a9050022c0b0037,16,0x2e5c3eb0b2014cd32b463d8b7805cc28e04048b2993ed245a0038a6c15e4⟩,
⟨1484,0xd91e7441f008b04081e40d0058,67,0x32f0b72957d19a4565024f0d5509e81614123023105f650a491a13ac0b985decbb9887c189828b019d121d0efc65ac91f800e2fb03e2c4f795bf2c7065e477608471e1227c072d0f7f17a83e185ea866b330e65eccbb8fb2202439445e20f581eb2258cb29998f33125eb4cbd1536247048e491d0bcb17064fb49168eed⟩,
⟨2172,0x1b23d64889443a1fe0d404001fe0f207883a01c80e106c032417c0b805b82a414208b,18,0x9a091d42e2e523c9ac94c1233c5334b2014972bc85360bbd97732ca64fb4916800e⟩,
⟨1484,0x6c8f3a20f804582040f2058,62,0x99b8a7126a25314abe178429625df043e18d832ba50a49d6193e32786504ac994702b285ab076005cc1e1227c0bd6997c1cb465e8cbc9536247248e891c000e0194663c7c589631eb027bcadf8f591ca22f103358bcb330e65eccbb8fb220243e185ea96381efe2f505c199892ca64fb49168eed⟩,
⟨2604,0x6eaf3a00f107403841b00c904582040f2058,39,0x59acb3e8fae31f863c8c7b0e122f045cccb9096f92f1063b0c75147028d81f48b56045620240038bec198f1f163d604f78f591ca22f107c30bd52c703dfc5ea0b832ca64fb4916996a⟩,
⟨2623,0x6eac1e40e806c02a41400990458220102079,11,0x63548d198ec230e1f480070f8b2b7e3d649f6922d⟩,
⟨2638,0x36461a807903a01920b805b82c0152099,6,0xbb994b129b046649d911cd⟩,
⟨2639,0x1b23ce803601920a904582040f2058,58,0x1a103c8070e346466896a92d4e3554aca193e31aa293833313a2147e1a988e68fa50b0c3c7c21c8e0c1c28106c72e0a2c2a201df800717cb2fb0663c7c5896313de56fc7ac8e51178819ac5e5998732f665dc7d910121f0c2f54b1c0f7f17a82e0ccc4965327da48b4cb50c96⟩,
⟨2651,0x6c8c1c00a804582040f2048,20,0x8f422204058e0c08363968cbd99771f644048bff998f33122f105c189ef1eb24fb49168eed⟩,
⟨2604,0xd91e7401b00c904582040f2058,27,0x202c23d16c11da210a4516084714b6293c64b17ff331e66244f78f590cd62f2c5c193ed245a661ccbd99771f644048cb4996a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<102 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x82010001f803e007a00f001d803a007200e001b8036006a00d00198032006200c0017802e005a00b0015802a005200a00138026004a009001180220042008000f801e003a007000d801a0032006000b8016002a005000980110020003c006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0x102020003f807e00fa01f003d807a00f201e003b807600ea01d0039807200e201c0037806e00da01b0035806a00d201a0033806600ca0190031806200c2018002f805e00ba017002d805a00b2016002b805600aa0150029805200a20140027804e009a0130025804a009201200238046008a01100218042 else 0x184030406000bf017c02f405e00bb017402e405c00b7016c02d405a00b3016402c405780ae015a02b005580aa015202a005380a6014a029005180a20142028004f809e013a027004d809a0132026004b8096012a0250049809201220240047808e011a0230045808a011202200438086010a02100418082)) else (if page<4 then 0x208040c0810101020003fc07f00fd01f803e807c80f801ee03d807a80f401e603c807880f001de03b807680ec01d603a807480e801ce039807280e401c6038807080e001be037806e80dc01b6036806c80d801ae035806a80d401a6034806880d0019e033806680cc0196032406400c7018c031406200c3 else (if page<5 then 0x28a05100a181420282050009f813e027a04f009d813a027204e009b8136026a04d00998132026204c0097812d025804ac09501290250049c09301250248048c09101210240047c08f011d0238046c08d01190230045c08b01150228044c08901110220043c087010d0218042c08501090210041c0830105 else 0x30c06140c20183030406040c0017f02fc05f40be017a02f205e00bb817602ea05d00b9817202e205c00b7816e02da05b00b5816a02d205a00b3816602ca05900b1816202c205800af815e02ba05700ad815a02b205600ab815602aa05500a9815202a205400a7814e029a05300a5814a029205200a38146))) else (if page<9 then (if page<7 then 0x38c07140e201c3038407040e001bf037c06f40de01bb037406e40dc01b7036c06d40da01b3036406c40d801af035c06b40d601ab035406a40d401a7034c06940d201a3034406840d0019f033c06740ce019b033406640cc0197032c06540ca0193032406440c8018f031c06340c6018b031406240c40187 else (if page<8 then 0x40c081410202030404080410001ff03fc07f40fe01fb03f407e40fc01f703ec07d40fa01f303e407c40f801ef03dc07b40f601eb03d407a40f401e703cc07940f201e303c407840f001df03bc07740ee01db03b407640ec01d703ac07540ea01d303a407440e801cf039c07340e601cb039407240e401c7 else 0x48c0914122024304840904120023f047c08f411e023b047408e411c0237046c08d411a0233046408c4118022f045c08b4116022b045408a41140227044c0894112022304440884110021f043c087410e021b0434086410c0217042c085410a021304240844108020f041c0834106020b041408241040207)) else (if page<10 then 0x50c0a14142028305020a0013f827e04fa09f013d827a04f209e013b827604ea09d012a027304e409c4138026f04dc09b4136026b04d409a4134026704cc0994132026304c40984130025f04bc097412e025b04b4096412c025704ac0a0812a825304a40944128024e049a0930125851b049409241240247 else (if page<11 then 0x58c0b1416202c305840b0415f82be057a0af015d82ba05720ae015b82b601f60ad415a02b305640ac415802af055c0ab415602ab05540aa415402a7054c0a9415202a305440a84150029f053c0a7414e029b05340a6414c0297052c0a5414a029305240a44148028f051c0a34146028b05140a241440287 else 0x60c0c14182030306040c0418002ff05fc0bf417e02fb05f40be417c02f705ec0bd417a02f305e40bc017782ee05da0bb017582ea05d20ba017382e605ca0b9017182e205c20b8016f82de05ba0b7016d82da05b20b6016b82d605aa0b5016982d20a0a0b4416802cf059c0b3416602cb05940b2416402c7)))) else (if page<18 then (if page<15 then (if page<13 then 0x68c0d141a2034306840d041a0033f067c0cf419e033b06740ce419c0337066c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327064c0c94192032306440c84190031f063c0c7418e031b06340c6418c0317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307 else (if page<14 then 0x70e0e181c2838407060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b8837006de0db81b6836c06d60da81b4836806ce0d981b2836406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48347 else 0x78e0f181e283c407860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398072e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388)) else (if page<16 then 0x80e1018202840408063898201040108000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e107c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d507a60f481e883d0079e0f381e683cc07960f281e483c8 else (if page<17 then 0x88818642210441088010fc21f043d087810ec21d0a5f087210e0a140a50086e10d821a8434086610c82188430085e10b8216842c085610a82148428084e10982128424084610882108420083e107820e841c0836106820c8418082e105820a8414082610482088410081e1038206840c081610282048408 else 0x9061208240848008fe11f823e847c08f611e851b847908f011dc23b047508e811cc239047108e0093c237046d08d811ac235046908d0119c233046508c8118c231046108c0117c22f045d08b8116c22d045908b0115c22a845408a61148228886708a0113c227044d0898112c22504490890111c2230445))) else (if page<21 then (if page<19 then 0x988130c26104c1098012fc25f04bd097812ec25d04b9097012dc25b04b5096812cc25904b1096012bc2570348095a12b025584aa095212a025384a609480b0025184a20942127c24f049d0938126c24d04990930125c24b04950928124c24904910920123c247048d0918122c24504890910121c2430484 else (if page<20 then 0xa0c0f5028205030a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427984f209e213c027784ee09da13b027584ea09d213a027384e609ca139027184e209c2138026f84de09ba137026d84da09b0135c26b04d509a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c5 else 0xa90151c2a305450a88150c2a105410a8014fc29f053d0a7814ec29d05390a7014dc29b05350a6814cc29905310a6014bc297052d0a5814ac29505290a4e149829285240a46148829085200a3e147828e851c0a34146428c05170a2c145428a05130a241444288050f0a1c1434286050b0a1414242840507)) else (if page<23 then (if page<22 then 0xb10161c2c305850b08160c2c105810b0015fc2bf057d0af815ec2bd05790af015dc2bb05750ae815cc2b905710ae015bc2b7056d0ad815ac2b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d0ab8156c334855a0ab215602ab85560aa8154c2a905510aa0153c2a7054d0a98152c2a50549 else 0xb9217202e385c60b8a17102e185c20b8217002df85bd0b7816ec2dd05b90b7016dc2db05b50b6816cc2d905b10b6016b82d68a330b5816ac2d505a90b50169c2d305a50b48168c2d105a10b40167c2cf059d0b38166c2cd05990b30165c2cb05950b28164c2c905910b20163c2c7058d0b18162c2c50589) else (if page<24 then 0xc12182030386060c0a181030186020c0218002ff85fe0bfa17f02fd85fa0bf217e02fb85f60bea17d02f985f20be217bc2f805ee0bda17b02f585ea0bd217a02f385e60bca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d20ba212802e805cf0b9c17342e585ca else 0xc94192432406470c8c191432206430c841904320063f0c7c18f431e063b0c7418e431c06370c6c18d431a06330c6418c4318062f0c5c18b4316062b0c5418a431406270c4c189431206230c441884310061f0c3c187430e061b0c34186030b86160c2a185030986120c221840307860e0c1a1830305860a))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then 0xd1a1a30345868a0d121a2034386860d0a1a1034186820d021a0033f867e0cfa19f033d06790cf019dc33b06750ce819cc33906700cde19b8336866c0cd419a033386660cca199033186620cc2198032f865e0cba197032d85af0cb4196432c06570cac195432a06530ca41944328064f0c9c1934326064b else (if page<27 then 0xd9a1b3036586ca0d921b2036386c60d8a1b1036186710d841b0436006bf0d7c1af435e06bb0d741ae435c06b70d6c1ad435a06b30d641ac435806af0d5c1ab435606ab0d541aa435406a70d4c1a9435206a30d441a84350069f0d3c1a7434e069b0d341a6434c06970d2c1a5434a06930d241a44347868e else 0xe1a1c30385870a0e121c2038387060e0a1c1038187020e021c0037f86fe0dfa1bf037d86fa0df21be037b86f60dea1bd037986f20de21bc037786ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e20dc21b8036f86de0dba1b7036d86da0db21b6036b86d60daa1b5036986d20da21b4036786ce)) else (if page<29 then 0xe9a1d303a5874a0e921d203a387460e8a1d103a187420e821d0039f873e0e7a1cf039d873a0e721ce039b87360e6a1cd039987320e621cc0397872e0e5a1cb0395872a0e521ca039387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a0e321c6038b87160e2a1c5038987120e221c40387870e else (if page<30 then 0xf1a1e303c5878a0f121e203c387860f0a1e103c187820f021e003bf877e0efa1df03bd877a0ef21de03bb87760eea1dd03b987720ee21dc03b7876e0eda1db03b5876a0ed21da03b387660eca1d903b187620ec21d803af875e0eba1d703ad875a0eb21d603ab87560eaa1d503a987520ea21d403a7874e else 0xf981f2c3e507c90f901f1c3e307c50f881f0c3e107c10f801efc3df07bd0f781eec3dd07b90f701edc3db07b50f681ecc3d907b10f601ebc3d707ad0f581eac3d507a90f501e9c3d307a50f4816f83d187a20f421e803cf879e0f3a1e703cd879a0f321e603cb87960f2a1e503c987920f221e403c7878e))) else (if page<34 then (if page<32 then 0x1018202c40508091010201c40308051008200c401080110001ffc3ff07fd0ff81fec3fd07f90ff01fdc33d87f60fea1fd03f987f20fe21fc03f787ee0fda1fb03f587ea0fd21fa03f387e60fca1f903f187e20fc21f803ef87de0fba1f703ed87da0fb21f603eb87d60faa1f503e987d10fa01f3c3e707cd else (if page<33 then 0x109c2134426084b109421244240846108a211042188421082210041f883e107a20f041d883a107220e041b8836106a20d04198832106220c0417882e105a20b0415882a105220a04138826104a209041188221042208040f881e103a207040d881a1032206040b88161028204c40908111020203c407080d else 0x111e2238446888c111622284448888110e2218442888411062208440888010fe21f843e887b10f421e443c087710ec21d443a087310e421c4438086f10dc21b4436086b10d421a4434086610ca2190431886210c21294430085f10bc217442e085b10b4216442c085710ac215442a085310a42144428084f)) else (if page<36 then (if page<35 then 0x119e233846688cc1196232846488c8118e231846288c41186230846088c0117e22f845e88bc117622e845c88b8116e22d845a88b4116622c845888b0115e22b845688ac115622a845488a8114e229845288a41146228845088a0113e227844e889c1136226844c8898112e225844a8894112622484488890 else 0x1220243c487090d1218242c48509091210241c48309051208240c480890011fe23f847e88fc11f623e847c88f811ee23d847a88f411e623c847888f011de23b847688ec11d623a847488e811ce239847288e411c6238847088e011be237846e88dc11b6236846c88d811ae235846a88d411a6234846888d0) else (if page<37 then 0x129a25304a5894a129225204a38946128a25104a189421282250049f89f0127c24f449e093b127424e449c0937126c24d449a0933126424c4498092f125c02c0496892c125624a84948928124e24984928924124624884908920123e247827a091d1238246c48d09191230245c48b09151228244c4890911 else 0x131a26304c5898a131226204c38986130a26104c18982130226004bf897e12fa25f04bd897a12f225e04bb897612ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af895e12ba25704ad895a12b225604ab895612aa25504a9895212a225404a7894e)))) else (if page<44 then (if page<41 then (if page<39 then 0x139e27384e689cc139627284e489c8138e27184e289c4138627084e089c0137e26f84de89bc137626e84dc89b8136e26d84da89b4136626c84d889b0135e26b84d689ac135626a84d489a8134e26984d209a3134426844d0099f133c26744cd899a133226604cb8996132a26504c98992132226404c7898e else (if page<40 then 0x1420283c5070a0d1418282c5050a091410281c5030a051408280c5010a01140027fc4ff09fd13f827ec4fd09f913f027dc4fb09f513e827cc4f909f113de27b84f689ec13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d813ae27584ea89d413a627484e889d0 else 0x14aa29505298a5214a2293422b0a4c149629285248a4809b2291c5230a451488290c5210a41148028f851e8a3c147628e851c8a38146c28d451a0a32146228c05178a2e145a28ac5150a291450289c5130a251448288c5110a211440287c50f0a1d1438286c50d0a191430285c50b0a151428284c5090a11)) else (if page<42 then 0x15302a5c54b0a9515282a4c5490a9115202a3c5470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a81150029fc53f0a7d14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac5350a6914d0299c5328a6414c629885308a6014bc297452e0a5a14b2296052b8a56 else (if page<43 then 0x15ae2b5856a8ad415a62b485688ad0159e2b385668acc15962b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8156e2ad855a844315682acc5590ab1155e2ab85568aac15562aa80970aa915502a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d0a99 else 0x162e2c5858a8b1416262c485888b10161e2c385868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e8afc15f62be857c8af815ee2bd857a8af415e62bc85788af015de2bb85768aec15d62ba85748ae815ce2b985728ae415c62b885708ae015be2b7856e8adc15b62b6856c8ad8))) else (if page<47 then (if page<45 then 0x16ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d185a28b4416862d085a08b40167e2cf859e8b3c16762ce859c8b38166e2cd859a8b3416662cc85988b30165e2cb85968b2c16562ca85948b28164e2c985928b2416462c885908b20163e2c7858e8b1c16362c6858c8b18 else (if page<46 then 0x17302e5c5ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b8417062e085c08b8016fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b7416e62dc85b88b7016de2db85b68b6c16d62da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b58 else 0x5e22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6178a2f105e18bc217822f005df8bbd17782eec5dd0bb917702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b99)) else (if page<49 then (if page<48 then 0x1830305c60b0c151828304c6090c111820303c6070c0d1818302c6050c091810301c6030c051808300c6010c0118002ffc5ff0bfd17f82fec5fd0bf917f02fdc5fb0bf517e82fcc5f90bf117e02fbc5f70bed17d82fac5f50be917d02f9c5f30be517c82f8c5f10be117c02f7c5ef0bdd17b82f6c5ed0bd9 else 0x18ae315862a8c5418a631486288c50189e31386268c4c189631286248c48188e31186228c44188631086208c4014b630fc61f0c3d187830ec61d0c39187030d861a8c34186630c861889a5186030bc6170c2d185830ac6150c291850309c6130c251848308c6110c211840307c60f0c1d1838306c60d0c19) else (if page<50 then 0x192c325464a0c930aaa32486488c90191e32386468c8c191632286448c88190e32186428c84190632086408c8018fe31f863e8c7c18f631e863c8c7818ee31d863a8c7418e631c86388c7018de31b86368c6c18d631a86348c6818ce31986328c6418c631886308c6018be317862e8c5c18b6316862c8c58 else 0x19ae335866a8cd419a633486688cd0199e33386668ccc199633286648cc8198e33186628cc4198633086608cc0197e32f865e8cbc197632e865c8cb8196e32d865a8cb3196432c46580caf195c32b46560cab195432a46540ca7194c32946520ca3194432846500c9f193c327464e0c9b1934326464c0c97)))))) else (if page<76 then (if page<63 then (if page<57 then (if page<54 then (if page<52 then 0x1a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a0e34186828d041a0634086808d0019fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c86788cf019de33b86768cec19d633a86748ce819ce33986728ce419c633886708ce019be337866e8cdc19b6336866c8cd8 else (if page<53 then 0x1aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d48186e351c6a30d451a88350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d351a6834cc6990d311a6034bc6970d2d1a5834ac6950d291a50349c6930d251a48348c6910d211a40347c68f0d1d1a38346c68d0d19 else 0x1b2c36546ca0d931b2436446c80d8f1b1c36346c60d8b1b1436246c40d871b0c36146c20d831b0436046c00d7f1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d732bd835c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d601abe35786ae8d5c1ab635686ac8d58)) else (if page<55 then 0x1ba237406e78dce1b9a37306e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6205ec6d8099c0b9828b040a8daf1b5c36b46d60dab1b5436a46d40da71b4c36946d20da31b4436846d00d9f1b3c36746ce0d9b1b3436646cc0d97 else (if page<56 then 0x1c2238407078e0e1c1a38307058e0a1c1238207038e061c0a38107018e021c0238006ff8dfe1bfa37f06fd8dfa1bf237e06fb8df61bea37d06f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd2 else 0x1ca639487288e501c9e39387268e4c1c9639287248e481c8e39187228e441c8639087208e401c7e38f871e8e3c1c7638e871c8e381c6e38d871a8e341c6638c87188e301c5e38b87168e2c1c5638a87148e281c4e38947118e221c42388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e12))) else (if page<60 then (if page<58 then 0x1d2a3a507498e921d223a407478e8e1d1a3a307458e8a1d123a207438e861d0a3a107418e821d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda39ac7348e681cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e581cae395872a8e54 else (if page<59 then 0x1daa3b507698ed21da23b407678ece1d9a3b307658eca1d923b207638ec61d8a3b107618ec21d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e96 else 0x1e2a3c507898f121e223c407878f0e1e1a3c303358f0b1e143c247840f071e0c3c147820f031e043c047800eff1dfa3bf077d8efa1df23be077b8ef61dea3bd07798ef21de23bc07778eee1dda3bb07758eea1dd23ba07738ee61dca3b907718ee21dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed6)) else (if page<61 then 0x1eaa3d507a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f421e823d0079f8f3e1e7a3cf079d8f3a1e723ce079b8f361e6a3cd07998f321e623cc07978f2e1e5a3cb07958f2a1e523ca07938f261e4a3c907918f221e423c8078f8f1e1e3a3c7078d8f1a1e323c6078b8f16 else (if page<62 then 0x1f223e407c78f8e1f1a3e307c58f8a1f123e207c38f861f0a3e107c18f821f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db07b58f6a1ed23da07b38f661eca3d907b18f621ec23d807af8f5e1eba3d707ad8f5a1eb23d6024287d2108e28fc7ab8f56 else 0x1fa23f407e78fce1f9a3f307e58fca1f923f207e38fc61f8a3f107e18fc21f823f007df8fbe1f7a3ef07dd8fba1f723ee07db8fb61f6a3ed07d98fb21f623ec07d78fae1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f92)))) else (if page<69 then (if page<66 then (if page<64 then 0x20224040807900e201a4030805900a201240208039006200a40108019002200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd2 else (if page<65 then 0x20a24140827904e209a4130825904a209241208239046208a411082190422082410081f903e207a40f081d903a207240e081b9036206a40d08199032206240c0817902e205a40b0815902a205240a08139026204a409081190222042408080f901e203a407080d901a2032406080b9016202a40508099012 else 0x21224240847908e211a4230845908a211242208439086210a421084190822102420083f907e20fa41f083d907a20f241e083b907620ea41d0839907220e241c0837906e20da41b0835906a20d241a0833906620ca4190831906220c2418082f905e20ba417082d905a20b2416082b905620aa41508299052)) else (if page<67 then 0x21a2434086790ce219a433086590ca2192432086390c6218a431086190c22182430085f90be217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae215a42b085590aa215242a085390a6214a429085190a22142428084f909e213a427084d909a2132426084b9096212a42508499092 else (if page<68 then 0x22224440887910e221a4430885910a221244208839106220a441088191022202440087f90fe21fa43f087d90fa21f243e087b90f621ea43d087990f221e243c087790ee21da43b087590ea21d243a087390e621ca439087190e221c2438086f90de21ba437086d90da21b2436086b90d621aa435086990d2 else 0x22a645488a89150229e45388a60528229245208a39146228a45108a191422282450089f913e227a44f089d913a227244e089b9136226a44d08999132226244c0897912e225a44b0895912a225244a08939126224a449089191222242448088f911e223a447088d911a2232446088b9116222a44508899112))) else (if page<72 then (if page<70 then 0x232646488c89190231e46388c6918c231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45588aa9154 else (if page<71 then 0x23a647488e891d0239e47388e691cc239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0233e46788ce919c233646688cc9198232e46588ca9194 else 0x2428484c90912112420483c907120d2418482c90512092410481c90312052408480c9011201240047fc8ff11fd23f847ec8fd11f923f047dc8fb11f523e847cc8f911f123e047bc8f711ed23d847ac8f511e923d0479c8f311e523c8478c8f111e123c0477c8ef11dd23b8476c8ed11d923b0475c8ea91d4)) else (if page<74 then (if page<73 then 0x24a8494c929125124a0493c927124d2498492c92512492490491c92312452488490c9211240247e48f800900ca247a48f091d923a0d20003891c923810f848dc91b1234246648c89189230245a48ac91492281204489c91312252448488c911046f2440487c90f121d2438486c90d12192430485c90b1215 else 0x25284a4c949129125204a3c947128d25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b127524e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c931126124c0497c92f125d24b8496c92d125924b0495c92b1255) else (if page<75 then 0x25a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b525684acc95912b125604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d129925304a5c94b1295 else 0x26284c4c989131126204c3c987130d26184c2c985130926104c1c983130526084c0c981130126004bfc97f12fd25f84bec97d12f925f04bdc97b12f525e84bcc97912f125e04bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d5))))) else (if page<89 then (if page<82 then (if page<79 then (if page<77 then 0x26a84d4c9a9135126a04d3c9a7134d26984d2c9a5134926904d1c9a3134526884d0c9a1134126804cfc99f133d26784cec99d133926704cdc99b133526684ccc999133126604cbc997132d26584cac995132926504c9c993132526484c8c991132126404c7c98f131d26384c6c98d131926304c5c98b1315 else (if page<78 then 0x27284e4c9c9139127204e3c9c7138d27184e2c9c5138927104e1c9c3138527084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb137526e84dcc9b9137126e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ad135926b04d5c9ab1355 else 0x27a64f489e893d0279e4f389e693cc27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b4149c4ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd139927304e5c9cb1395)) else (if page<80 then 0x28265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f293e427c64f889f093e027be4f789ee93dc27b64f689ec93d827ae4f589ea93d4 else (if page<81 then 0x28a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca151429284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a9414 else 0x2928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b1455))) else (if page<85 then (if page<83 then 0x29a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b1495 else (if page<84 then 0x2a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d5 else 0x2aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b1515)) else (if page<87 then (if page<86 then 0x2b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab1555 else 0x2baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb9596) else (if page<88 then 0x2c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d6 else 0x2cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c1617)))) else (if page<95 then (if page<92 then (if page<90 then 0x2d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c1657 else (if page<91 then 0x2db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c9698 else 0x2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc05b7cb6f16dd2db85b6cb6d16d9)) else (if page<93 then 0x2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a else (if page<94 then 0x2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a else 0x2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a))) else (if page<98 then (if page<96 then 0x30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da else (if page<97 then 0x30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a else 0x31346264c4c1897312c6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a)) else (if page<100 then (if page<99 then 0x31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b else 0x3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f931ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc) else (if page<101 then 0x32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d else 0x663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 51, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6515) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6544, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760) j)) : ∀ i<6515, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
