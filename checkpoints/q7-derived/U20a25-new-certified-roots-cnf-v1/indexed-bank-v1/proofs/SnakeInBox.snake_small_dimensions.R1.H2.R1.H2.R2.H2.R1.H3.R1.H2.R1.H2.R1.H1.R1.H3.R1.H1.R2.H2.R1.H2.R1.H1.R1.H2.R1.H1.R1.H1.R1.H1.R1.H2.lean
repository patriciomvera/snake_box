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
    let pair : Nat × Nat := if page<102 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2eab028b30027e4f0908100904019d0c40030d03150702019f182028040301c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c190c05022f8501eb04400c307f090107201f0c031c0f140d0f050303c520020518031d0704042a03061201020c07031b02a201d920010f040b0909025b33a10401a4040c030306090203b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d060330f948496f09010211080301b55b34ed1112130b0d080302bd33d2205b39050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e051007040802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050131ba1f200908703c070104b43284380c022806016e0c020424050103a938040321050130a303b357201d050133d001801a030102e9019e328f180809372024190a010c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d11b010209040c080101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,529) else (if page<2 then (0x3001031010020208010233e5091728030185060331c6041721070f79070333e50642030e7706033c01031c01030c01032f8502b301e11e080408070103db2fb103a3105420180702110e050c140b0d070230a403e121120e150807021b02bb1601b119100f070330fa01b608043607090106080a03260a09080405039b0832080715030507090106010102a101a916320107100313090233fb01b601073a07100f05090133c618474004023c0102039d300c03240502328c08670303202002021c0102300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020d0210010e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12040735b90210010707060301e007090b040401bd01d70713040501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf050a12010e11300c0236d7032404282506023484671040392f060304872f8603b240280504049d2ebc03ee100f071a071907210b0201c0300f031e0502318a018040200404318a0180411f1805032eea1b02bb166a402010180902070802022a0a0903090903378a042503041404081d071503050800,513) else (0x1cf210b0420050334a601b730030401c0271803035b019d329b7c11050332c701af0f030534ab0186020635aa07083a040401af1138030402a301af1237040401c03008030401c1300707040336f22d0b04180502018732ff38019f09110e082109032f8502bb01c1030636ff0108061910060333b62f091728034620080502bb01af14030602bb01c0031d04054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f1111080301af11200110050301c1061910010e0602019f1c44030333af01fc0d375b20060401c01b0204019f300c24040334e8251f030302e932fd41250a30170c11090303c51b020437241b0a0e0c060301c0201c03040301e11c02041c0e1b010205033a03d61a02010c060201fc030309040204b52ebc1c03a90188050301c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301b632f5306e3a0504019f2138030401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803378a010603c0010603bc042510040331863b040801991c0c030c090101c020100304019f2127090f0503080425110709030c03090a0101e02f32a5570801910843080201e01008073c0502380102202002021808050300,513))) else (if page<4 then (0x33b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18040436e3380505120106070204872f8503ea0c38050336f60c142404032d3488713e2e020a070c040a0237820c2c0202050236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e08100202420a0201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a026237070708121a02040121020f0d010201f72f8502b320600187070233e31a1050040230871b028301804e12100146090233fe07020e040501a708020707020f070334b30186020635b20712010e050301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0802100f11270b023192743b18040432c51b03cd0214100807191f0a0236da0c44030336e605300f1c050233fb300801c7040301af0848030301e333c620205009112e180c050b00,598) else (if page<5 then (0x2d33f901df120e050301c01f19030430fc0190085808070321080101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b02151e13090236da28020636fa081904060e1f07012d01f931866f1c042c251c0902318a018008391f1806024330df7a064021060331850185241802021c0401170a02019d5b30e672020c2f180f0a100b02318a018040200f05035c02fd31d9780f19170a0e0903328a0e1808060c171107091b0b01318a01801f2216221a070136de180c0c2c050236e313090314050301bb140204601f03060b0c240702000636eb3c03100402038c0441060e07060236da25033503180601039538040612030315080132fe7c04600748060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d05022008781f040301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e12030333c6112f0a0707031e08100609081b0204011e120236d70711112e05032d33fb01b7030533fb42025a19050533f9300186013018060301c00120030410570a4f270a0e07032d35ae45030401c038020436a05f210707050301c039020401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a200304018e113012170714050800,553) else (0x1f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e940412806022fac028c183f18110e321808330b0131b87a060859050201f92f8503b3372a05023293441b1204025a31952020210f30070331b87a0640170a060204872f8602e940040431b83720206901320701038c0c090329050436f2010603a410020510038c1c09031904062d090101f730cf018010313706023192740c2f04042f853f02fc260905040c0c041804032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b04190902319360206711050231f320700804024331d9021c1f061a0a072b0a0101805b150c030917070236da301d0328050103ad30ce3017100801a0070230a502f160123e050232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c20060234f10807051b05021f01402830050332f003a64107142406032f8502b30180030531b87a064017050331b80180400116050301b728081804023485120807110f060201c11e02042e33e77606041706042d33f901af0508150e070401ef010801bd2001b608120807120e090230a402f1017930050302a301af30030401da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050433df01f8020501c01f0811040302850804032d050403860d01021906071108070a0231a93001873a080624070101af30200321050600,590)))) else (if page<9 then (if page<7 then (0x33d903284c0d02650701018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c1304032ef1029544201807030c0d1c0a0235a9083851040335d5404504080f5c070102b343020402db1b3d41040232df02db16422819060201b632fc2040180f13070202f63d380952050101b42d5a2f338c08403d06510a0102ba33bd1453245006012e2d30fc03b33806064f080133a31812025a18040849090132f3041d137b050236da15020433af01fc0c181b4d0c070436e303090318050236e313090308050207080309150306022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa04018301072107022d34b2042054111f070236da01050006038c0c0c030335a60b010705050336da1104031c050235a9083860040331924f10150338060333a34f0c10180502028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de010503941d07030336e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a4180403113f06012ebb02a7287c0408100f30090231865b20083d1b060231865b200838061a0702318a0180083817050232b20608380801020c3c050a00,550) else (if page<8 then (0x101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d10107038b01070387010702ff40201008060107080002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e04061001d01707010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120c030201de020e020d0504080210260201c601090608030d0f0b1024020206110004872eea1c03a9019c05012d30fc02b3423e0193050700,518) else (0x7a0204080554270808010a290609060516070201c020100f0306060101ac29040803041d070230e60180402010050303d730dd2702601e0809340d140b02019f28082104042d31fd018e11411e010925410a055b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080330e601c020110e050301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070234b37e08320107071f080201c0011f18040401c02117070403018e3217220404018e32201801060f02080900180802021e01030e0103060240030102a301c11e190722060120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05021001e10707090712070130010220200202100102380103180802021e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d060101c0200717010e06020180311106080a0601380102180102101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102301002070400,426))) else (if page<10 then (0x2eea03bf1d2536050332a701802018050b071831090301b531de01f0070e1925041207130b0230e60180053b2310060231e628180f14040903080230e60180053b200504328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a70a0e0a073007022ee91d02b2776226060204872f8503cb3f1117060234a6019d1a3a0404019f1111200e10060232f004aa0d070907060235f6562a2a18050302b301c020180106060201c01724041105012d32eb018e2f3b077f0807050d0f0c01338d03944f1e120e13070201b22c040e050e060201c0201807030e060131bc03ee0f022c040f07045a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a1006020e0220190c04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060235aa18090f0830060230e002cb20510f0729070230a102bb01c00f210503019d5a2eac02bb01c0160a1008030199040b21041d06046001900f091f1a0f0f080201c0011f030532dc01c0160a10010e070201853b2112040301b730850482290408070c080302e901f831eb3b1918060436cc1b28110810060402eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a09080800,625) else (if page<11 then (0x31b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b0602039b043e030301b5019d31e17e38030e070230fe03d20f3a040301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d20f3204042d31d602a301c0040533ef0711030530a402a301be0230050402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c0300807031e060132934030080c05022d33a95001a807210f20080333ae297738040433ae29018827040401b70a2618040335ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a7080623040501af30081104044e2b0190030501c030020501c1010633c6404510052f0605019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c0300f030401c038020501f0080703021c060130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb0180402010060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a18050236bb040d0b49071117080101f82eac03b3180f0709182b160a0133b82f1041055b1315080900,552) else (0x33ef0f07120f191f070201c0270a030401b70930010e050334a601af1127110718070201f00807030213060235901d04387f0702180f090236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d0203080542030210100202180103080840030120023e030138082003012d31f11302b4110f121806080a5e0c03400103041c0240203e060308021e030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d07010838020262010320180202300103101002023001031008080301400103200206030120100f077d050220040202020204030131b108473f0402201f0202300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e020807080233da01bd230707020b0441090101e010020501e30d0807033e060133fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939080700,424))))) else (if page<18 then (if page<15 then (if page<13 then (0x33ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090135f6018023021d02070206090201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049201010180010136b867020130010124010122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020032dc50301f283f060103860d010202033030080131f3120e3e3a260601039f290204032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c0222203005040385012120040c060330040305022206012d33f901b7280818060201c11e020f0f050201b728080a0e0502039b2907090805020187339f380186210811070336ef1008071108060333a75e3303042d33f901df030535b1290205339f38018621040501c01f020536ef1008071207071f080130bd02b81e01402841070401af30081107051a070101e0130507052b060233ef0f071208071917080230a403e102380710060201c0012e030432f004b7020536ef380709040301c0330507040235af722909040536fb041724040f06012f8602b277094044060201c12e0907050a0a0700,447) else (if page<14 then (0x300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e0701027e6010020d0603018060100c03050302bd60120306028e01801f020a020109080232d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b02403641009020405170a0236e60c241421050103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad010603a8010603a5010603a00106039d01060398300c0309050202fd31d3018104081a1d110203180b01542b030608030904140901348401bb0b152411060101c0201c03030e060130e11c02d2019f031a1c03040d0a0133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020433ad01bb25030501c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101f72f8503b331300707090f050c0b00,496) else (0x32ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a010180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e0301400808030131c6011a031f0612760802043c020220200202201c02023001031010040d0400,439))) else (if page<16 then (0x1c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f1107012c32fa02d051050b0f161d0608110f0d0130a20390030710046e060a0e0a0131e1010431c320200185040231ad0c7403020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b1210f0531050431b11041156f050301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a0108010201bd4101180401201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e0202300e020f0400,415) else (if page<17 then (0x5b358b6654040402e901f831eb3b071218070332d001db1012040333b82f10083e5b1107031801851306020721100803040a0c03379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d01831728060204b531a51c0452540603018d33170a1e05022f8502bb019f241d17060202e932d6018d0b490505018e1b0c2607070710080233af010340010320080202020602020401030201914d030a12020408090101bd12111f0905060101bb14111f090502018d33201f050311070030a302da40080199050131ef400191030132af010331d94002032eef038a20080189050131e601025b31b9018003012f851a0380081f050231d3250b151b040f7a080131ad3f017904012f8501bb01af141d280602318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb0196193128017709012eef03aa08137605012eef02ea404604022eef03aa083e4b050101e001f831a60304290713383e0a0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a040233a53e5403022f33e2431127050132ae01801f08194808200801038a10086f0c050301c0300f03021c060132f43865540707190701019e2f85038a100189050202be32f3180741710602180a5e030233bd09681804023381107613040201c0300f0918100600,554) else (0x4330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090234d438651a3a0503019d23310303019d1212300e050234e90103400103100103019d339702043381010432910186020408783e09080502368f3d2338040334ab303d3b040401b623182004032eea02bf019d0b410f0707020206020201c0300b030304041803010f0919110f050336f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a201042eac03b337400402103002022f850104432eac048a030330b801c00197030320200202200103101010030132bd61020c09085a061f0504380c0232bb7010124e1f090137090233946d13601f03150703018060071805132907025b5b02a52ebb02e640290e29081b06180d026e2f8502bb6858050402a13220071701153a20100a0233fe071a030536ef180f18040302e9019d5b3285091816110803309f01a90f300a0e060330b61801a83f0a0806090f090102e901cc3281080e0b4918080232dc01af180f0a11060234a6019d5408060a060240010320020e030132d05c643e0d050132de01851a280f1d060201c00f30030533ae29018f2003061b070230df03d10408070c060236eb3c030907050240010320040c110400,488)))) else (if page<21 then (if page<19 then (0x1e00b0218041405070333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b0902328f201030061d02051e090231a769772010050201e32d34c7071148060360019b042216210707024028170505180605080101be1d021c010207070201c02018070302140700368f01010180010104892fd901c91f0c05070f1a19274f0c011b02d1018903031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06035a34a20f28201e2a07031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f00180600102250f09025301cf0e100b02493a08031b03d12903032001031008020202060202040438030132c51b02ce7c10201030080132ac245b2008194926080133c401032e3380061277050233cd010333ae4f02033398010432911802040612370303019d2f8603ad022b40060233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050101f00f05051e050330ae3801800523100807191f110b00,470) else (if page<20 then (0x1bd12110f0f0109070131ab01ff4806083d4d1f080301c0201e010504060132f901b221070402018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e0101100101380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c042407011d01893209040336e4010534d4010503a10105039137020432fc7d033404045e019101f807050c2c070407061b1c040401c30402180414060236e33903011305020395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060250741c1f030e20100f0a27241c0d0336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b230309130209140b00,450) else (0x80102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f09081009080120180803014001032001030204040301308501e033540403201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070235901b7e070708121a07090301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280a050108080232f11b03d21230070713080101804038030401804137030401a907030e2a07060301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d0309120109160800,432))) else (if page<23 then (if page<22 then (0x432eac038a03032eef02ea202001890501328a01022d31df02022eef02f043030230a3038a02022505022eef03902303022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a201004022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a307700502019d329118106705022eac03a31027040303a310081f40050210081f3010050233c511081f310f1907012f85028b43250b370e083f0306080c0230fa5f202021050530b765202003183f0a07180a01018a31d502d2380199050230a303a317086110060102e901cc2ef102c01041153b071218070c013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a0403401073030301c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf290711116007012040170300,537) else (0x590e20030302ea33bc1f310718060234b3770f131628060132be0e03773927060132c40180402707050232ac01b0103f030202210801329118020333ae06126f0402400102082002012f8602b201c10e111f0601348818103060050334ab087016092a060201ff050d1e12050201a0070a07200503318a018d330f080a060202be32ce2e10511f32070301f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef070f103105025001a807121e20060201872d31bc03a6483818070210010235bc03072a0403580706540707060232c401e70a08061006010830481f07120f070132ef01032eef03905a030331d9023b400402083802022f850104432eac048a03032eef03bb4f030320200202201808030101e00f1003021329070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f111008022f8602a3101c018b1d2b090709016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f2305050133b101b704261a05020180403f111305024001032004020201c02118020405010180601f060b35060201b90720190602060131b2018040271d050201c02007170105011908002f85038a200189180500,519)) else (if page<24 then (0x4b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603921c02011130060134d4350321040136dd0105039f0105039a01050396010503920105038f0105038b3c03091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e031b03031a080033ac01a70201018001012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070130a502d2083f50050201fb0411074805010232cf01f807110e06025a33d7790807090741080134af1301870302028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e030333e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d843201f1906032e318a184917152a090f0902020e020234c2018007030d0502040c30030132d301d8020234c2087803030851271f28190600,422) else (0x3c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e30050230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b0800,407)))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then (0x20010304023e030102bc32ef0f2120252e033d090134d66b0407390501200103040838030120010304100202020e0202080830030133ef01404411270601038c0b060605202407014001020420020136d703221d031e060131ce01bd0a4651121107011010020101cf102003150c0601028e34be23073107050708012020040301018061021c03063803080104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f60260a072a06026003031903061a031c0902038d02420418050232d001933202200612070236d7251d0e040334c2550b1f09080f0306080a033292050b1f1812060401c03f0a071105024001032002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040131a24917070e03511b080130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202001801b0400,483) else (if page<27 then (0x20010302043c0301200103020838030120010302100202040c020208083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d23070201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070132c72b4c0917050136da22020501091b1d03091307013192740c052a110719080232f10e224e30120e070232ee10317f050c060235ad019d020601c11e020635ab0201801b20050408080235af019b200a071106011b01cd01ff0c271d060240010302100202080810030134ab02130d0401328c084f0303202002030132bd6f20044d1f093808020180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040101c03f020501fe0105040810060134b1100f0301039023084f20031e0700018001012d33ad01fc0c03444c07031c0440030103f03e1d0300,493) else (0x1b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f0602432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b00503018041023c0a0502018040013e040433b301ff21213610300505170a0135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230a102bb01802f18050330e60180063d0419060235af3c4738040301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f3009050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030601c31c20030605030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050334eb420201bb04042d34e93f08380180060402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c5738200a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070201c10e3005050e090701308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e02401f0400,575))) else (if page<29 then (0x328a01042eef03b30204329c060204328804084f040231ef200a1b0312060304080f200a1b03080a090332b80908460402404002022f850104432eac03ea030330a3039a08480403020437030332880105020c0204328c082f0303202020030102b1261909080503019d309101c046030770070234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c0202080810030113381070040233840847090847190721090032e002da10176940060102860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070132e6018f0838111f09013709010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f09010707020180601f0309053007010180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101b543319742021c3007032d33e960220e0706020180601f0a0806290701018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c070130c0743b141d07180a4c090235f760031c060b12031b200a00,500) else (if page<30 then (0x35aa1237010605060101c0300807030224070001c03f0307040302ca4302043f03010607018f06010180010101f83197053d027b060101f82fdd01ba261c02017a080102d0182a067805012ef01902b12821071709080232b801037131b102032eef02f04303032eef039023086f050102f310020d0207086d08016a0101018b01c0182718050427041418096706014302a50915202202090d660a0132b80103432eac03b303032eef02f043030333ae2802032eef0390230303028f31c1180b2d113707022f850104712dfe03bb03032eef03900204052b0203328a01042eef03b3020430a402f043030428082f030231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11e321111273f0a010180023e03010180010320043c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c4f20210600,425) else (0x300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f05027032a0043b0408074904140a0230100202300e0202380802023801030801f702051a082707030806020301030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d0807032607000180010150010108010204400201202002011801011401010e010132936e0c090401400102380802013c01023808020232c60b4907070502040402014002022504002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060202cd3e050330050401b70a260a0e050201af12020501b70a30070705240700,399)))) else (if page<34 then (if page<32 then (0x3288380401050203190c015f0b0133c6225e030101e15b7131f01008081031070809400d01329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080132fd4071030232911868030201b433c30c045905022e70329f205118060131fa1076030232a302046d040232ec3f050507100103025f130b0133b209710303370920510612060131de019e610654050207051c170a1e080a500f0a0130c702b30130070184060233ad0704057b050233b80104329b0e7203023384101a25630e060131fe01c828010e090315160a080b0132cf30100183040233977902026f32aa20590605012f31e030100185050232d201042f32a5047c040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002011001020801020240020106020601051c2107012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e01091706021008270300,452) else (if page<33 then (0x838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e7070841050230a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030133d9018a2e0b040240010310040429040035b1102001a104012f8a02b80335030403018f080130a102da400302018731fa020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080132ec3f0604170f02670801339001c00f210f0366070133c6010332a91d020230c101f007080663060130bc018801b147040431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960280a00,475) else (0x33f601045d34b1020533d701050377020401b633a54f0f040334b3010533cf087e030435aa0708030334d8010433fe010435b1010534a901860107040301e334ce09030433a10291305602060140080110010308023e030110010308043c030132ac0180471838050132bb0718030332c20810030332ee10305709050333ef070f0207073107012d31d701d201f90621060234af020c640707020612090235a3070708040e2f070135a3070f12012e060135e301032d35b8020310010308010301e334dd020434850104358c010533d70186020435b1010503970801200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f182004022d33a901f807051c060335aa080910171806014001020810020133cb04086a061018200f090130ce018f100216093107022d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4008290700,434))) else (if page<36 then (if page<35 then (0xc0440030132c21402021001030408380301100103042002020818020231d50478081205142008011b01d12c047c5010010f040a0109190e01400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b0401349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d70187040202be32f408285f050235b2721d030235d3010334b3771003022d35b0020331d90187020334dd01820203080802022e3584080186040333a75e020334d001045c018734ce0f0140290700,409) else (0x1d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f05040180430c300404048931e1045c040534a50c6f2020030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b013289201d54040230b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad023c7f04034330b701a2021c050431907f20081905042f9f01f1651d071e080a080530b85868170a1e1101073f0a03018041023c040333cd450f0a13123807030e0901090e0f0a070201b50c1e2505050234a77c0708070218180107300b00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e74402d0600,470)) else (if page<37 then (0x31fb186e0302329301043291183737040235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050101800103400808030134a220204838050301f9328f0302050e031509281f0a06310e0031f3120e78040104862eea02e8020b01102306101d12490d0101f00f03020438060132ac0180471831050132e102d10711090404301f1011300c015b33b301f00708050433b301f00906031e060201f00f03021c05022d33f82b027c0f06042d33b101f1020c05040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f106080a040301f00f050517050235af7c0f090315060232c502e802020189090810080234b5018e0b070809100820090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f030535ab027c020d09060435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919021d08012ef102a138080f21070f29180a0231ff01f00f031e050333b301f00e01051c060331ff01f30c030618060304e131e60523100807070201e332d701f00f0a1806070201f00f0c18041906011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f040234a5021b682117060201ff030607110f060202e833f60810180811070132f10e224e220e120e080101f730e1019f0838110f092e090231c211102f221602020716160a0c012f86028a019f08191f2908300900,597) else (0x3ad010536da1e04030436d822021d03090601452d99067a0605012d33eb018d02200e3b07080201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac35050517481710080118181f310f0501018001030e161a020e0501018001034004020202020c03011001ec030a03340b310800,441))))) else (if page<44 then (if page<41 then (if page<39 then (0x2b2232005110603070a560a016b01f50a0e03010f0c54090102e707070703100603101a070707030d070408102b07110607030e520a0101c0380601052b0602018701a60f08200a07070a180a0201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f070710050302b803152a040501cb38071704043c01071e21070704053f070304090712070201b7182603057a01b71b230a050401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d01818080a0e1f490b0901338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c0309191d0309320800,537) else (if page<40 then (0x33e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d0702420180360710020f1a080201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a30201960265020c080335901b027c0e050435a4020b0136050235aa4048030436d70106030436d703041e2005025c33c6211f51171e07020404020130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069200137080004b1010133b601023388010232cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060231b601f80303120d060232f94307090763060101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f51506010f060231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f360700,501) else (0x35ad018104113105010801030210020201f807050c013006012d35a4060807042f070101f831d8040410183e322209012e318a37401633060235aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b0721060234a5060667171c06022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a02041d07012f8a02b81103356706022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f120601338c42061f38050202bc32f301830810200602339640191602081f07022d33a50601f9060813070301ff0e0a091d050201ff0e0a0c1a050231b8220e270307050207222f0b032d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e050333cd01831809040301e332cf018078180e0217080234a50185180a1605023485018006731e0c14070232f102047837050335a3070f0918080a370800,547))) else (if page<42 then (0x18732cf01f803065b32cf7a027c071107045a34c9070f020e0220080131b80180080633050201e332cf01807b04080713080235aa20204811050301f807050c040335802d0183030501fb04080911050201f9020421040334a240480f12050318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073005020199070f030401990707080120060233ef070f10040301e332cf7a027c07110e110902019d07030c12050301ff03110d0f05022e348401800870100612010e110b0132a4200180410f0f050c08010230fd02cc060857193f080201b632cf018601084048070415090b015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c2705050710690b013801c705132005050717620a0140010308200202041c02021010600301348d402056040201f82fa102b007051c4d070233a538020332fc5110030332fc5a0706540501029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad020183030335aa1030481131370700,538) else (if page<43 then (0x5b30fd02c92071171b030801023b0200338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050132ca02022013050101b4019e31d00818395f080709013381067a030232fb40710302019d309101c0490710055b080231e03709180851063a080001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e30030108200202021e20030101ff0c1014140501329b0e67030202f033105704024040020238080201018002060301040101019d31de7a3f013906002c01b531f501970840190741090131bf0450280a3e060101f80703020c050231d9780d030301f807060b300501018732cf01f80711050434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050201f807061b040235a3010608040435a307030507120602339e3111710e050301f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0404018831bd1b02ce2c083818080702100c0234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f100220380800,490) else (0x1fe0111150219060101ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e0101820501018001015a32910410400501380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101e230ff02ce030503090e0a0f1130011e0322100101fc0303011d050201fc03030618050201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc031113041906012eef028b018523183f05070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030135d52020460b062f070101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c0311110b01020909090101fe011110031a0607016a02140504013c01023e0204030101fe0102071820060204872d31b6043d25060301fe011110031d033b0800,526)))) else (if page<47 then (if page<45 then (0x2a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040230f301f92620040501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae1810085005015d01c0011a24070a0b1b09025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c3f28080a0a021f031d0a071111070802019d31d1180e200a07091809031f05020a0f070a110e0901470c01061220112a460601019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012ed44302b348282021070133d0110d0317071a02033b0a0233c93f1113043906020110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c20030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060132e15201f70811102f48080335aa08384b15050301fe0109080d061d070106080a09061a3e0700,592) else (if page<46 then (0x1ff0408030401ff0903150f050234e04b027c071e0e0c08012d32ab335301ff0513095710250b0c0133d85101930418050233cd7c070304019e32a929061f050333ef070f10040333d101970204018732cf01ff1107071107022f8502b301800e32050334a506780e040434a70183071a040301ff0503190f050203d930d90180030531a831080199040301f90611110e08060134b21001800303104828101807060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a03014302a403043811060204111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f410704650701030108151b071a070201c03f03020405030c0c091b07050401fd0f3005020218070201c03f030e04032d3001c00f050427070502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a150259400900,501) else (0x33d90f0810493f06015b34b60864023e060103105f04040202023c030102060202040438030135d806185f0937060131d240330233050135ab027b030334a50477030333d018061a0a36060335b2050c101d031d0713100a02020e0202040c0202080802022d33e0450183030506022d35aa0302033006012f33ff018a7503010d2b080135d80677200402021e0202041c0202081802021010020201ff03020c0720060134b2101769040201b630a102db180f3039070201b630a102db2750191f070101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a1a05012e33fb081006591106100902018732cf01ff11040434d00f02070719060130850386202048050234cc0c0c0c040235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101fb0411030301ff05030911050201a00f02070a050234b3010601e332cf018602770f120116090103880c11030d050201a0070a07070613070135af018912030301ff1804140c410600,510))) else (if page<49 then (if page<48 then (0x180103080802022d328402a7080642570703180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c0411050131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a937290707092749080101b534a504770402028f33c90e030301e333cf086f040235b205135f040203060a09372840410800,364) else (0x808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070134c3381d0a0831060132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a0701338440370303403106022805015c34af0a40390622070101f0080703040602060103021c07013393014039090f060133964045030201e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800103200103100404030110100202100e02470400,421)) else (if page<50 then (0x180010103d931e101870302019d31d9503f04025b01b333c6030434aa50221d040235d301032d35a8020331e17710030235db01032d35b0020334dd0182020334bd02730303368237020308010301e33398360108050201e333d70186030333f60f020333cf06027e040435aa010533d50277030532fd284f0708050333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030134a220018018040130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce020433e7671f030335bf010434e801045b34e60204348e010433cf0197070110050101f801061111050201f80712060a050220010308020e03013680361c0d040120010308040c03011b02cc02018c04031b02d1018903031b03cc020c200502081802021b02d1019903031b03cc021c040310100202100808490400,372) else (0x2001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201f1030c15080403050c300a022d34a30f05100f03011909035b33c7030c090c0606030c1124400d0131a75501f003090806035501f00309040502c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d1030218038666030230b71b02ea105705022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e0302339d010e0c15073e070331fa01e70642143d024c080001800101181b02d1018d22050120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b0400,544))))))) else (if page<76 then (if page<63 then (if page<57 then (if page<54 then (if page<52 then (0x1e0100e0105047807016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b09350340080102ab040a1401063e070202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030120010310010304400202083840030101e0100b04033e3b070101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070120010304020e03015b34e60407090501200103040808030131d501e0100f410116200802600103041c020210100202700103100c040301018060031c030609024d0900,445) else (if page<53 then (0x804020a040333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030333cd025b0303020457030331d501e0100f41170603100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd01804e0400,330) else (0x1e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f302018003010187328101e007090b0441340901038d04030c15050104030b010312060101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a3103e060701359c01022d34f102022f33d4019d0302349901850202349e01042f33f1027e04022f319702b10e02070702070f43300c02329401e01f0908032d013f0a0a0235c601035b34ed020303a6010403a30104039e0104039b0104039701040393010418040262180402540800,380))) else (if page<55 then (0x31d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec501800301038131aa184f0633060132e102c910780402308902ea7112040202d231d96d030402d331f80f3e0a0821070101e202a731c149070612041d09012d5b34a22068040b12080101f807030e10050101ff03050907090601442eab01eb01d0100f10030609012f2ec1047c040232f3710b071d0458070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d10410401411f02022eef02b33d43081722070106022003011c0101411f0f130401080103021010030118074137040201ff05010b0d0a06011808570300,429) else (if page<56 then (0x30fc02d31868040233950161030201e333ed01035e050235c109373118050134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e3249040301ff0302040810060135a90f314908050333de09680602060a070135ca67070108090601045a1c030435ca6e080402046007000180010104041803010210020208081003016020025f040001fe0105040810060101fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e1003016020020234cc010301f931e1280305090b0703041c0403011c03eb0202018001032001032eea03e7051902025d070035af7c06030301fc03030e105c06002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e05012eef02ea40103605017c04020202022003011801013282042502861a17490815090135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d349901805a0400,408) else (0x5b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e001270404300702018601ff06030f29060203110b0903050c2408024101e001020b110908080401e31c0903050f210702030319090305141c40090131e901e028030602b00e1109040430070302b00e011009040b29013f0a010201fd050705020529023e0a0102ad0c130903080c24080231e901e01f0908012f070302b00e011009020d070401e01f090b042903070231e901e0280831023d070101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f0702080907064002083108011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e9202810019719201b040e0a020e1118111f0806070202b150070a030c052b08011f0302043807030e2809010711070c050711181909021f050c03071f0908010e0a1818080231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f0803011e0a0737080a0702011e05020b150a10050a0901270d0134c20103135a26030118039a4d021d050135ab0d12090803111c241c600b00,611)))) else (if page<60 then (if page<58 then (0x339e427d06040135e601022d35bd02022d35bb020234dd018d020234bd01042f34bb027e04022f34b0082063050231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012201bd2302040811142a090101b534a5047720050102021c030135ab027b080402020602020404180301280102020e0202040c0202080810030108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040101e01f030204087007011802e702316c050133ef011069600500,344) else (if page<59 then (0x34b720203108050234b1092057040334b109710602066a070033d108018703010180010101e32b33a408285f0601019d31d93003032e01e033ac28203f060132fa2b4f030232a91d1210040108020e03010804020202020c030133cf050182030232fa2b57030201e32b33d44f0403080802020394070108040110040202020204030133d70277030333a74f0f030201e333cf0187030334ab0186020435aa070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102080802020602020131a101fc01021804021e410f0901670d0001e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e640700,402) else (0x2d35ab027b10050102020c030135ab027b030332ad18039a4b080502020602020404087104005b34df020234b301025b34b1020201e30103018833d7018003015b34aa020301e333ce1079040134b1094039040135ba60020201e333de40192005013197402a1e021601a8180702021507090f0b1611015b34ba71030235a920020432eb0e122049050235c14031080401018934b17e030233d70a0272040233ce104037040231ff01d808100305074101150a0233cf0878030301b732eb40030434ce0f314906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04006b01002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231e82020030331d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd0203018934b102032d358b0204018934af0204018833d502018004023591010435b110400303359301055d34b8202039050234a9087803035d31f102be09403108066a0900,426))) else (if page<61 then (0x358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e333e60701035e060130fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090134a60a031817090c34080135bf01032d34ba0203018934af0940040235c12020310401018931ba37383801c00f1917090810280d0133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f1026104010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f6204028040135ad027b10710500,459) else (if page<62 then (0x3970102039304020101c020100f040201c02018030301c030020401e01008070301860600018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e030235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04022b03033e110801018119d60205018319d504027c0406017c01030202027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050103852d133f040102ff330d103505011b02da20401705011b01b201bf110f0a100f0a0d7a0b00018001011c03c9020232e1038b3e030232e1018a01c00f580810070233eb01c0601504035c34ee50060a050235b90a102f09070e0307080a0102020479040035b00180780300,481) else (0x5b32af01b707231707070301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca04180704021a1a080502d7021e0218050211080230891b1b02b6120709040b380a032eea1b516a018f10303008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f090810060401c00f120f0f050301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f38070504180805090902580801d8080305080304082c0d0c030f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a020b0c2f0703041d040101870a0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d0226040101c0300807040201c038060121050102cb26190908101a070102b41c4417040101c1071110380706023f050507110613070101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c010702d81a0f110805052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b0401860300,508))))) else (if page<69 then (if page<66 then (if page<64 then (0x2b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f019907110406019907070a100f11300802010e0a0f08071907035b34a1030903150c07050a0a280c027501af020f31050401c0032e03045001af110709170a0e08030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a06042d32fb020732a101c00206018801b60207019f0a30030502890107019d30a902087901c02e020807060301f10703042105020804030d090204251c09020a350505070709011709020f0402b70a040305072c150a022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c00137030401cf0108019f1802201807110101870900,471) else (if page<65 then (0x141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0201b70a3e030302d1121e030402b7071107110504510291100f300503018d0401cb0424050331d0281703071e060301af121f03041802170304281703070717060302ac2237030402d9082010040402e120070305308a01c02804030907070302ca20410304100f39030402ca46030711050412200706040308019f102024050402ca49020501d70a1a04040302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a0906330503038902081a040305070201ac1029081705030a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af181910040422070818090f060332fa29080a0e10080703200b0507030503070801019f1031030501c020020501af18191004041c140c0309040f070302d90830070805030c140c10030903050509010401870200,489) else (0x711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f030f080107070a1f121e0603210707050b05030185019f07183a0504019f2237030401b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d191f090202aa0e3a080403029e18290e011e0602081c0c030430bf02b1090e19020420080332a101c02718040301b709310e040301c0013703042f8502d911181905045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030401913f0a03050707310307050504060e030407090f1907090f070201c31a020501bd0a160a180503019f1038030401af1120070a050301c0200717010e0602028809100f1905041c080c11130503019f1034100c0a01870700,506))) else (if page<67 then (0x19f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c0010633c907210f0405100801061205041e01a20137040502b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd3102050f3003070e050402b30141030502c901061001b038030501e901061001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e050401c2272103052101fd020903130220051701060c0201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a070703029d08081512020902010301210c0201b718260a051c0f01870800,403) else (if page<68 then (0x1c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e0103060220030102ba0503071e230602080d100f2005030117020807081807032d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b73304020906031f0c0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c050302af2d11010907060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f010417011807010c10030503042c070232f002070509110703130a13160c0101c020020501d7091e010513060101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602019f180c142805021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e05032d32fb020632a101c038030402c9070829040432a101df19030401c031020502d9210205073012030501cd01db02060e10019f3b070707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f07180436071201870900,475) else (0x1c001060f050418201f060401c030020501e0100f03042c0b05030c05040c141c030903030204090131bc02e707072919100708034918060e03050101a7013711031c060202c9102f09070f0602318e0d1a0a0e0a0e0703018d0401bc04120a04100b070a0201980401a403101904060207090f03040201881000018419d40201018419d3020101e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d06012d34a10714041404113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060201b531d101ff1818050401f709190f0818060232ae01c3020631f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07025001a807210f05044f01b0220e12050301b728080a040302b1070831040402b8081021090e060231a402a50106050c38070301a80705020a020e28080302bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c110304030c0c092004080703070402a5030701c107073b04042d32f901df03050a0e0208071207072201870a00,504)))) else (if page<72 then (if page<70 then (0x182703020c07050418090101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908032f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6290605019801a60a0e020807111809033602c9020601bf1001b0102f050402e707070a070917090f090402b401071001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c9102f030501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f0702308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a010401ab020208291b0703019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f040319071005020503050401880a00,573) else (if page<71 then (0x20200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c0301083802022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705014001032004020202020401890400328101d10f100405040309040305070702328101e01009020441070102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503018801aa070f1226060302920f0807190503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f291207072106012d32d901e007090b0422080201a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a08060906020830030213050402b13f030e0703061801880900,435) else (0x2e002080b040202f7010402f2010402ef010402ea010402e7010402e30c02220401030c18090318060201e130f602b0080711060202b1070831090e060202bb37020402e3070908040202be1e020407240c030402bd01070289100807040401fc031503090f041908030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c0806032d31f202b8030e2a0707071f0a0102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b118271107091608010711200a0e050302c9100f190710060202bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c9270304080403210318060301e130be02e80f020f06037901e702080e180602029107090f191006030e2908030213090f080202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b000201f72f8502d32f0502080840030108023e03010804020202023c01890400,485))) else (if page<74 then (if page<73 then (0x2b0300c030905020402a7040109170b05140702180c0101e10311103c050301bb0c020501c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b020401bb0c1424040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401db21020501e01c03030608060101c020010f010e05070101c020100f040301cf1810080302018c0700019d32c6020132b0010101fc020170040131aa01031f4e02014001010207150604030105041802011d3308013001010401fb040a0a0c242c08012601012401012201015a31a4081f5601a8010d01090403090f0b06010e08161401019f1e2a030301bd032718040202140201019f1c44030232ad01bb0b1524050201bb0520030332ad01bb0b1a1f12060110010101be41020301dd0a020401e0071803030a38071107060e070102bc230817070d060101e01f090b0401019f1041030301c719100f040234c12a0711020c06025b59338d07113006030109072a040607071a210e090708080201cf0828080706060104010102018b020031a502a50e02023330070102a6070315021902082d090102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24018a0a00,489) else (0x30cf02c60e2003100602019f1e202204030183019f0d1e1321060401c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e0110b0309060201e0100c03030638070102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5300c030918018c0700,398)) else (if page<75 then (0x328302ec12020705060101bb14111f09050201b718111f0503019107003698010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050102a70c103003020c030d090101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe01091b040240010320010302040c030120080202040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b018e0800,425) else (0x19d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c030132c503020c102f06022fd81b4f01fd020903090c20130b02400103019d31f62a0303100103019d32970908040233c90718180404018901b532fa11090f19070331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f85038a0203202002022001031010020202a40f05042c0f09031009012f8502e3100305071910080201c03f0505080f0f070140010320020e0301030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f3003022306021018020230bc02be12030732fa0a0806020f2007032f8502f3270810050201fb04030d040240010320010301c0201908040202060202019f3030030304010301ae0201db120f0104070202ed060a0303050202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e03130501910900,448)))))) else (if page<89 then (if page<82 then (if page<79 then (if page<77 then (0x3c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330102001910400,394) else (if page<78 then (0x2ae37041404030402a4021e1d05050e08090201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308101003012020020233b501032018080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a0106110a060111052b08010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020601950400,400) else (0x33e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030102b003040729050220010308010333ef010401b53393020402af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232812001c7110719060301a701c10611072011070332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020202a8021e1d0a0e030808016f01f8070701190f080918070b01400103200206030131d902cd041844050201bb061f011e0502018b0201c03d07040602110902400103200404030131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d7101811072901980700,442))) else (if page<80 then (0x240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050101e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c050301a907070a0e4106011808020233d001045b33ce1f030302b70718030333ce0916030334bf07014001990500,399) else (if page<81 then (0x208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02030102cf031d031b01019f070001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c06010303220311050202b41c0308092706014001020420020101f90309020c0c04290802100102030c0918031d0310080102c3101904060e060202a4301d0309070601202004030160019c03211d041b070260019c0328280d060201bb06200304018101c11d03160503070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020440019b0300,445) else (0x1b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c0305020b0109180f03060803018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e200505071007014e01fd3f05130502018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c0301400818019f0400,433)))) else (if page<85 then (if page<83 then (0x80602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102bc09040330050120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102bf010302b445020202c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002ad030c030402ad080403180425070102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090101c0012f0107070602010e09181908060301c0310701060501a40700,406) else (if page<84 then (0x34b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb0708171120080102a80c0c030302bc080403211b060101ff06023018050133b301024001020810020102b007070a070702200f090101990721030302b0010632ab01f807071a21060202b106050231050302b70819030402b7071109170a0602020e0201291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007090805015001a8070a083706022e308d02c91f04032e32cc1804020b06030f0c180419050201f81206091711060231c401b60a1f120707070101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e02023801030808020238060201a70400,399) else (0x1ff030618230502041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f803042106020191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331f302b0070718050331d101f807110e022f070131d101f80721012e060102b007071107042d07012e30c1028a0228050234e301032d34b8020333e0010310202001a90400,428))) else (if page<87 then (if page<86 then (0x1f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e080206080a0f0820060101f00f03061b0502030309090c0c03070232b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c09070c0805030c091305030c110701030c0903090c140c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f030618230601100103042002020818200301400102301001ad0300,433) else (0x1fb04030e27050201ff05011b1d05020204110d0403020418061a050232ab01ff070a07050401ff11010609050301e404180504050302b7070a070702170a0801083802023e0208030101fe0105011b05030501050c070320070201fe01061c021d060201fe01051c0719060201fe0105012a1107070101c40408090c200507014001030204020232a701fd02060635010408014c0401fb030b0a2d030801400102080201b7030003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca300709040102060801b1040001f00f03020438060101f1060805053701b00700,419)) else (if page<88 then (0x1fc0201212005015101f90802160a06080f090101f9060a1719050201ce02110e02170707014f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a07100602042501f8030601e1010601c1010601a90702055b31cf01f80106110e0703019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021811060202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b110701328801c206030513200601b8090006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b107210f1201b70700,497) else (0x1ff04081014050201ff0c1c080c050101ff081c0c0801c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e0709050201ff040d0b0520060101fc030c0c0a1f060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850390020102024003010401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d32070101f903031e2305016d01fc03212001ba0600,458))))) else (if page<95 then (if page<92 then (if page<90 then (0x100802021e01030e02080301100404030110100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c1401c10700,354) else (if page<91 then (0x20010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b70718030333e8070110040120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100801c70400,335) else (0x2b0010502a504031110050133ca1e020302a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120010304020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f00f050401180201cd0800,332))) else (if page<93 then (0x31cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f806011110050133cc1c04070401040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080202040402010201d50200,358) else (if page<94 then (0x206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020202b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de0700,316) else (0x1ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e01ed0400,296)))) else (if page<98 then (if page<96 then (0x1cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee029b0200,278) else (if page<97 then (0x1a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d002c50200,280) else (0x197010101940101018f038d020001a8010101a40101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a802e90200,280))) else (if page<100 then (if page<99 then (0x7301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c038d0200,267) else (0x4401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017803b10200,219)) else (if page<101 then (0x2501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014703dd0200,216) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902002b2ff10200152df702001804e702003504ca02002f01012701012301011b048102003101012d01012903ff0200,230)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6515 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6515, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨6515,0x36479d0070836015008b04081e40d0058,38,0x69e8e31121a5e4c61a195d1032643023698d2319e10847a20f4314724884912122032d45ef8cb90f7912aa58f05d509df1e8e3dd05dd8f6d17742dac9ec921732d86530ca68d9a⟩,
⟨6515,0x1b23ce8036015008b04081e40d0058,18,0x18707fe184e3918cb9900006665f94cb9196c12aa58f05d50b6b13be3d1c9ec9217⟩,
⟨6515,0xd91e7401b00a804582040f2058,11,0x2064755087b32e6488491212201f4040006cd0ed7⟩,
⟨6516,0x6c8f4da0e006401e40d2060,8,0x186631b4caf8dfa1c906578cad0ed7⟩,
⟨6516,0xd91e7401b008b04081e40d2058,58,0x13d02f70d2e19608b792150afa6280c5c9895314a10cc69e98cf31a06338210945b1e883d0c51c99741d6e3aec90412222f625ef8cb90f7912aa3d184ef95a91e8e38f45d50ef5176265a8caf195a1f4040007ba0bbb2c423db45dd0b6b32d858f09ec9217329865346cd1973⟩,
⟨6517,0xcbb08843c01ce0d406602200ff07e83c41d00e106c032017c0a9050026412008b03000c003e01d,19,0x30cccaf849e2f205c64718145b1a7a09e817b916f1f404000b1e12221c7a4f6490b8421⟩,
⟨2617,0xd91e7401c20d804582040f2058,66,0x13e82d219723078bad0f6b2f203c44a8a15121de465d434b8658242a15f4c86188d32706280c5c989531dc629421998d2319e6340c6704211e883d0c51c833324105ec4bdf19721ef225545d50f4613be56a47a38ef5176265a8caf195a1f4040007ba0bbb2c423db45dd0b6b32d858f09ec9217329865346cd1973⟩,
⟨2617,0x36460f804582040f2058,54,0xb7996d92e58329067495672afc55f46800cb91a7a126824c890d18663c24779195f084237e87010e481b3c28e4cba19731b346530ca68d9b2410488891419721ef225545d50ef5176265a8caf195a1f4040007ba0bbb2c423db45dd0b6b32d858f09ec9217⟩,
⟨3482,0x6f5f5edac8d3766881fe0fd07903c41d00d006682f81700b704c822c0ac05402480dc03e011,20,0x1a001268b13043e2b8c19706a5938d2ace516cb1e13d9242e6578cad0fa020004888ca616d0⟩,
⟨3482,0x6f5f5edac8d3766881fe0fd07903c41d00cd05f02e016e09904581580a804901b80c003e011,12,0x1a000920b5f8d3d1b341dc0cad0fa020005ec41690333⟩,
⟨3482,0x37afaf6d6469bb3440ff07e83c81e20e805f02e016e09904581580a804901b80c003e011,16,0x4081403c823d0466126465c8d9a05a40ccc3b8195a1f404000bd8994c⟩,
⟨3482,0x1b23ce803801b00c804582040f2059,55,0x3d088d7040c0842366834b8ef21f2620642be8c4c061c31242e48c3332be39287010e481c8c4884912122006664888bf299721ef225547a309df2b523d1c71e8baa1dea2ec4cb5195e32b43e808000f74177658847b68bba16d665b0b1e13d9242e36ccca6194d⟩,
⟨3483,0x37af9d004f026012008b02d80f806e019,14,0x31c039d041a081429080020d2e05dc3b817be2fa41084ca6194d⟩,
⟨6515,0x37560e104f822c102079,13,0x18d231523d1090f121c1ef256a47a38f7417762dac9ec9217⟩,
⟨6516,0x6f5f3a00c804f026012008b03c816407c037,6,0x6cd85d60afa3e80800194d⟩,
⟨1182,0x6c8f2ec2210f0073835019807f83f41c20d806402f8152099048022c0e006001b80c003e01d,25,0x49e087c3078bad17191e225c1ca8a15121de465d4bd8997232d83bd4cb5195e32b43e808000421272e58f09ec9217⟩,
⟨1182,0xd91e7401b00c804582040f2059,59,0x3570624995f267e4dac61a195c22c445a83ff0f7c093c1960c8618a0317261e8c4a98ee31a4633cc6818ce1e884e5ccba069732e611b42108f431b344000904196a32e43de4588095517623d184ef95a91e8e38f45d50f74177658847b68bba16d665b0b1e13d9242e36ccca6194d⟩,
⟨3482,0x6eaf3440e106c034013208b04081e403e011,31,0x810680a51bdc379c71c8e380cb06430c5018d2319e3d109cb92080ee05f2cbe919721ef22c405d509df1e8e58847b68bba16d658f09ec9217⟩,
⟨3482,0xd91e7401c20d8064822c102079,41,0x657282813e832e026604f00b402be8d9a0d2e1084cb996941e860ccc90407702c78488855017be32e43de47a3196c13be3d1c71e8baa1dea2ec45b593d9242e65a8caf195a1f404000ca6194d⟩,
⟨6516,0xdebe7401c00d804c0240116079030016407c037,13,0xd9b0d86175c2c5057d16d64f6490b995e32b43e80800194d⟩,
⟨1182,0x6c8f3a00d804582040f2059,59,0xcec1e0037f1a0032e4b48968f1a7a55f032e1921271a62e47a10697273e46e47c999741de429342098c271c0439207230d9a18fe1278ca6877024445ec4cb90f79162025544ef95a91e8e38f45d50ef5176265a8caf195a1f4040007ba0bbb2c423db45dd0b6b32d858f09ec9217⟩,
⟨3111,0x1b23d6484001fe0fd07903c41d00e106c032417c0b805b82a4116037,26,0x9908a58267852c0ab3176a29385d8890f98bc328050509cb99203242647cc92157d28b655f0b4a12222c4258f09ec9217⟩,
⟨3482,0x3647a9d08003fc1fa0f207883a01c20c80458144092011,13,0xca42d9655a065d157c093234f490412222c4258f09ec9217⟩,
⟨3906,0xd4e84001fe0f1074038411604e,8,0x19e85b7cb6e16d61a0248249139222⟩,
⟨3482,0x1b23d4e84001fe0fd07903c41d00e1064028413c0900458124060018,16,0x47a36681e382f407da4e5c3b8194e245658f09ec92172f6265c8cb60f42⟩,
⟨4639,0x22009e04e022c0a004f02680c0022008,7,0x197034a837f049008d49158770⟩,
⟨1182,0x1b2307c022c102079,84,0x263213e82a184bb09fa182c35c86950cee65301fa8421243e3dec17b921b231e32e8c5018b930f46254b618d3d31a6633cc68145b1e8836687a10c580b9230d06138ef2126065cc7a1979332be3918cae995c2a42127851c8f6d1ee83bd471e95a913be2ee85dd8f4617622ea87a3895515e62c407bc922124484880915877016d658f09ec921732bc65687d01000244448a0cb517b12f965f48cb9196c⟩,
⟨2352,0x1600a0022c10007902f016c0a004d02480c003e01d,10,0x3880c591c98277c33b865f0ee02dac9ec9217⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨2617,0x6d4364610007f83f41e20e1048022c1000790340124038010,29,0xc59151a393074715a91d045154a1598d23278628c7ca942c24360fd41fb9000329c48ac9110aa016d66180cb9196c2c4258f09ec9217⟩,
⟨2352,0x1600a0022c10007902d814009e04d02480c003e01d,2,0x49806b9⟩,
⟨2352,0x3647a9d08003fc1fa0f1070834417008b04001e4060010,49,0x18a5319c4a04a2c145024381a544980b190dae19c851c9621241248ac3b8163c24445ff0c1e197232d834f468096d619745b0c76b0f091e2c5e40caf8eaa14da30d0b4a1521329a65302109315244048849120aa016d64f6490b8ed7⟩,
⟨3482,0x1b2307e022c10007903901a0092030,18,0x58b0e4c15341b5c62c8f1e15e42dcc7b6877015402dac9ec92172ff86180cb9196c⟩,
⟨638,0xd91ea742000ff07883841a208b04001e4060010,31,0x9f817a0e3d29e04e984980a391b3430d07551521329a6530210922124484880b1e13d9242e6034cb9196c2d284c5476b0f091e2c5e40caf8ed7⟩,
⟨2352,0x88022c0a004f02680c0022008,6,0x1020700f208f411a8770⟩,
⟨2617,0xd91ea742000ff07c03c41d00e1068822c0f2030,50,0x94094500d2e0f0058c833b0dae0dfc33918a50cac45c0ca69397274c2064916056e18680b4016902f7126011b013f0cba1a024000910922424400ccc90487702c7848889140aa016d64f6490b97b12ff865c8cb6049e1a7a5a50b6b16c3⟩,
⟨3482,0x34dc10007f838417008b026804401e00d,15,0x4f28a281442001c0814001065c00f20dfcb1e13d9242e4888ca6922c⟩,
⟨3482,0x1b23d4e04001fe0f807083381980c8048022c0a0030,38,0x32e13ca00ee5140a2100000d2e081c1240c8d1b3453c011e823610320b482360421329865349160c3332b84884912122006661dc0b1e13d9242e65687d0100024445ec4cb9196c⟩,
⟨638,0x364610007f83e01e20e1068822c0f2030,25,0xc340ffc0b48779046c12605e4051c827e19743404caf8d9a20000cccbd8997232d812787810d3d2d285b58b619315⟩,
⟨1132,0x33c0ff070828013e08b,7,0x4a04a281442241258f09ec9217⟩,
⟨2617,0x37ae0ff070836019008b03901c007c02e01600a0022009,32,0x3fc0008172009e0d2e11b0c52865622e03078ca69397274c225440c922c0adc30d016802d205ee4884912122006663e80800163c27b2485c91117cb⟩,
⟨3482,0x1ac9cd104781e20d8050026411604f01f007c038011,20,0x852150c708931931a461e8c4a98a33142643432c133d0cb44e98904141a0cb858f09ec9217⟩,
⟨3601,0xdebeb273440f1070836019008b03c813c07c01f00e0044010007,16,0x42008482eb02840afa3668a0a065c0ee03e80800163c27b2485cbdf17d2⟩,
⟨3601,0x6f5f5920f107083601a208b04001e409e04d01f007c022008,28,0x7641ae4641022414da30d0a90994d1c22000803c837f04600f00910922424401dc05500b6b27b2485cbd898201a7a5a50b6b0ed7⟩,
⟨3907,0x5f010007d03c816c09a03b,2,0x5640ccb⟩,
⟨4639,0x4001fe0e105e02e013e08b,10,0xc6918a928b011b0a21121c2c784f6490b9222⟩,
⟨6515,0xd91e7fc16c08b04001e409202e,9,0xa001c982314ad4922116d64f6490b8ed7⟩,
⟨6516,0x8e016c09a03c01d808003a011,4,0x6b2183c33b837f⟩,
⟨6515,0xd91e7442000ff070832011608003c813407802e01600a003c011,37,0x18d23146515490d94140cb865d0cb98695243e58847b68f43157a2334a780a6d186822a840c152124424890910122b0ee058f09110aa016d64f6490b97cb30da65c8cb60ed7⟩,
⟨6517,0xdd5e6883380e104582000f205b02680f0076011,9,0x121b0cb83db4cba0f430ee05f2cc369972⟩,
⟨6518,0xdd5e7402000ff070822c10007902d813407802e01600a003c011,33,0x63106b23db433b837f2c42191090f94f00fba233455e997524424890910077016d658f09ec921724445f2cc369972329a6280c5318d2315211b090e0697⟩,
⟨6519,0x34de0c804001e40b4038,3,0x29b461a0ed7⟩,
⟨2617,0x1b23d4e84001fe0f107083601a208b04001e407c03c01700b0050011,39,0xd2833b04ef06fe1910a78081932ee3548cbb18d2315211b090e069732e6384451c8f1619743404caf9221244848803b8163c24442a805b593d9242e5f2ccb9196c1e045a50b6b16c3⟩,
⟨3601,0x34dc10007f82e014008b03c816409201c,17,0x6572b6c4cf4ad4856e1c98172462c9000241058f09ec921724441970ca6922c⟩,
⟨590,0xd91892810007902c0124022008,6,0x72609df049c27f85b58ed7⟩,
⟨2617,0xd9184001fe0f107083601a208b04001e4062011,46,0xc4a9319268e629c9b4121f08d81a5c1220e11272e56a44ef856e1c98172462c824e329853c0ca682d2103248b0619995c147211f423d04722442489091003331f404000cb9196c1a7a5a504a189452c782dac9ec9217⟩,
⟨3601,0x668c2000ff07083601700b7050026411601e,9,0x1319268e624c9b4121f0d1c1a54800122b⟩,
⟨6515,0x37ae08b02f016c09a03e01e00dc03e01d,11,0x700214097613f4305867706661dc0be597d2⟩,
⟨3601,0xdeb84001fe0e106c024011607902d816409e04d02480f8078010,26,0xc691455314650682a603f532e61ae470895a913be15f01f68e4c1c7a172462c9000329c48acb1e13d9242e4888ca60421⟩,
⟨638,0x1b2308003fc1f00f10708344116079,44,0x3f400081d9819205942db05458e11190432e8680997718683aa8cae1521329a65302108a39128a250c13f122124484880b1e122815402dac9ec9217301a6080c30197232d8127869e96942dac5b0c98a8ed7⟩,
⟨2617,0xd91e9bc1fc0f80670320116079,35,0x3a4c6888b09160e2a684fc0a4713be393062c8d0d15125e4c680997718683aa8cae995c32bc65687d0100015402dac9ec921732d66180c3a1972093c3dd0cb60ed7⟩,
⟨898,0x3647a6e07f03e01e408b03c81c80b604f02680f806e011,28,0x11720d8c3cc8382116811e844a8e7011c4344458389eb148e2dac9ec921732bc65687d0100032d661d0cb9049e1a1a3dd0cb60ed7⟩,
⟨3601,0xcd105002200d805c028013208b040014009e04d01f00e0060011,9,0x6560ce40bdc36b89300ee02dac9ec9217⟩,
⟨3482,0x3757ac9d3703c41c20d805b828013208b04001e40b6050027813407c011,26,0x90a8697314a3668c4f997432ea225423e847a128638443b80aa016d65ec4be597d22ff865c8ca6922c2b5458f09ec9217⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨898,0x6c8f53a0fe07c03c41c20d104581e40b603e,38,0x2be85dc0e2033406cd0e581c9827544ef83821a1a488491212200ee04f6490b9228307865c824f0d3d1ee865b0210994c329a48b051c9694262a3404b6b0cba2d865e4078b195f⟩,
⟨3482,0x6b242c008003f81e40c205a028013c09a020,4,0xe2034386d18cd0⟩,
⟨898,0x3647a9d08003e01e20e1068822c0f203e,77,0x141a0c84197035d854309762c1c28406261d341f3c73807a009a6262444a847d08f4250c70893970adc175827a8d6114e428cc52395a913be393071e8d9a1ad835481c107702c786578cad0fa0200048889140aa016d64f6490b996b2f625f2cbf917fc30786180c3a1972093c34f47ba196c08426530ca6922c147209f8b4a13151a025b5865d16c32f203c58caf8ed7⟩,
⟨898,0x1b23d4e84001f00f10708344116079,37,0x56e22700b4017b89d50d2e24c04fc06b7128a0e0865d0d0120004884912122006662dacb1e13d9242e5ec4cb90d3d2d863dd0cb60421329865349160a3904fc5b58b4a1315⟩,
⟨638,0xd9184001f00f10708344116079,63,0x195c99e8a600cb825dc21d0551112a1a5c23e847a1f261ba4b108a9a148229144fc1397103256a44ef856e08a0393071e85c918b6316412702d218660e08210994c329a48b051c8f7404fc4c54b6b16941a7a48849121220066648203b80fa0200058f09110aa016d64f6490b97fc30c065c8cb6049e⟩,
⟨898,0x67402000d805b82a414009904580dc06201c,14,0x530065712ee4cf4a0d065a0cb84820911194d2b5458f09ec9217⟩,
⟨1361,0x4001b00b7050027c13208b,13,0x18952632629c9a39368242a3e4c80012222b5458f09ec9217⟩,
⟨898,0x6f5f4dc10006c02dc14009904580dc062011,17,0x43a0704225440c847d08f411c8910922424401dc05b593d9242e1a5c2a8922c⟩,
⟨2611,0xcd103601700a004c825811601c,7,0x625498c98a1267a153432e05ea⟩,
⟨2617,0x46011607903080dc032011,5,0x5dc08662dac9ec9217⟩,
⟨3482,0x6c8c11607903900dc052011,6,0x23b08782fca65c8cb60ed7⟩,
⟨3601,0x6c8f5380b604582000f2010,15,0x28002050e4c13aa56a4910922424403e808000b6b27b2485ccae0ed7⟩,
⟨6516,0x3647a9c08003c41c20d8068022c10007f03c80f806e010,51,0x22541c7860a0d2e23581a504bb0aa22c1c3748af707c815b86f70de7153413c82e48e391c70316c4fe8e670814291453087701f4040005500b6b27b2485cbe597fc30c061d0cb9196c1eea642cc46121008426530ca68425245865707088ed7⟩,
⟨6517,0xd9183f81f008003c8184092041,7,0x2dd05488c5915406180cb9196c⟩,
⟨6518,0x66882000be050026411601c,9,0x133d0cae19709041222274c58f09ec9217⟩,
⟨6520,0x668823009804581e4092014,10,0x13385c905a80ccc3b80aa016d64f6490b857d⟩,
⟨6521,0x6f5f757a6e0f007002000e106802f814009804581e40b001d,30,0xa2c035529e0017871c08190000379c169820f0604099c910922424400ccc3b8163c24442a805b593d9242e48a07a404ea0afa653491617be⟩,
⟨6522,0x34dc098045812006e010,10,0xbc8195f149610287d0100008426530ca6922c⟩,
⟨6521,0x6f5f4dc100070834017c09804581e403a010,50,0x8c80ed518622064cb1196c05a60bdccbc82670bb839304ea89df32f465e0bdf122124484880199877032c26578cad0fa020002a805b593d9242e6238c5c988b31a46234c85988c245c482491104213298109490404ea0afa65349160ed7⟩,
⟨6523,0x3539a6e08c03c8140098048822c0f2014,30,0x40c8f8b05a630cc133997806661dc07d0100024442a805b592281e9056a84ea922124484880b1e05dc1c98277c52593d9242e15f4ca6922c⟩,
⟨6521,0x69b82000e106802f813008b04001e403a010,59,0x39f07428a8617202e8cc2f18682f785ee4cbd86811e403db0b1094580bb856a872609d513be292ccaf8ed52f1c6590cb1196c32e465e4275122124484880b1e19691da66584caf195a1f4040007a40aa016d64f6490b98d2311a48b890492220842653021292080afa65349160ed7⟩,
⟨6524,0x32210005f028013a08b,13,0x134628b048c0a0d12082c784f6490b922231406228c69188d⟩,
⟨6525,0x3645a6e08003841a00be050026412208b04001e40b203e,76,0x1578211056403112fc261a076a97ce2f9a658827e8f6c32e4182ccb986971972485070b0dee1bce56a44ef8e191c7238e07260c5918aa30cccaf978e32c84890199877032d26584caf195a1f406294c44990b311819c832e197c329a48b05b59621257a150c98c87fe235c45889a3945831a462349140f48274c58f09ec9217312a622c9171209244448208000ed7⟩,
⟨1278,0x1b23d4e674043a0fc068032017c09904b822c10007901f00ec03a010,20,0xc1413f834b8b7a26d648506198e111f4040005b593d9242e62942a197d20ce23db4cb9196c⟩,
⟨1278,0x69b82000e106802f811608003c816407c010,54,0x6b70e191b463548bc8195f09fc19c444a882910581b5cbfe0f6d32e465b0cbe877015406224c46067216d6588495e93190ffc46b88b1134728b06348c4692281e904e98b1e13d9242e6254c4599790cb865f0917120924441084ca61208084a65349161000⟩,
⟨2938,0x1b23d3683f019008003c8160070029,8,0x151a3c78c300f6d32e421eccb60ed7⟩,
⟨3601,0x37afac707e02000f205802480e0052008,12,0x32c43b547b682a61e3c1e8854698602fca65844310ed7⟩,
⟨6525,0xd91082429008b04001f40f2068030816009203b0160074020008,19,0xb2c5640007023e0d644c7862a15d41a043b80aa00ce42dac9ec92171e3c5f18c3417a1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1278,0x34dc100070834017c08b04001e407c010,80,0xd2e13f431512141bdc379cad48e391c703930cbe831510521b5cbfd980a30d05f30c2f985d30b6616878f0b901ed838444310c3332be65905bd04fe0ffc150c8d702f72632458895e9621268e51609d319790ce41970cbe190b31a46254c52988c311a622cc44922e0666482090487702c7865a4cb0995e32b43e80800122215402dac9ec921724503d20210994c329a10949160ed7⟩,
⟨4628,0x1f808b04001c40d806802800f8070030,12,0x124a1b7c3b80b6b27b2485ccb4996132bc65687d01000⟩,
⟨418,0x369db22066022c10007d03c81c40d0065028013c09203b,22,0x1120bd5000460280d1185d30b629fc62a8ac717c265785500b6b27b2485c66b0cb932c865687d01000⟩,
⟨418,0xdeb69b81f80f0067033019008b04001e40a003e,42,0x62a8b9015c66170c34184f309c34806880e7c0344225446908af242833586198cb91a00657c7548ed532c83c785790ef632c465b07b6197232d26584caf195a1f4040007a40aa016d64f6490b8ed7⟩,
⟨4628,0x66882000c805f028011607d03c81740b204d,7,0x15f42eb1976199619e47d01000⟩,
⟨4628,0x1bd7cd104001e00c805f028011608003e81e40d004d,27,0x31647260c3313be657c51e19641cf83bd477c0cd516fe2e8c90a196132bc65687d0100030da2a3478f0aa016d64f6490b9860⟩,
⟨4628,0x1bd7cd104001e00cc06402f814008b04001f40f2068,22,0x4ef89e41c982e6462c8ef81866659065d0cb924282a34cad0fa020002a805b593d9242e618078f0ed7⟩,
⟨4797,0xd3685e01e00c804001e40d2038,11,0x2a446370c5b1866657c75b8ebc32bc65687a40ed7⟩,
⟨6521,0x37afb4ecd1040017c0a004582000f206802c012407c03b,18,0xcbb04c332f0264c27b8a7f151a1dc0caf195a1f4040005500b6b27b2485cbdf1860⟩,
⟨418,0x69b82000fc07803381980c805f028012208b04001e40a003e,55,0x4d1c4ab8a5322d44588c4715a913be46b89168f891c9815b862c85e132f22254a7808d2115e25a04890c3319723400caf8ed532c83bd8cb1196c1eda485095e986030a6068890412092c786584caf195a1f4040009110aa016d64f6490b92281e9065349160ed7⟩,
⟨4628,0xdebe9b82f010007e83c017c0a0048822c100079034016409203e,49,0x4c3132613dc62a889515343be0414882c1e4825a03f48957235c6234a9586d72288634cc6918cf0ce41a0cad489df28b065d87260e3d0adc31642e4922024121dc0caf195a1f4040009110aa016d6653491616212c784f6490b97fc⟩,
⟨6521,0x1a6e0a0040017c0bc050026412208b04001c407c038,20,0x12d046b836b91440ce41a0ca2c1976274c400091012090ee02dacb1e13d9242e4888ca6922c⟩,
⟨4628,0xdebe9b82f010007e83c01900be050024411608003c81a00b203e,23,0x39304ef85dc149615f4cbc8ef82f206590caf8c3324285ff07d0100015402dacca6922c2c4258f09ec9217⟩,
⟨4628,0x69b82f010007e83c01900be050024411608003c81a00b203e,39,0x1fa418c188d2fc26348bfc09df28b065e47260e3d0adc31642f08c3332be3b54bc719641dec6588cb6197224280ccccb0995e32b43e8080012221e902a805b596212c784f6490b8ed7⟩,
⟨2334,0x1baad3705e01e00bc050024411608003c81a00b0050,33,0x197b123c39444a38e4c13aa277ccaf8a131daa5e38cb20ef632c465b09109224244058f0cb0995e32b43e8080004f7151a2a805b593d9242e3c906cb8ed7⟩,
⟨3481,0x37579a2070832013009104581e40ea058,9,0x195f18663664cbc0fa0200013dcbdf1972⟩,
⟨4628,0xd3705e02000fd07803841900be050024411608003c81a00a003e,33,0x9d51418251c77a8ef832f2366436b97fc32e424787920af71b2e2a3490a1221244848803b8196132bc65687d0100015402dacca6922c2c4258f09ec9217⟩,
⟨1478,0x1a6e0bc84001e00c805f02f014009104582000f203e,34,0x72605c60bc227544ef8c330afa292ccaf99792f1c659077b196c2ff65ef0cb9185f30bc6180910922424406578cad0fa020003d205500b6b27b2485cca6922c⟩,
⟨418,0x1a6e080038417c08b04001e407c010,23,0x485095e85c62c420688984930f26224c5469e84fe1f404000b1e0aa016d64f6490b842132986534212922c⟩,
⟨1278,0x69b82f00f007083201780a004c024411608003c81a00b0050,9,0xd99123c2a345500b6b27b2485cca6922c⟩,
⟨1278,0x1a6e0bc03c01c20c805e026011608003c81a00a0010,14,0x4ef8e4c32f417702e484fe0afa4f6490b842132986534212922c⟩,
⟨1478,0x6b241e00bf04c822c100079,17,0xe4c2b523944adb0ef814ce6590b1e195e32b43e808000f4815402dac9ec9217⟩,
⟨3481,0x1bab07f02000f207102780f806e01f,6,0x57e06bb148a61d07ba1972⟩,
⟨3481,0x2f00fe04582000f2071034013c09a04901f00dc03e01d,27,0x5f1825d986f09ee2bf054d0a451ee665cc33b86b90c16287ccb60d990ee065a4cb0995e32b43e808000aa00ce42dac9ec9217⟩,
⟨3481,0xce8099c2f010007802fc14009904582000f2068027813409203e,31,0x65cc62a86bb14183dd0cb90ef51dec3be06cc867214661a5c52905512b6c56a44ef996132bc65687d0100024503d20ca68bcf16d658f09ec9217⟩,
⟨4628,0x1a6e0bc04001e00e106882fc140099048822c100079034014009203e,29,0x7101a183328c1e0a7f32e43bd448f0e5118b239306cc8cb91a004c3c988877032bc65687d01000154048b05e88b6b2c784f6490b85c6⟩,
⟨2334,0x34dc17807802fc140099048822c10007903401840a0049,22,0xadb0f7413aa2e385060ef5123c394462c922124484880cb0995e32b43e808000bd116d658f09ec9217⟩,
⟨418,0x34dc17808003f41e00e1064022c100079034014007c010,43,0x34006cc96d819725bd4b658e301c7238d871c0e4c123c642ca95988e3118622891712141866657c2e304fe24404820904995a1f40400091112281e901084ca6194d084a48b05e881a216d658f09ec9217⟩,
⟨1278,0xd646a6c1fc0f007083740f2068028813c092037,7,0x5b2c5208cb91dec30e861f195e⟩,
⟨1278,0x6b2353610007f03c01c20d805e02e01600ac050026412c09104702300f20680300144092037,21,0xa4132d854acb7b16f02db0340027f0e391c6c38e09a6990b312a6230c45988a311248b869e995e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨418,0xdd5ea704ce0f006402fc13208b03c81c00d0010,41,0x1a209fc391c9140a2014823d187a40b1914bc29484ef9220241048249110bd317922f445b595b62c784f6490b95a932c230ccc30197208426530ca6922c32b83bd4caf195a1f404000cb20ef8⟩,
⟨1278,0xdebec8b4dc10007c83d81b00bc05c02dc14009904b024411608003f80f806e01f,33,0x4bb1ac213bc6a38acc0bee18284c488950cc620a441609600ffc197c339120b14661dc05b5963c27b2485cca6922c2f965f48bfe178e32bc65687d01000⟩,
⟨1478,0x1bd7da76c8b4dc10007c83d81780b805b8280132096048822c10007f02480f806e01f,25,0x11ae0ca0206432f8311128e36e027f1221244848801998b6b2c784f6490b996132bc65687d01000329a48b0bf297fc⟩,
⟨418,0x6eaf538267078032017e09904581c00d0010,53,0x1171235c3ba09e288191c8e0c445d609550b8c3ce80d10f142f1c3bd47650ef8163229785290a6013be4884912122006662f4c5e48bd116d665a0cb0995e32b430cc7d010000d2e50fc7ba15b62c784f6490b95a92fca65c8210994c329a48b0cae0ed7⟩,
⟨418,0x3757a9c13383c01900bf04c822c0d0010,41,0x65f12ee1940c4711ae245a206418b0bb30344108453009df244248909100333241048245e98bc917a22dac6198fa020001a5ca1f994c329a48b0cae0f742b6c58f09ec92172b525f94bfe1972⟩,
⟨1478,0xdd5e6882000f605e02e016e0a004c825811607f03880f806e011,35,0x3b38adf8f7c1bf438087018f48325a61e88dd13c5245262843280a330cb023f8222848d17663944904163c13ca2dac9ec921732bc65687d010002ff865c82580ed7⟩,
⟨1635,0xdd5edfb4dc0fe07b03c81780b805b828013209604582000e003e01b80c003e011,39,0x3b00adf88191e9064b422692293148628444a8a330cb022d036586d20cbe1b5c9109224244048203b8163c13ca2dac9ec921732c26578cad0fa020006530ca6922c2fca5ff0cb90ed7⟩,
⟨898,0x1bd7d9169b82000f605e02dc14009904580dc062011,7,0x36e01c109602c784f6490b922c⟩,
⟨1635,0xdd5e9b84ce0f005f8264116011,65,0x14a08346f38dee1c7038e414002f722d46430c4c192f326028cc9d593c51e74391c7a30bac0cc61b481c10f091e285e38cb20eca1df017182580b1914bc294853009df06661dc05e98bc917a22daccb4196132bc65687d01000329a1a5c916143f1ee856d8b1e13d9242e56a4bd897cb2fa45ff0cb90ed7⟩,
⟨418,0x6eaf53826707802fc13208b,34,0xc5c9189311646b891688191d7621740d1040a0842102c3318a592b52277c91092242440482090492222c784f6490b995e32b43e80800194c329a48b0cae0ed7⟩,
⟨2334,0x19a2070836413208b,2,0x9e29229⟩,
⟨3481,0xd805802801320960488238118088,4,0x312a622c8b5113c⟩,
⟨792,0x37540fe05c028013209604581c406e010,40,0xd8a5fe07b997e12fca0c603ff11ae1b3219c8519891e1c8e3944199920824121dc09110b6b27b2485ccb499611daa6588caf195a08426530ca6922c32b810287d0100032be6590cb60ed7⟩,
⟨4465,0xdd503e01ec0bc05b828011608003f81d809203e01b80c405201f,20,0x13121aa444a8c57105220b04b00b6b2c784f6490b995e32b43e80800122c32b8657ccb2196c⟩,
⟨4465,0x1bd6dd503f81f00f605e02dc14008b03c812407c03c01b80a403e008,17,0x6d7055445c45228f781ee61dc04f28b6b27b2485ccb4996132bc65687d01000⟩,
⟨3883,0x1baa13384001fc0f607083601780b8050026412c08b04480f803e010,57,0xc5712c0182c15584bb2fca5f2c8b88de709f438e098c8f2b2790642cc69192d312a6238c46188d31164c549080e672b521dc0911163c2f1c3bd818c02f70ffc31f08d704213298658420509df32c46578cad0fa0200019c8519994d24586570caf996432d82dac9ec9217⟩,
⟨4628,0x6f5f645ac7ce803d81c00c105e02dc1400680308124082037014807c03a008,8,0xcd0314461f896012aa0aacc1e17e5⟩,
⟨6520,0x36440f607002f016e0a004581fc09203e01880a403e01d,26,0x2f8983613202b303058668112a314461f882910582580b1e195e32b43e80916195c32be65905d60e0320002dac9ec9217⟩,
⟨1700,0xdd5099c2000fe07b03601780b8050026412c08b04480f803e010,41,0x17f92fc41a9018899781ee648507018f2b0ce428ccad483332c7827945b593d9242e65a476a82f70ffc31f08d7042132986534916195c32c210284ef995f32c865b0cb1195e32b43e808000ed7⟩,
⟨1700,0x6ea84ce10007f03d81780b8050026412c08b04480f803e010,49,0x3e51a7a197c38a0bac2ff060e83608f732fc25f8cbf283111c06251c48f0db80d481ff88d715a906661dc05b5963c27b2485ccb499610bd43b54cb1042132986534916195c0814657ccb2196c1dec0c604ef995e32b43e808000ed7⟩,
⟨792,0x375426708003f81ec0bc05c028013209604580f803e010,30,0x9a5916028c43bccc4a92293116366489e06a4063010844ef920824124888b1e13d9242e6578cad0fa020006530ca6922c32b8657ccb2196c⟩,
⟨1086,0x1b2207f03d81b20bc05b828013208b01b807c03a011,29,0xf73175810f8330049b1866380c9db0947123c48a46dc0b6b2c784f6490b996932c26578cad0fa020006530ca6922c32b8657ccb204b0⟩,
⟨1632,0xdd5652033210007f03e41ec0d806082dc10c04101b808002200a,21,0x2fd089c2edc7798ebb0ffc5914b8e94ee13ca65a4cb0995e32b43e80cae195f32c865b0c979897⟩,
⟨1700,0x3755ac711806a01fc0f805d02e016e0b005702b014c08804001c408203e01b807402200a,29,0x14aa1d02460c8c78e8e10322a6817e8a4530b85f847b997f82ff8111475489e532d25e3876a996232b8657ccb2196c1e7a3b4ccb08ed7⟩,
⟨3883,0xdeb6ea81fc0f807b03a41780b7050022c0e003e01e00dc03e011,22,0x8b882d20ffc30cc77816aa06666588cae195f32c865b02580f3d1da6658477b195e32b43e808000ed7⟩,
⟨1700,0x6ea84601a807f03e01ec0bc05c02dc14c0a0045822010003e01b807c03a011,30,0x36b82aa08e40b843ff11891e5610fc77b06a42442489091003330ee048884f2996232bc65687d0100032b8657ccb2196c0ce42dac9ec9217⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨1700,0x1baa08003f81ec0bc05c02dc14c0a004c825811608801f00dc03e011,32,0x87e3de05e106a40cc062e8c4c189622d410f832803330ee02dacb1e13d9242e65a4cb0996232bc65687d0100032966530ca6922c32b8657ccb2196c⟩,
⟨3883,0x1baa07f03e011608101b807c03a011,13,0x43f1ef02f085b593d9242e65a4cb0996232bc65687d01000⟩,
⟨898,0x37afb2208003d81780b7050026411608001b807c03a011,9,0x65f07045ff05b593d9242e6570caf9964⟩,
⟨4465,0xdd503e01ec0bc05b828013208b04482000fe03e01b80c403e011,32,0x18ae30cc35489892372225440c896008fa11e82391221244848805b5963c27b2485c916195c32be6590cb60a451e7a3b4ccb0995e32b43e808000ed7⟩,
⟨898,0xdd504001fc0f807b02f016e0a004c822c11203e01b807c03a011,57,0x20d00041afc01a07a218aa2f8854d0a1e18f230cc8dc827a10325eb8c2e17cc05545fe4bfc17f72fec1b5c8b88a451ee60e087958f3d24424890910077013ca65a476999611daa6588caf195a1f404000ca6194d24586570caf996432d812c017b867216d64f6490b8ed7⟩,
⟨4465,0x21d0d403e41e40b805802a414c0a4,2,0xa3f151c⟩,
⟨502,0x369da6e133850413c08b03c01c806002900e8050022008,44,0x3ec0850606037c0004306c1a9079402681e8044a82680876221c155831104f40ccc3b809e532c26578cad0fa020006530ca684b00d0619c85b593d9242e5f18bfb983f2f5c5fe422517e12ff01a5c91609df⟩,
⟨1083,0x6df36441fc0fd07803901c40a004001fc0f907883a01b00d40648280116037018007c03a011,29,0x16552dec5d74b338e361c705d98b01163f2d283db072386ce17583dcc21f92240ee058f0cb4996132bc65687d010000cbe2dac9ec9217⟩,
⟨898,0x6ea84ce10007f03d81b00bc05c029814009e04c825811603e,65,0x17e508ee2f0c77b043b0cbe07d823916ad1ef81ff88b8990c31c064e0c6a993130f862f0c97992e325864acc9815ed267e4d109a584fa263219807a4038214660ccc3b8122216d658f09ec92171e2a5e3876a996232bc65687d0100032966530ca684b005ee1a9018c069724586570caf996432d856a44ef8ed7⟩,
⟨792,0x375426708003f81ec0bc05c029814009e04c825811603e,39,0x51fca560f7c1e6e62e4c3d0ef31dec6290c508e510cb0380c7a411ba087c247891483820d4812c018c0697329a48b0cae195f32c865b04ef95a9241058f09ec921732bc65687d01000⟩,
⟨898,0xd37099c1f20bf04c822c038011,40,0x2b7e1b48a8b14f312ee3df0c96987a23746290c50865014661960ca686632458400090407702ff865c818c143f2b6c2f445e48bd316d658f09ec921714c029645290a5e13be56a458c84b0⟩,
⟨1083,0x34de16007c836413208b03f812403e011,11,0x1c5024d86c0175839189e28db80ee02dac9ec9217⟩,
⟨1086,0x1a6f0b004001f20f605c02dc1520a6050026412c08b04481fc03e011,16,0x268845c4c5e1319296453b4a77043b186854788dc922232c85e40caf995c⟩,
⟨1616,0x44011604f02680c0022008,2,0x2500930⟩,
⟨1632,0xdd5e9bc4ce10007f03e41b00b805402801320960458070022008,42,0x3280d012ad85d6865d17662da05808c9119311e6664b8c95979827281b4847a022c08e42020ca68a3324480ccc3b812222c7827945b593d9242e277cbd897fc32e43d2078919642f20657ccae0ed7⟩,
⟨1700,0x1babd37899c2000fe07c83d81700a6050026412c08b044807c038011,10,0x61a043b2374198021f02f72b523dd0c1e1972⟩,
⟨898,0x13383e417e099045807c038011,35,0x53b8330116a08760b4861a11390d485e40cb2195f32b80e0819992221ee860f0cb90318287e56d85e88bc917a62dacb1e13d9242e298052c8a5214bc277cad48b19⟩,
⟨1083,0xa001fc0e204101f00e003a011,2,0x5d98445⟩,
⟨1632,0xdd5e9bc2000fe07c83d81e20e805c02dc14c0a004c825811608101b807c03a011,41,0x67d06980d28b4a037f09f43df065d1319087c58fcc3e189822d03ccc9e413c52f3039203690bac12aa40003b812222c783dd0be597fc307865c82580f480ce42dac9ec921732c85e40caf995c⟩,
⟨1086,0x6eaf4de10007f03e41ec0bc05c02dc14c0a004c825811607001b807c03a011,32,0x317845ac4bb843e0fba22a8466847d08f411c832f86601de83be0cb2195f32ba6570910922016d658f09ec92171ee85ff0c1e0abd087465c83b81224⟩,
⟨1632,0x1a6e04580e8062011,6,0x44a847d08f42dac9ec9217⟩,
⟨1700,0x6f5c11606e01f00dc06002f00f8074022008,8,0x4087c03b83ae045e0ef83b817b1⟩,
⟨162,0xdebe9b81e208b040814407402e00f8074022008,10,0x117820506fc000844a80a20ee04888bd88660⟩,
⟨162,0x6f5f4dc0f104581fc07c03700f8074022008,22,0x1020d00ee37b011786a4077c028812217b12fa46530ca6922c0cbe198021d07702ff82dac9ec9217⟩,
⟨162,0x99c1f20bf04c822c03e011,44,0x31784624a9011882a32206416882f701445e6036906600cc610f821d843a07044884912122006661dc091109e51ee85ff0cb90318287e56d85e88bc917a62dacb1e13d9242e298052c8a5214bc277cad48b19⟩,
⟨898,0xd37099c17e099045807c03a011,34,0xbc70f3a1e783d1832f843f0cc0198ccaf195a1f404000bfe00a2087465c818c143f2b6c2f445e48bd316d658f09ec921714c029645290a5e2b522c643b809df⟩,
⟨898,0x99c17e099045807c03a011,54,0x9a2147e263262f0c4c151812ee1f7445508cd08fa11e832f8ef81b34127879e179032c8657c789195c07042af421d843a244248909100770244427947ba17fc32e40c60a1f95b617a22f245e98b6b2c784f6490b8a6014b2294852f09df2b522c6491400a2⟩,
⟨1086,0xe806c03241600a90530280132096,5,0x189722d462ec8dc939d⟩,
⟨162,0x4ce0bf04c822c03e011,63,0x22a8466847d08f42af437489eb153465dc5170eaa087c54604040a67148e366824f0f3c32d65e40cb2195f1e246570a90994d14660e0891400a224424890910077024442794caf195a1f4040007ba17fc30c065c818c143f2b6c2f445e48bd316d658f09ec921714c029645290a5e13be56a458c8ed7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨898,0x4ce0f805f8264116011,54,0x4f588c732ee22a821f047d08f4546036b88080ce436687a30a331e7848a03b8122213ca5ff0cb90f122f203be0cb2195f32b8548434b9220244248902e30695014448ac7ba0318287e2964adb0bd117922f4c5b5963c27b2485c5300a5214bc56a44ef8b19⟩,
⟨1635,0x10007c83c81d00d805c02dc1600a90530280132096,6,0xa3f134431784c64a7694ee⟩,
⟨1700,0xdd5e9bc2000f907883a01b20d405e02c013208c04001fc040011,26,0x65216bf2ae03db465d0d011bbe331c6f38d0e0e241c5024d8e46186835709e293b6277636e0c1e197232c85e40caf995c⟩,
⟨1700,0xdd5e74734410007c83c41d00bc05c02dc14c0a004c825811608003f80f8070011,23,0x11c836b88180ce4198c51986a424101dc09110b6b27b2485cbfe19722f20657ccae152124404884912134e⟩,
⟨162,0x26705f8264116011,61,0x175a1d465d9813f960205ee64c43319168146664ac79993c52b7e5e6072306d2175825543520ef41e900e0877c179032c8657ccae995c0b8c548434a869701444884912122024561dc091109e51ee85ff0cb90318287e56d85e88bc917a62dacb1e13d9242e298052c8a5214bc277cad48b19⟩,
⟨639,0xdd5e9bc4ce1fc0fd06401fc0f907882a014009c0458204020008,25,0x27f329a3a8cca6175a07ea1084bb312102c0439183690bac12aa277c80012240ee02dacb1e13d9242e3dd0bfe1972⟩,
⟨898,0xdd5e9bc3f81900c404001fc0f407882f01500a004582240b403e01d807c03a014,16,0x2d2819f47be04bb2420182825f10000ee04888be599720ce42dac9ec9217⟩,
⟨898,0xd37e7444ce1fc0c806201e80f105f82a013208b044820003a014,53,0x22d1c8c34f44410c34242048b88d7842132981a541c104c31312231c455082910581b5c339033324104824915877024442794bfe1972063050fcadb0bd117922f4c5b5963c27b2485c5300a5914a429784ef95a91632028817b8818244048849120ed7⟩,
⟨898,0xd37e7444ce1fc0c806201e80f105f82a01380990458224100014,48,0xe1632e8680822d1c8c4c409890d3d110430d0908122e235e0fd41c10818200048849121220066648209048770244460f0cb90318287e56d85e88bc917a62dacb1e13d9242e298052c8a5214bc277cad48b1901440bdccae0ed7⟩,
⟨639,0x1a6f13387f03f41900c403e41e80f106c02fc15009c04c822c112014,39,0x19a03330e461a7a30d0908122e235e1084519994c0d2e65341c1027f24104824911183c32e40c60a1f95b617a22f245e98b6b2c784f6490b8a6014b2294852f09df2b522c6405102f7⟩,
⟨639,0x1b2313387f03f41900c403e41e80f106c02fc15009c04c822c112014,47,0x21706fd041305561a944220abc097c19c89080a331ef81a5cca687fe081648b013f92240ee02794caf195a1f404000bf29972063050fcadb0bd117922f4c5b5963c27b2485c5300a5914a429784ef95a91632028817b8ed7⟩,
⟨898,0xd91e9b81e00a804581c806e008,11,0x8b04b407fe20000ccc4f28b6b27b2485c77c0ed7⟩,
⟨1478,0x6c8c1e008b03900dc052008,9,0x22c10780ccc4f28b6b27b2485c77c0ed7⟩,
⟨898,0x364626707c83c81d00d805f82a013208b,70,0x66a0e751a40285868906bb19743404635130f262234f461a0697245c46bc40404030b8c0e087240f1617663944caf8ef8034409fc99e934b09f44c64c9c193130f86238c4c192c325664c017b971d22d04000904120924443dd0c29987432e40c60a1f95b617a22f245e98b6b2c784f6490b8a6014b2294852f09df2b522c640510ed7⟩,
⟨1661,0x4ce0f006c82fc13208b,21,0x195f1da4068818c143f2b6c2f445e48bd316d658f09ec921714c029645290a5e13be56a458c8ed7⟩,
⟨1700,0x8003f81f20f607a03c41d00ce05e02e01640b005702b0150094,13,0x15522b025d88a4c149332446468992992e325864acc9815f2⟩,
⟨1940,0x6eaf647ac808003f81f20f607903c41d00e006882f01700b205802b81580a804a024410c058024808003e008,29,0x2c717c221706f80dfa1d461c4cbac8f6d2ed25e6035206bb1972340098813121a7a6578cad0fa01ee86034c1e19720ffc6570caf8ed7⟩,
⟨2352,0x6eaf4dc26708003f81f20f107403401780a004580a4030010,34,0x5688abc15da21105de0ede0da43db4abd17981e44648ca31188d0ce448b81f289df24484820904877024442dacb1e13d9242e3dd0bfe197208426530ca6922c⟩,
⟨1940,0x1babd91eb204ce10007f03e41ec0f207883a01b20bc05c02c81500a004f0264116010,32,0x227851888db134b0f2824c0210994c05aa1a5cca687fe245830cccae195f24424880199920824121dc09110fa0200058f09ec92170bd436e09db13c5⟩,
⟨2352,0x66e832016007003641600a004f026412a08e046021810007f0308154040010,11,0x1b0038c86950cf465301fa8421227846d899e8db8⟩,
⟨1700,0xcdd099c2c010007f03e41ec0f407883a01b20c105e02e01640b005702b01500a004f026412c08e046021810007f0308154040010,13,0x122e26243df03521160126061f0c4c193028c457c89db13c5⟩,
⟨898,0x1b2313383e41e40e805f82a013208b,63,0xf9434a84ef0d8034f427387190e242fd05d18d671d043db4bb497981e441a9076b0bac1e1239206ae0f160f2819f49e293bb1b700e0852e100024424880904120924561dc091105ea1ee860f0c369972063050fcadb0bd114c0296452f0b1901444d385e48a522b52277c5e98b6b2c784f6490b8ed7⟩,
⟨1700,0x37579ba08003f81f20f607a83c81e20e807003041780ba05b82b81580a9053028013c099047023010c05802080dc040010,27,0x1b0034a866b329839181fa84212a4248b49198977311a62809e318bc317662e03690f6d28fe5e609a594ac1ee85ff0c1e1972⟩,
⟨898,0xd91899c1f20f207402fc13208b,61,0x67a0e3235703600bac32be3918cae15210d2a653432d994c24721084a3f122d31786290c4f14622a401a9033e93c5277636e03318382269c40009109224244048209048770244465389158f74307865c818c143f2b6c2f445e48bd316d658f09ec921714c029645290a5e13be56a458c80a2⟩,
⟨1700,0x1b2307c83c81e20e9,3,0x5d64bb61764⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨1940,0x353a2310b803601900b00540280132096047023010c08003f81c40d0065,17,0xd2019a8344865d0d01261e4c4469e922e1ef845a8c3e188e31303920728995f⟩,
⟨1940,0x1babd91ea741fc0f907b03c81d20e406c03041600a004c825811c08c043010406e020,31,0x4446908af107806f84a489ed0da43db4b2299300f283a8c74117592ff8614cc3699721d765ab0a8f0bb31df01a907ba0ed61e123c58caf8ed7⟩,
⟨898,0x6c8c4ce0f907902fc13208b,67,0x2df876d8cba1a403db4b608de71a7a580871e0e39321864e0c988dee161a64bcc96192b142c28f874e95ed1cec5d8cbb48e910f2839205d98e5132be19f477c01a20d483aec1c1100024484820904877024443dd0c29986d30e865c818c143f2b6c2f445e48bd316d658f09ec921714c029645290a5e13be56a458c8ed7⟩,
⟨1278,0x6eaf64426708003f81f20f607903c41b00bc05c0280132096048822c07c01f,32,0x28c4484075d97981c060aac3690bac12aa0bdc3ff04fe1b32482c4ef95a920004820904877024442dacb1e13d9242e3dd0bf297fc32e46570caf9964⟩,
⟨898,0x4ce0f907902fc13208b,49,0xd3d07ca1c5032f86c01758391c4a393c51b7013f8210994c0d2e653491601a232b8657ccb203820ee06578cad0fa0200017a87ba17fc307865c818c143f2b6c2f445e48bd316d658f09ec921714c029645290a5e13be56a458c80a2⟩,
⟨997,0x1ac80b003e41b40d906a0320140099048822c0fe01f,25,0x188a193e48b86f38cb91a7a1c6438607140d802eb070e13c51b704820904877024442dac9ec921732bc65687d01000⟩,
⟨639,0x26707c82fc13208b,65,0x27f09f464c4992949630f86238c9591ae0d063cccaed0f341b3228cc1f2842132981a5cca681a2081648b0caf975a2f1c5e40bc517702ed05c64b98970707043d2052e122024104824911195e32b43e808000f74307865c818c143f2b6c2f445e48bd316d658f09ec921714c029645290a5e13be56a458c80a2⟩,
⟨898,0x26707982fc13208b,38,0xcba027e1c8865d47a3040a03443c18caf978e2f2a5e40788995e32b43e808000f74063050fc5e88bc917a62dac5300a5914a429784ef8b192b6c58f09ec92172b520288914027f⟩,
⟨997,0x3647a9c13382fc13208b,53,0x7a204d22a6827908621e8c291c79e196b13ca6578cad186032e40c60a1f95b617a22f4c5300a5916320e082050fa00ce428cc52f02f70ffc46b86cc922804fe2f245b5963c27b2485c911120924102948ad489df08426530ca6922c01444000cae0ed7⟩,
⟨418,0x1a9c13382fc13208b,64,0x976379c27d0e382632642cc4a860a3118622c55e13152420399c4221978055631ec1f287fe235c0bdc6cc8672084228ccca60697329a48b020501a232b8489090412090ee048887d010001ee85f2cbf29972063050fcadb0bd117922f4c5b5963c27b2485c5300a5914a429784ef95a916320288914027f⟩,
⟨997,0x9401e40ce04901b80a404800a,2,0x15082d5⟩,
⟨1278,0x6c8c2000f207883b01cc0d005c02c01520a6,4,0x324255e8a581518⟩,
⟨1631,0x1babd6484001fc0f807902e014c0a004f026412c08b040012407c037,59,0x371458484bb0d7e182c5198697329a206c27f03e52ecc3a8c55e8e821cec27ac13f0e8e0f442bdc62c0e4814822a6827909fe32ea31b4910922424400ccc3b812221ee85f2cbf2986030e865c89140f3c148e65accb20ed61e123c58533995e32b43e8080009e516d64f6490b8ed7⟩,
⟨1661,0x4001e40e105c02a013208b0300120050010,5,0xe101868100c3ff1000⟩,
⟨1661,0xd91899c2000f207883841b00b805302801320960458120050010,12,0x329a653091604211868483021f15180cfa399cad49222⟩,
⟨1940,0x10007e83e81e20ee07283401780b0,4,0x2aec6488c9d161d⟩,
⟨1661,0x1babd64899c2000f807903c41780b8053028013209604582000fe07602400f8050010,52,0x28fe100c9a2122e263262f0c471898324855ec75d8a9a1d1c3a083ca0d3d0e2e37147b00ee31eda2c2458089f51b8c35485010e480cfa400090412090ee04888b1e09e516d64f6490b89df30786180c3a1972245065ac79e19641dac3c2478b0ed7⟩,
⟨162,0x13382fc13208b,63,0x6530ca684211154366446382f713d609a46a907a214e42a682790943105220b044088330cfa197c5338f46148e3cf0cb5996432be06881c1122804fe0288c300f7432e40c6058c8a5e14a429645301220241048249110bd3179227944ef8bd116d656d8a1f963c27b2485cad4995e32b43e808000ed7⟩,
⟨418,0x6b244ce0bf04581e40ec029,33,0x8c713d622a86a9194d14e415f4414882c110220cc2d3922013ca2dac4ef80a21ee856d8b1e15a91e8c4f6490b8ed61e123c58bc8186032e465b0cb20ed7⟩,
⟨639,0x4ce22408003f81fa0ec07283681780ba,4,0x2c385800c9c9933⟩,
⟨792,0xd6488941e20e605c02c01520a6,4,0x29605460cb21790⟩,
⟨898,0x359226708003f81ec0f105e02e01640a604f026011608003c81d80d0028,38,0x28c05230d7e15f434b994d10100c60c62827f2ecc3a8c6e98e821cec35487470a7214822a68ad49224244427945b593d9242e277c7ba0ed61e123c58bc8186032e465b0cb20ed7⟩,
⟨792,0x1ac908003e01e20e505c029814009804582000fe07603480f806e028,39,0xc6040c190a329a38e42be827e0b9c39205490a021ad835486e38dee161a2c1c74d0e762ec43a449109224244048884f28b6b27b2485c914179032d63cf0c30187432e465b0cb20ed7⟩,
⟨1631,0xd4e84001e20e807383401940b004701fc0be01f,5,0xcf42dba340435d8dee⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨165,0xd6484001f00f107382e01520a004f026011608003f81d80d206502d016407c037,53,0xf950aa06490052957b00003b8c1068b070cbe10847c58f6d04fc1a54755195c174239202be057d0adc35846d185da1aa40ccc90492270ee04888ca7122b16d64f6490b995e32b43e8080012282f203cf0be597d230da61d0cb9196c32c83aec7428ed7⟩,
⟨1661,0x33759a312508942fc11e07b03c81ce0d805d02e01600ae05602a414c0a004f026010c08003f81e40ec06902d80f806e020,19,0x34041e3967707461604a5d063a1dc63e2c5848b071d54657035f95210d2a653475d8ed7⟩,
⟨2352,0x359224a11284001ec0e706c03401780ba05702b014c0a004f02000fe07903b01a40c005e02d80f806e019,23,0x3aa8b3d15211ab8160871794ba0c743d807718b09160e5f48c3a0ebb1acc3db44fa997232d865907240ed7⟩,
⟨1661,0x6b2444a10007c03d81e20e705e02e01520a6050027813008b04001fc0ec06902d816407c037,32,0x2af66488771990b161a38e46e38dee126009f872405dc0afa19f4800122124484880915877024444f6490b92282f203cf0be9187432e465b0cb20ebb⟩,
⟨2352,0x1ac9cd1078032010007e83e01e20a004c022c0b2037,14,0x21a04211c70484013f0e480bb815f4ca612281e7865c8cb61964⟩,
⟨165,0x359210007c03d81e20e705e02e01520a6050027813008b04001fc0ec069032816407c037,40,0x78e0e8c2c08d010c7455b07c58b091d54657035f95210d2a653449819213214622c33e8f6d13ea0294800122124484880915877024444f6490b92282f203cf0be9187432e465b0cb20ed7⟩,
⟨165,0x359226708003f81f00f607882f01700b2053028013c098045820007c028,39,0x2c2428306bf0a4217682be8697329a20200528a061d463a08bac831807041dc05b593d9242e3cf0523996b13be6578cad0fa020003dd076b0f091e2c5e40be9187432e465b0cb20ed7⟩,
⟨165,0x1ac913383e017e08b,45,0xd52142a29c851d8eab1df002940d1187430c03b587a30f7432e4291c7848f3c32d865ac78b179032c82c6452f0a5c14b229805e98bc913ca277c5e88b6b2b6c50fcb1e13d9242e56a4caf195a1f4040000510ed7⟩,
⟨418,0x69b828012808c03d81780b7050026011608001f00dc03e011,24,0x12ee629036b84ed09e82064132000605a002b0910922424400ccc3b8163c13ca2dac9ec92170adc4000ca6922c⟩,
⟨792,0x1b2313383e017e08b,32,0xb60172420501a22ff85f94bdf0f4632e43cf0cb60b1914c0277c7d00bc917a22dac2b710000144653434b922c32b8657c052943f2c784f6490b95a9⟩,
⟨898,0x375626707c02fc116079,33,0x1a22ff85f94bdf0f4632e42c645300bc917a22dac34b943f2c784f6490b95a90842292cbc7031832bc65687d010000144277cca6194d24586570caf80a5⟩,
⟨418,0xd9169b828011807f03d81780b7050027813008b04001e407c037,38,0x280039f1ee6351c10297df2fca13c42e705d10004068813c0264086605dc3b809e516d64f6490b996932c2148434b82d00842292cbc7195e32b43e80ca6194d245815b88000333⟩,
⟨1409,0x2fc11e04001fc0ec05b01f008003e016,3,0x2c2428306bf⟩,
⟨1661,0x375226708c83f8100079039016007c016,7,0x14504c609df2b526178bde0ed7⟩,
⟨1409,0x6ea44ce11907f02000f207201f008003e019,13,0xd410b9c174433e8581148a5f30c370f732f705ef829089df⟩,
⟨418,0x1b22d37099c1fc0f605e028013c09804582000f203e,36,0xd7e0e88be60f731a8e0814bfb17fc0b9c174400101a2086605dc2c095a90ee02dac9ec921732d265842b706971e281084525978e32bc65687d0100013be6530ca6922c⟩,
⟨418,0x26707c02fc116079,53,0x190d1c703e54b4a05d6086610d032e0e031b365ef87b30f2b17543de05dd0bbb178406881c10b1914c02f4c5e48bd116d656d8cb49961245015b834b943f2c784f6490b95a90842292cbc7031832bc65687d010000144277cca6194d24586570caf80a5⟩,
⟨165,0x13383e017e08b,43,0xe986a3820509d80008132043302ee366cbe917be32e43cec0d102d00842292cbc7031832981a5cca6856e24586570caf80a51632277c199877016d650fcb1e13d9242e56a4cb0995e32b43e8080000a2⟩,
⟨418,0xd3704602000fe07c83d81e40bc05b828013c09804580dc03e019,37,0x6ce2ff03db07b997e12fca11c800307fe2c8a53b4c9698a4314213b46dc026408660b400bb842114960ccc3b80b6b2c784f6490b996932c26578cad0fa020006530ca6922c⟩,
⟨792,0x334423108c02f014009804580dc03e019,16,0x84244f016802f704c813b4c52188e06664820904922216d64f6490b994c⟩,
⟨418,0xd3704602000fe07c83d81780b805b828013c09804580dc03e019,24,0xb6030cc6dc15d91e6464c018c195f2f205e28b8c97312e0e0688ca6922c16d64f6490b995e32b43e808000f48⟩,
⟨898,0x19a208c02f014008b02c00dc032016,19,0x6230c51113c09da0bdc21084b2045410cc199920824121dc091109e516d64f6490b994c⟩,
⟨792,0xda86b2734411808003e41ec0bc05c028013008b03900dc03e019,22,0x5cc8e821eda3af4bb496452e3a57b46dc038232600c605b5963c27b2485c7a405212f2065b0cb20ed7⟩,
⟨898,0x1b23ce888c02000f907b03c81b00b704581c806e019,8,0x5a6171835208082e3a53b4c980333⟩,
⟨1409,0x34df9d107c83a4116037,20,0x62c202061a0ebd2a3c5ab01998b6b27b2485c7a40f122f205f94cb9196c32c8657ccae0ed7⟩,
⟨1661,0x99c2300bf04580a403e019,44,0xa04231c6a908aa09d813c4414882c04a00c181698b1924400ccc3b809e50a4265c8cb61964329a0c6076b195d32be657078901a2287e56d805280a217a22f245e98b6b2c784f6490b8a6014bc56a44ef8ed7⟩,
⟨2,0xd3788c42300e805c02a414c0a004f026011607f01f00dc03e019,43,0x17201150e48262230d09170f8d047e340410682100d7e354800104ec01be094091c82f728fc4624c5e18a4313c62388001224066648209048770244427945b593d9242e1484be9197232d86590caf995c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨2,0x4ce11805f822c03e019,60,0x7ea48c489e188d31400bdcc5d98b80b0a08a8219947e1b704d2ca5614ed2a40000840c067d0b02653418c0f7432d85e40cb20ed632be6574789195c03442c6452f0a5914c0277c800122124484880199920824121dc09110bd317922f445b595b6287e58f09ec92172b5202880528ed7⟩,
⟨418,0x1bd6cd1092828010007c83d81b20bc05d02e016e0b0054829814009e04c024011808603f80f806e020,31,0x391c5d6169f11f63dec91c91891f1061f0c5e18a4313c5480bcc0f6c0d9c251c6dc163c13ca2daccb48f2d2f1c65b0cb90f4832c26578cad0fa0⟩,
⟨792,0x8f01fc09e04101b807c032011,3,0xe8835d83c0⟩,
⟨418,0x1bd6cd1092828010007c83d819e0bc05d02e016e0b0054829814009e04c024011808603f80f806e020,33,0xef6087655b032e17521ef648e4a4e118932443e20c3e18bc31486264c9714ed29645c740d10f2d13ca2daccb08f482f1c65b0cb9195e32b43e80210994c⟩,
⟨1661,0x26708c822c0bc03e014807c032011,30,0x14e025c0268037c1918000077c08341d109df0ee05ee4be617b82fc45eec78a99722f7c6578cad0fa020000b40199847216d64f6490b8ed7⟩,
⟨2,0x26705f822c03e019,68,0x9d8351c12e03230d7e1af4218044a0cfa09cc23907fe0344340018c02d008426530ca68a4b24586570caf8ed52f1c6590cb1196c2ff45f88be60f7332e45ef0bdd97b92f705ef80010b1914bc296453009df24480ccc904077024442f4c5e48bd116d656d8a1f963c27b2485cad4996932c26578cad0fa0200002880528ed7⟩,
⟨418,0x69bc2000fe07c83d81d00b704580dc052011,39,0x3404328156c19745d64b6817662c046488c9c1931325c64b0c9595bf0da422082e3047208ec0b84912077024442dacb1e13d9242e3c48bc817b12fca5ff0cb9196c32c8657ccae0ed7⟩,
⟨579,0x4ce0bf048022c06001f,71,0x22a846384420874090c21d8c7f1dbc15407bd82f72c0448e43d19189327064c47c4187c31786290c4f192c32565480adf97980da42c6452f0a5924101dc09110bc913ca50fcbc80f742ff865c8cb6196432be657040c01a2084215f0ca7122b0b0215b880000a52b6c2f4c5b5963c27b2485c53015a913be48809109224329a15f400100a2⟩,
⟨1098,0x49423105d02e01600a9053028013c09d04c0240118086,4,0x24723e20c52189e⟩,
⟨579,0x26705f824011601f,54,0xc5018b8246251f89a594ac2a4011282a8043a118e22a823e847a048620600d1042114bc2964530122124484880904077024442f4c5e48b6b2b6c50fcb1e13d9242e56a42be194e24561604ca6857d014a277cbc8197232d86590caf995c0adc000880000a2⟩,
⟨1661,0xdeb81fc0fa03e01d80dc03e01d,4,0xbee2b443050989⟩,
⟨2352,0xd6483f010007f03a01b007801d,9,0xd520cf62b8c574186d32e43db4cb61964⟩,
⟨3564,0x6d435939a411804001f20f607402f01700b705802a414c0a004d026012208e04601fc092018,36,0x58e2fd074289301a7a0bdc2a8122e227848c0c4698a0317662e05de0af21d0451f87b69769269652b07910db82b7e5480a76993016d658f09ec9790301a65c8cb61964⟩,
⟨3794,0xd4e83f01a209103f819408201d,13,0x13101df032e87450cd512603a3c5de0f6d32d86590caf8672⟩,
⟨3883,0x69bc1c0080028012403e01d,9,0x6680ccc3920c1e197232d86590caf995c⟩,
⟨4409,0x7b01da0e40708344158091,3,0x54b49879315⟩,
⟨3564,0xcd204001fc0f907b03a01780ba05c02dc1600ac054829814009e04d026012208e046021803e018,38,0x5d60f2b1c9044e4b010ed232706454c98992c3256154074115f224725270a560d3d28fc48b8c5e18a4313c62386f60c341f142dac9ec8ed632ba3dd0cb6196432be65702b70ed7⟩,
⟨4628,0x1ac9ce884001f20f605c02a014009104582040fe037,13,0x15d81f1a392047a0bac12aa40009110b6b2c784f6490b9790⟩,
⟨4649,0x26705f822c03e01d,66,0x25f1938242013bcc9614621aa456fcbcc0acc1eda17dc33e860a1312231c455082910581b5c77c06c50ce42c643b809e52ff865c840412141bd81604a1f8bd1329c48ac9111209241048809120a5904863dd0cb619642b6c657ccae056e200065342be8002014402945e48bd316d658f09ec921714c02978ad489df⟩,
⟨5064,0x34de190078838014009104582000bc029,25,0xcca19741c5c11693101a7a0bdc4410c34245c44f09078333241048243b81222307865c8cb619641c90657ccae0ed7⟩,
⟨6516,0x99c32210007c83a01780b0050027413408c,7,0x48c49a598a028c46228b1e13d9⟩,
⟨2,0x13382fc11601f,49,0x6c01c904f2090805c605ee44f0cba0550245248504040dec04863dd0cb619640b02657cca68f1232b815f42b7000214bc296453009df20004890910120824124888ca7122b17a62f245e88b6b2b6c50fcb1e13d9242e56a405100a5⟩,
⟨579,0x668823008b030812406e019,5,0x5c80b602dac9ec9217⟩,
⟨3564,0x67442000f907b032416e0a0048822c06e019,26,0x1150db805a60e084040f8d1f144000199877024443c4876b195d2f205ef8cb9196c32c8657ccae1521244048849120ed7⟩,
⟨3564,0x33a39a213384001f20f605e028012208b04001fc07c019,46,0x6868afc0a8434041280ef8262213b4908122e314862386a903821c90170c6dc02430b600b5061a0dec2b520ccc90412090ee048884f28b6b27b2485c4ef8f122f205ef8c3a197232d86590caf995c2a4248809109224⟩,
⟨898,0xce8e6882000fe07c83d81780b805b829814009e04c0240116037,42,0x4d80000c6c084c17c82500cb813b422518a4070420606dc01a208660b402109000066648203b8122213ca2dac9ec92170b0265302be8f122f205ef8be5997232d86590caf995c2a4248809109224⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨2,0x99c17e08b,47,0x518890817981df039203690bb3175825546f603822ff83dd0cb9196c32c8657ccae057d0b02548434a869700040294051143f2b6c2f445e48bd32c782dac9ec92220ee048ac91012242442485c58c8a5e14b22980ad489df⟩,
⟨162,0x1a9d07f03841a209104001c40d0030,7,0x340448d93111a7a65b0cb2195f⟩,
⟨898,0x6b244960610208074032005,6,0x6a900f00d0065c8cb61964⟩,
⟨2654,0x1a6f08083840f207102080dc036019,23,0x5d447ba0f6d142e18c431c05e41d4e3c48caf195b1dac6574c30186d30e865c8cb6196432be65707bc8ed7⟩,
⟨3564,0xd3784041f00e105f810406e019,24,0xbb427d45c98f6d148e3dd0ba6974e1df029782ff963c17a62c64caf195b2f2065accb9196c1e786590caf995c⟩,
⟨4628,0xd37899c1f80f8020806c032005,23,0x3705c4898c0bb418c45dd0af21eda56a42d689df1e246578cad986030da65c8cb600df1e786590caf995c⟩,
⟨4649,0xd3783fc1fa0f107083681600a0048821c0f2069,12,0x20aa648cb4e157e1d543aeccae996432be657098a8ed7⟩,
⟨6520,0xd3783e01e008003f810406e019,18,0x50a85e414763af077c195e32b63b58cae986030e865c8cb60f3c32c8657ccae0ed7⟩,
⟨6521,0x34df9d105d02c412208003c81d80e8041,15,0x204043f8ef815342ebc76b195d30c065c8cb6196432be65705500ed7⟩,
⟨6523,0x69bf3a20ba05882440f2069,7,0x2040755887f2f20657ccae0ed7⟩,
⟨6525,0x34019bb0588244058028,3,0x4ba440e08a9⟩,
⟨3564,0x34de0f805f82c4140091040010406e019,74,0x80896b4227a32b0932153c31d2638c8ff188e32126420c868e382d9632e80d58f84002e1074ca5859c32fa4c2477c0c341020374c2e48db806101790505197b1cec28f4cbc8dec1c903db4cab874c0b342bc845a0af7157a1ba847b062432bc656cbfe186032e465b05500f3c32c8657ccae05ea096025e49110b192aaa0cb42ff93f027b258f05e68ed7⟩,
⟨6521,0x34df9d012588c013009104381c00c0041,12,0x186837d80bf97352f205ef8cb9196c32c8657ccae0016⟩,
⟨3564,0x1a6f07c02fc1620a0048810406e019,25,0x308102065eccbc8f8023a0473c77c0baa176237b09f8032d27b217fcb1e0bcd1e786590caf995c0bd425e49110ed7⟩,
⟨6523,0x6b2449607901c00c0052019,5,0x2d305620cb42ff8ed7⟩,
⟨6526,0x35939d112583e01e20b1048810406e019,34,0x29a06d801fa19c832305210964037c6a900161ba03e643a48db70c7818f840e081025e44bd897c97be2ff865c8cb605ea0bfe4f645ea197b12f22a8079e1964⟩,
⟨6527,0x35939d112583e016209102080dc032009,32,0x6364ba497587d51b6e236045008b40dd41ba01730624140e2ec475e0ef832fc5ff0c30197232d817a89110bd4065a17fccbd897915403cf0cb20ed7⟩,
⟨6527,0x1a6f12583e016209102080dc032009,34,0x7f311d026143e107200ebe1df0652c5d50bb132985cd4b0686cf0b3a6534cbf8c3405a80bdc78917902ff865c8cb60f3c32c8657ccae097924440cb42ff8ed7⟩,
⟨6528,0xd37e7404960f802080dc032008,14,0x2ed022a1baa1674caf195b2f7c65c8cb6196432be657019685ff⟩,
⟨6529,0x34de0c003c81c40820370180080032008,19,0x14dc5d7825015ee13d036c86ea1dac6574bdf17fc32e465b0cb2195f32b82a805d88ed7⟩,
⟨6530,0xd37e5d82000ff07e83d81ce0da06c03401920be05002280e807103401940c0010,25,0x16fd2c525978bb5919b1fce637cc9e990a321038e0b658cba225806ac7c20017083a652ccb9196c32c83920caf995c⟩,
⟨6531,0x69bc49610007f832417c0b105002440f207103401800b604101e80dc05001c,43,0x373c31e063e157a655ccbe860533043a5879209e314782ebc45a0af71dac657425812220c482ec4bfe097915402f506dc0a0730c0374c30d93d91eda18c42ff986d32e465b0cb213091c90657ccae0ed7⟩,
⟨6532,0x34de10007f83f41b40d006482f814009b04501e40e8071034018008203f01e00e806e01e00e006c028010,25,0x8a20c0a1e64cc104d01d2c26284fd0f2413c628f05d78ed632ba2a805d88db8140e6180cb9196c32c8657ccae0ed7⟩,
⟨6533,0x197712582c412205b01d00b805001c,12,0x1b9e18f031f0abd119a4bac40e19500c0a186c9ec85ff⟩,
⟨6534,0xd3784001fe0fd06d03241620a9050026c12208804381800b2019,18,0x71a0e2f32164fc89f798e023fc3f9c88f12e925d617809110db826123920caf995c⟩,
⟨6535,0x34de10007f83a01b40d806482b0140091047022010e060,15,0x455071c8e381c68642cc701882311c3f9c7f3179026123920caf995c⟩,
⟨6527,0x1a6f12583e01620a0048810406e019,77,0x18df233664288958e341ab838c8b381763330e403c40c08c215c01f5440e19861f081074ca599851d043a38cc208d811ec660c275998114bc4c247b68c341ee83920318861b1ba617382e48db832f016cc2f206240b10281c5d88ebc1df065f8cc0197f32f62f509ec85ff32bc656c76b195d2ff86180c36997232d82a8079e196432be65702f504b012f248886f60ed7⟩,
⟨6528,0x23107f83f41780b705702b013408a,2,0x8ff13d2⟩,
⟨2943,0x1a9d0f004001fe0d8068030414009103c81c40c0041,14,0x5bf8cba1eda379c70b0e301c7038d0c36997232d86590724195f⟩,
⟨6531,0x1b2307e02000f2071034016c070037,5,0x9e41b903db4cb60ed7⟩,
⟨2943,0xd3783e01620a0048810406e019,47,0x56c8b7e8d5c1c5e5830cc1993d23fc6420c868b7f261230d07ba05ce0b9236e0cbc05e42b52281c5d88e481c983af077c05e626002f3097c12f52b2658f0cbf8dec32bc656cc30197232d82a8079e196432be65709110ed7⟩,
⟨3564,0x69bc4cc24a07c03c0162019,2,0x2f30e4c⟩,
⟨6527,0x24b0b002000f206102f0170082019,4,0xe3239982ee059a⟩,
⟨6532,0xd3789984961c807f83f41e00e1048821c0f40790340160082030,30,0xb2f919b1fea2efc65d112a1868331069e0c471a7a3a08497892c1d082e445418ed632ba614cc30197232d82a805d88ef832c8657ccae0ed7⟩,
⟨3634,0x35921c808003f41d20e506c03401920a0044021c0c0054,7,0x35708958e32233659c0bb18e48⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨6530,0x69bc3c20ff07e83e01e00b10500244082019,75,0x452c94b87450dd45b4ca200b19197a32e8cc101ab1d1c573874117591c64375040e07e41fce66187fa9309186817246dc198402200058c6f8f83311c6428c868f121dac6574bc819612fca5ff02f504b012f248886e98d6627b22f506ea863a2ea23920cbf86370c7017fc2f2195e32b6618075e0dec13be2dfc5d88ef81e7860f0cb9196c32c8657ccae0ed7⟩,
⟨6532,0x34de1e007f83f414009103c81800b2019,11,0x5c1471c0e34261230d02e48db82ea23920caf995c⟩,
⟨6530,0x34de0ff07e83e01e00b10500244082019,38,0x71c8bbf2db830d069e0c471a7a24b05c8998433045d44cae985312f218e8724197f0c6e18e02ff85e432bc656cc300ebc1bd8277c5bf8bb11df03cf0c1e197232d86590caf995c⟩,
⟨6534,0x6b244cc24b0f004001fa0d806802800f4060,8,0x2da63d40b6c16cb2e1838e471c0e48⟩,
⟨6535,0xbf02000fe07a03c81c40ce05e,2,0x6f40ea2⟩,
⟨6530,0x1a6f07e83e01e00b10500244082019,71,0x47f888f12e925d636dc3ea8896099224bc6890d03192e04e80d58e8e2ec439d874b198701be3e1000b994b186866142e48db811bc2a240510f74330465ec724197f0c7418dc31486380d0037549ec85ff1bd8374c2f20bb11d783be0caf195b1dac6574bc8183c30a66180c3a197232d82a8079e196432be65702f509792444277c5bf8ed7⟩,
⟨6533,0x35939ba07c030017608002080c0032014,17,0x52809641ba832307491b6e5ef85500f3c0bd417fcb1e05882ff865c8cb61964⟩,
⟨6536,0xd3783e01e20b10488200082019,29,0x4b20bb414ac6ea859d10206614caf195b2f7c5ff0cb9196c01be00587cc881c32f625e45500f3c32c8657ccae12f225f24bd8b1e1300⟩,
⟨6537,0x69bf3a024b05702b013009104381c00c0041,2,0xcbc9524⟩,
⟨6530,0xd3783f41f00b10500244082019,55,0x4d70ae3169a2e2844ac61a170f05a8150c6e1003c09643740b0606400e9236dc9f8063c0c7c1f9040819891c903dd05d50bbb1ef2662006f80161f322070196997b27b217fcb1e12f226004bd897c8f0233045ef8cb9196c15403cf0cb2195f32b817a84bc8b7f⟩,
⟨2943,0x69bc1f00b10500244082019,21,0x6310bfe17906f60ebc33102ee87b6998213be2dfccaf195b30c061b4cb9196c1e786590caf995c⟩,
⟨6530,0x69bc1f00b10488200082019,61,0x9b831902af47f30f8432ae53a02f0194b32fa2760450081c1b9e373496f12da1c9030d02ee05c91b70374c7920a8d0bc82ebc45a0af71d783be036c86ea33106578cad8ed632ba5e40c30122225c646c09ec997b0c3817fcb1e09792ff865c8cb612e215403cf0cb2195f32b81de85bf8ed7⟩,
⟨2943,0x34de0f80588244082019,61,0x135c2256390061a15c62dfa0b502a1970f1adc00f02590dc201be35483f2160c1b6e4fc0b9a000b1f323740cbf08181036207096f12da084a4bc897b12f91c903dd077c0baa17762ec47bc9982065a65ec9ec85ff0ddc58f0971077a16fe25e4bdf197232d82a8079e196432be65702f504b0⟩,
⟨6526,0x69bc49610007f83f41f00f1058028412208a0300168070019,48,0x2ae244d096b17320c8039007211882311c642cc8f99241bce55f4abf04e52d5001a861a000005a80bdc10796fd04bc13b06b60d6e0bb43548cae995e32b65e40bdf197232d83cf0cb2131527b20cb42ff877a25b43920caf995c⟩,
⟨6530,0x6b2737619b07f83f41b40c0058024410e07003000e8070005,12,0x127e05907790df62afa6278c4e1790262a392077c1964⟩,
⟨6530,0xd37892c1f00a10488204082019,49,0x175920bc5874c5e193a324855f4abf0ef2103865ecb06095927de4b54cc10f84002e652c6e78dcd0c52374ccbf12de25b46574bc80aa016fe3de424f0f7417763db45dd196c262a39205d50ef817623cf0cb2195f32b817fc9ec8bd4⟩,
⟨6536,0x69bc4960ff07e83401760b00500244114079038016c082019,28,0x231262f080a9924229e55f87fa0ef21f082070ca5997b1b9e19184ac863c0c7c6574bc80aa01df06590caf995c0d00186c9ec85ff⟩,
⟨6537,0x6a744961e00cf04001fe0fd068028013e09604701e80d006002c0124010005,16,0x58a06246818cba1ea05b2cad48e3b24f45140c06997232d86590724195f⟩,
⟨6538,0x69bc49619e0c803a01740b0050024410e08103c816c082019,67,0x22e41b901891d041f7065d142b24a4494ca160dd03312059041a8723186809787fa0ff81fe43fd417b998422b064e8c85991f2afa55f876b195d2f205ef8bf2981a32e42a807bc93151baa18dc31d063332ae2af431485ff27b248a47ba0bbb1eda2ee8cb60dd3073440187240baa1df02ec4cb2195f32b8037c00b0ed7⟩,
⟨6539,0xd4ee8033a20a804e824411a0490140050010005,12,0x4604d40c487dc19744948929997232d86590caf839a⟩,
⟨4649,0xd37892c4620b0050024411408103c816c082019,67,0x5b4cb6f8f502afe4954aa591fc324450f4c8595a91ff666248a8127a28a040383a2998b02c865ec391854304bc039816a05c918683bc8b54198a01be48a400b10061f0662a8c4717902f7c65c855005ea1ef20cb46e98dd50c74655c55e9988262a39205d50ef81eda2ee87ba0bbb32d86590caf995c176218a42ff93d9⟩,
⟨6537,0x353a24b0f0073839410007f83f41b40d0058028013e096048821c0f40680300160092008,21,0xd0119d60b140c491502d6032e8c4616cb315038eccc49450201c6034cb9196c32c83920caf8016⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨6537,0xd4ee8004961e00e707281900b0054028012208704081e40d005b02c0124082019,39,0x4d0cb7e90011c76662ca16141b1ba066240b2197b0e46150c01e00e601be0058bdf197215403de47ba0bbb1eda2ee8cb613151c902ea877c0bb132c8657c6e98dd50c740b5019685ff⟩,
⟨4649,0x69bc4960b0050024411408103c816c082019,43,0x65ec40e093f0c0a652c7c2198918683bc8b540ebb2afc6610c92190d31e6639c9149957157a662030d86290d006574bc80aa01ee82eec7b68bba32d84c547240baa1df02ec4cb2195f32b817fc9ec8bd4⟩,
⟨6536,0x69bc2000ff07e83c41a00b0050022810c07403001600aa014,22,0x5f00cba09ca30d0b658de72d5038ecabf190832463df87c1195d32e465b0cb216fd1adc3920caf995c⟩,
⟨3369,0x1a6f12583e019008102d0104032005,45,0x4d2131e14d4c010d29027405bc0f30d030e5039d82a102c504bc173c08d80e60614062808d019c05a83aa861a0d922f7c6034c30197232d82a8019685ff0bb46578cad8d6c1e7865902760d5232be657000d0ed7⟩,
⟨3369,0x69bc4960f80488204082019,42,0x9fe969a1c764154c8599232afa55f8b540d29002c6620b7e84ec1ad835b82ed0d52245266089ec995d32bc656cbc80b7f1ef212787ba0bbb1eda2ee8cb613151c902ea877c0bb11e786590caf995c⟩,
⟨3369,0x34de0f80488204082019,37,0x100002c30d07bf16a8319c516ca2c09df25c81ce0b108e3d1c983d18b1e0d29262a39207b68f741df02ea824f0bba17762ec47bc97902f7c65c8cb60f3c32c8657ccae0b7f⟩,
⟨4649,0xd9189281000790248104032005,9,0xe4c13be04604ff05c92f7c65c8cb60ed7⟩,
⟨5211,0x3fc1fa0f207883a01a00c105c02dc1600a0,2,0xa2d95b6⟩,
⟨6530,0x69bc1fc0f80400160082037,26,0x6e38d52160e2c346b60e9a152427e05030a471ee86578cad979032d66180c3a197232d82a805050f3c32c8657ccae0ed7⟩,
⟨5211,0x69bc1f00d006483041700b7058028010005802080dc028005,20,0x1b82bc85c48f6d28b66608b54098c14603c48bc8186032e465b05500f3c32c8657ccae0ed7⟩,
⟨6537,0x34de10007883841b40d806483041700b70580280122087,22,0x8ff945824cc4138abd100631bc6374c9198d3310462387f3905520d45aa0bc8195f32b840007fa9309⟩,
⟨6537,0x1a6f12503e01400910438180082019,40,0x31a66434a2a99842c423dd0cc199781d783be0cc48dd30bb436e0a2d8a632b52277c9848e3d1c983920caf195b1dac6574cb60aa016fe58f006f8c34245200586948f3c32c8657ccae0ed7⟩,
⟨5211,0x69bc4ce0f806483041400910308104032005,15,0x4c28a2d95aa0b6656a44ef8b7f1a52037c2ee0f3c32c8657ccae0ed7⟩,
⟨3244,0xd3784001e20e106d832416009104382000f206102c0110070014,39,0x495465611fe31d24484b5c160a32406484c92112c2ae24becb680e961e48379c65d0f6d150c2a4827284de09ce35b06a90dd31dac6574c30197232d86590caf995c20004c24b540ed7⟩,
⟨6538,0x6a7419806c030813c08800c,9,0x376197c334065d181a32e465b0cb2195f⟩,
⟨3244,0x1a6f12503c41c20c9058028012208704001e40c2058022010402800c,24,0x1bbe2e8c78f0f6d2da0662876f157a3246340482a90522d3832b0b540d9d30da65c8cb6196432be65705501309⟩,
⟨6540,0x353a0e807083601920b0050024410e07103701840b6046,18,0x1ef03b720143430683988e1a023f988291790304065c8cb6196432be3fd49848dd3⟩,
⟨6541,0x6f5c4fc08003881b80c205b02c013c08c020,8,0x190c2fe43880d0c1a0e3478c10183c⟩,
⟨3244,0xd3789281f00a0048821c082019,49,0x18df2336622c89510531a026634b38198c1d043a105b60b9115062a005df8ebc1df032b0984974b28b601a802f003d0bb81668cc48ff5186848a406f80161dac6574bdf186032e465b05500f3c32c8657ccae0b7f1a52651cb1e0ed7⟩,
⟨5211,0xd6484001fa0f0070837819e0c906202c01400910440218100041,9,0x170c2cec51a08cd990d31c42efc7c69311⟩,
⟨821,0x69bc1fe0fd07803a41cc0e5070833c1820b0050024410c08002080a0032009,25,0xf98253e51548a8118329e062d4c6718b731120cb819a833405a830d0a2d94aa2ce0657ccae16212ea20bdcb6e1311⟩,
⟨5211,0x3a01ca0c1058022005000b,6,0x8c2949c29e062dc1970334⟩,
⟨821,0x1a6f12503e01e00a00488184082019,58,0xb3b170c22ba51a0c8698e2177e3e3461a02d428b60cd498896dc05ee340412f0e822ea25d2ccc684f71d463a107ba09df16d82a344290b9115062e5054085b30bb8166876b195d2f7c2a805bf99472c7832b077c05e41d786578cad8f3c30c065c8cb6196432be65706948ed7⟩,
⟨821,0xd3789281f00f00500244082019,29,0xf8d321a30d0cc20f740b92660ccbc0a3013be393019a85e41d783be0caf195b30c065c8cb60aa01e786590caf995c16fe34a46560ed7⟩,
⟨6537,0x6b243e01e00e407101fa0f107403601920c10580280122060,14,0xbac96552ccc5d98b8612fb1c606590bc80e382af459289848e48⟩,
⟨6537,0xd3783c41820b0050024410c08003c8164082019,27,0x2e8c78f0f6d33123b786f3957a1c706490c8698e231b25928b5413091f1a392061a05dc0b9236e0c36997232d86590caf995c⟩,
⟨6542,0xd3789281f80f807882c014009104302000b0041,36,0x13be291c72617611bbe55ec57399241d0a5aa09850f8d151a3a4461a0f1e15e42e245c98b731eda3c48caf195b2f2065acc30186d32e42a806ce996c1e786590caf995c⟩,
⟨6542,0xd3789281f00c90500244082019,38,0x3880cbe1a1c33402cd0d011c9855b04ef9759197466087ba176625f655f8abd19242d504c287c6995d2f2060f0cb90d9d32d86638cc4963c1e786590caf995c066a32b06948b7f⟩,
⟨821,0x69bc4940f80500244082019,42,0x779145b065c0bdc000025e041e16a02cd0e821cec393074704f713be2a3491489fe1d5430d0cc719891e040cd46560ed632ba5e40bdf17e530c065c8cb60aa01e786590caf995c16fe34a4b1e0ed7⟩,
⟨3244,0x3200d00580244116088,3,0x44fc9049208⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨821,0x34de24a07c0244082019,49,0x3020b120fd029084b201be207000b11ce1f0432b017b822a066c6238c9199242afc4c2875d8c34330428145050a000b6617702d389df1c905d2c972077a066a58f076b195d2f7c65c8cb60aa01e786590caf995c09602dfc6948ed7⟩,
⟨4649,0x3981ca0c803b01b80da0680334160091046022010e04c,4,0x2d684044656913f⟩,
⟨5211,0x34de2310f883e01ec0f1076039c1c00dc06a03341920c00580284136098048821c09801b,24,0xc7c47f89be925524b448a4b8993861fc663a489098fa31be638cc901921323e485c98516a81fea6238c58112c⟩,
⟨3721,0xe5908083f41f60f1077839c0fe07b03c81dc0d2065,3,0x3a24bc18f55⟩,
⟨3720,0x8083f41f60f1077839c0fe07b03c81dc0d2065,4,0x1d105e087ab0e89⟩,
⟨3721,0x1a6f12588c41f00f106483001600a1048821c10006102c0110070019,53,0xe8819783258b698f742ade55e0abc957a28b639d874b05421e485b406f38a8615243db40d501b109ca35b06b701060bc835483108e661e246578cad8ed632ba60f0c300f3c0bd417fc9ec930a2d5012c806f80162f7c65c8cb6196432be65703bd0ed7⟩,
⟨5211,0x69bc4620fd07c03c41ce0c9050824410e06002c0104050019,52,0x285e4fc080789c903da43e83f219821e4865f854904171d1c2070741105e22585d8876b195d30c02dfc6948bd4242e4f6419a96a81fea0068c6418cd3178150c2590aa01e78037c00b17be32e465b0cb2077a084a12c096f174d1c90657ccae0ed7⟩,
⟨6018,0x6b2449619a070828412208003c81d4090041,15,0x4b546e9895a1aa41b646b60af72ff865c8cb6196415404f645ea077a⟩,
⟨3721,0xd3788c41f00f1064828412208702c0104032009,47,0x5ed80ec0528130e14d437c80dc15e43db4a2d8e761d2c2a1854917821c903a242590ed632ba3648bdf186016fe31fc00d00df05a60cb40350016313c18743bd05ff1a525ff0cb9196c15403cf0cb2195f32b82f5019a8ed7⟩,
⟨3721,0x69bc4620f807883241420910438104032009,38,0x45a08a20db21ba8880095910384b546e68dd30b7e17686dc0e890c3a1de8caf195b2f205ff0cb9196c15403cf0cb2195f32b82dfc69493d917a84c28b5402d3065a17fc19a989e⟩,
⟨5211,0x1a6fcdd092c3200f807883241600a0048821c0b2019,16,0x31be3eb06e990541b6e17686dc195f32b86578cad85ea27b24c28b540ff5⟩,
⟨6018,0x337424b11883401600a0048822010e05b,13,0x11fe0c8c3ea030d86801ba617fc90b93d9313c403c8a8188e⟩,
⟨6019,0xcdd09f849619a0c804601e20e106802c015a0a0048822010e07702c0104070019,15,0x150825916bc28061d1492a8fa8208017a89ec80df002c40148071150⟩,
⟨6526,0x1ac9cdd092c1f00bb0400104032014,3,0x66144ac8bd4⟩,
⟨3721,0x34de23107c03c41920910438104032009,43,0x6c4bc1925523fc65f85490d6c1aa45e08a2d881c23ca405480796d322a040148298e89313c6238bdf186032e465b05500f3c32c8657ccae0b7f1a52485c9ec930a2d503fd406f801605a60cb42ff8335⟩,
⟨5211,0x69bc49623007883841920a8050026012208703c8104058028,25,0xf6d2e9a1b2471d87d528004ffc3a58adb1bec65e473317902ff865c8cb6196432be65709ec8bd41e044c28c86881c⟩,
⟨6019,0x69bc1f00f1070032415a0910438104032009,53,0x16b42e2655bc65693861d2c49547f196d01bce2a187b681aa036213946b60d6e020c3548310859a0b7e39207890ed632ba60f0c30197232d82a8079e196432be65702f50b7f1a5217fc19a930a2d503fd406f806a002c6388c7398ed31fa64907448ed7⟩,
⟨6533,0x69bc1f00f106482b41500910438104032009,32,0x25ac5d347b686c90faa2b543bd0df632f2516c733178311845e40bfe197232d83cf0cb2195f32b817a89ec8bd41e045aa0744881c05a60cb42ff8335⟩,
⟨898,0xd3783e01e20c905d02b81500910438104032009,49,0x12292da049447b690511bce197027381aa036213946b603821ccc17686a919792e6a3754ca69889103047e4caf195b32e465b079e196432be65702f50b7f242e4f64781130a1fea037c169832d0bfe0cd4035001631ce63b47449985⟩,
⟨4649,0xd3787c01f00f1070032415e0910438104040019,33,0x15632af03a58b680a861eda06c46b601061aa418842df8e481e243b58cae983c30c065c8cb60aa01e786590caf995c16fe34a42ff833526145aa000b0ed7⟩,
⟨6521,0xd3783e01e20c905782a01420910438104032009,46,0xbdb01d8130e14dc2940a9201fa1be42590d6c116817686a907d5082e4ba0914861d0ef46578cad8d922f7c5ff0c30197232d82a8079e196432be65702580d2917a8006806f801632483a2440e02d3065a17fc19a88e6⟩,
⟨5211,0xd3783e01e20e106482a01400910438104032009,49,0x60412603dd0294174d2e9c12c86b608b01c7617686a906f90db250009ff874b1ba622d06fb145b1ccc6578cad97902f7c5ff0cb9196c15403cf0cb2195f32b817a869493d917a83c0898500df002c6434744881c05a60cb42ff8335⟩,
⟨898,0x69bc1f00f106482e81500910438104032009,10,0x2cd12291c90516ccbc838232be6570c920e89⟩,
⟨4649,0xd3783e01e20e006482e812208702c0104032009,32,0x150c3a586b611f31aa447ec31092290b345e0c7240ed632ba60f0c30197232d82a8079e196432be65705bf8d290bfe485c9ec833532483a241c10ed7⟩,
⟨4628,0x69bc1f00f106482e81400910438104032009,49,0x16dd2da643d065e10f719903a5879212141eda2a18549174d09ca35b071d8d5c280650009ff96982d345a7073312291b70413076b195d30c065c8cb60aa01e786590caf995c1a5217fc9ec83352614037c0350016321a3a241c10ed7⟩,
⟨4023,0xd37892c4600f807883841920ba05802a41420910438200070019,40,0x240851e082f10681f6e3a582a10a86152412c86b605da1aa4500c6e997041bec3998caf195b1dac6574bc817be30c065c8cb60f3c32c8657ccae121727b23c08b540ff501be00583bd0ed7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨898,0x34de0f807883241740910438104032009,14,0x91485bf1f6e48501c10aa01e786590caf995c16fe34a419a8e89⟩,
⟨898,0x1a6f07c03c41920910438104032009,37,0x8a41ee822d0abf06d90ddc1ba82cd065c1bec162031e064012b218f81c119241d126574bc817fc32e465b05500f3c32c8657ccae0b7f1a5217fc9ec8bd4066a3c0898516a8⟩,
⟨3721,0x1a6f07c03c41920bb048821c082019,43,0x5d34b0e86ee2eb464e43bd105e23e24130c5e081c1c8037d8cbd997e27e419004ac93ef2f202a805bf8d290bfe2f5090b93d9066a3c0898516a801be392001e83822f7c65c8cb600161e786590caf995c⟩,
⟨4023,0xd3786681d00da06803241740b004d824410e060,9,0x18df1f583f9c96a8e401fea3920caf995c⟩,
⟨4023,0xd3788c41f00e806803241740910438104032008,37,0x105e10383a583020a8604dc09606b605a90bb435486e98fb731786278caf195b1dac6574c300aa016fe34a42ff93d9066a037c01e97be32e465b000b0f3c32c8657ccae0ed7⟩,
⟨61,0xd3783e01e20c9048821c082019,54,0x1cd10060046622c5f987a023e6207073b0e960ef41810543025e04dc09606b605e40b5217686a90dd31bec3edc7448e48007a0e0806f801632bc656c76b195d2f205ef8c30197232d82a8079e196432be65705bf8d290bfe485c9ec83351e044c28b540ed7⟩,
⟨898,0x34de0f8074036c1920ba0488218082019,55,0x6608b14142d13b65330a600e961e48463c8c491b3157a2a185490d6c1038654056b05a90bb43548a0194001f3c513ca150dd332bc656c76b195d2f206180cb9196c15403cf0cb2195f32b82dfc6948bd432843e0cc5b8f7e31943e00ca58f84242e4f6419a8ed7⟩,
⟨3721,0xd6388c03501a60c803a01c20d806803241600a9050024410c070,7,0x3bbc8ae919e23666370c711924⟩,
⟨3823,0x7c03d80f1074039c1c20d0063831416008d,8,0x2a5c49a8933174d2af055ecb429762⟩,
⟨3823,0x34de1f00f707b039019007883841b00c90580280122088,14,0xaa912a3254855e0abc96712eb43bbc8a0915022ba467898516a8⟩,
⟨4023,0x69bc1f80f80488190082019,17,0x5da0c622e247b68f1232bc656cc36997232d83cf0cb2195f32b834a42ff8335⟩,
⟨4023,0x1a6f07c03c41ca0e10648244082019,14,0xabd17662e9a3edc7488b7f26145aa0c920f83007a485c9ec8335⟩,
⟨4628,0x1a6fcbb83e015009102d0104032008,20,0xb38207012f04ec0b5217686a9195e32b65ef8cb9196c15403cf0cb2195f32b834a419a8ed7⟩,
⟨3721,0x1a6f07c03c41920ba0488180082019,43,0x24e815e8dd40c524850bac8fb705ee3bbc74492d51c803920caf195b32c85e40caf995c16fe17fc781130a31c46464c8f19241f066224c5b8f7e31363e00c590f7f32963e1090b93d9066a0e0801e96a8⟩,
⟨898,0xd3783e01e20c905d0244082019,58,0x92a8cad23fa5ad0ab1956f2af0379cb6804e5035406c40c780de000039d874b020f150c13b06b60d520c4239982ee059a1d120e087890ed632ba3648bdf183c30c065c8cb60aa01e786590caf995c16fe34a419685ff26145aa07c118e731da64907c1803d242e4f6419a8ed7⟩,
⟨61,0x69bc1f00f10648244082019,41,0x8b41144463c8d986d90dd420703a2197b1f3218f04ac863e2a7a557456d0382329662dc7c20f7e1f0600f4b5417902ff865c8cb60aa01e786590caf995c0bd42dfc69485ff17a8485c9ec8335⟩,
⟨61,0x34de0f80788244082019,56,0x3244642cabb0e3b2dbe5b70b6996cb0ef432f465d0e481d0409785ef997f1d1c13dc16202ca26305e244ef86370c702db054682d416e82dcc4ff05c932ee3aa861a003d1e243b58cae97be301a60f0c30197232d82a8079e196432be65705bf8d29065a17fc19a8ed7⟩,
⟨898,0x34de0f80488124082019,31,0x311c16509df16d80b505ba09fe0b923c48c06832d1df03db431885e41d7800f4caf195b30c034a42ff833530da65c879e196c32c8657ccae0ed7⟩,
⟨3721,0x69bc4cc24b08003f41ca0da06c03241600a004881e80c0054,12,0x1c643f9c7fa98df1f1a6428c86998626123920caf995c⟩,
⟨3480,0xd37892c1f00f006482c0122080030016c0b0041,39,0x24dc36c8dcd0ef43a247410d9815ee3a104ef8a8d150628c076b195d2ff861805500bd41df03af06e98d660c524f6431d0f6d0c6217fcc3699721e7865b0cb20bbf1c90657ccae0ed7⟩,
⟨3823,0x359224b07083601920b005082440f207102d810406c019,20,0x2200540440e0f8432f6652c4ec09371b9e373496f12da2f202a8090b8dd30c5217fc9ec9309⟩,
⟨3721,0x34de26612583f41ca0da06c03241600a004882000f407903881800bc054,14,0x7ba19872ea239d87448e9130e865c8cb619641c90657ccae0ed7⟩,
⟨4023,0x19bb03c819407402e,2,0x44b08be⟩,
⟨4628,0x353a26612584041f00d806482c014009804881c40d0065030016c0b2041,42,0xb698fe1192e32e8c710e3703565e087d58f84002e1074ca586051b6e3edc46f0f742ea25cecc3a04b0242e374c34006380c5218e830d93d91eda18c42ff986d32e465b09848e481d1c3cf0cb2195f⟩,
⟨3721,0x34de0f8048810406c019,52,0x192e06acb69801620a63e34c47190d330c48507470e821d123bbc4ef8ed632ba17a877c0dd31acc18e87b6863130da2efc9848e481b3030d01c1197f0c6e18e02ff983c0bc83af0caf195b1e786180cb9196c32c8657ccae003d066a34a45bf8ed7⟩,
⟨3823,0xd64899849610007e83601920b005002440f407403881a00ca060,14,0x64b81ab2da600588298f8d311c6434cc3197232d865909848e48⟩,
⟨3823,0x1ac9133092c2000d806482c012208003c81c40d0065030016c082037,22,0x45106ea117c24dc6e6877a1dde2984bfe0bd40c524f6431d0f6d0c6217fcc36997232d865907240e8e⟩,
⟨4628,0x4961400708284122080038816c08203e,8,0x126e1ba86e6877a17a818a42ff93d9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨3823,0xd37892c1fe0e406c032416009104001e40e206802c810406e019,43,0x5e0840e0ff523e63e34c85190d3308485058b08551dde2ebc7470e822eb23b58cae97902ff8485c9ec8f6d0c6261b49848a5e1c9065fc31b86380bc86578cad98600bfe60f0cb9196c32c8657ccae0ed7⟩,
⟨3634,0xd3784001fe0fd07283681b00c9058028012207903001640a8019,12,0x1c643f9c7fa98df1f1a6428c86998426123920caf995c⟩,
⟨61,0x1a6f07c0244082019,50,0x49b86d91b9a1de87190af713c63a447778f7414bc65e07448d98177e30d01c10e4832fe3db431b86290c7018c46b30dd30bc83af077c003d17a84f642ff83351a522dfccaf195b2ff860f0c30186d32e465b05500f3c32c8657ccae0ed7⟩,
⟨898,0x92c1c20a1038816c082031,6,0x20b8937091a18a42ff93d9⟩,
⟨3369,0x1ac907a03c01d80e507083341920b8054821c100041,2,0x88c0bbf⟩,
⟨3369,0x34de24b0728284120079038816c082019,58,0x61a05c91a5253a040e09d81974105c1f90cc41dbc12b449789261d3c28f05430e762ed43a44c2998601e043a9c78906800c74186c9ec8f6d0c6261b4cbd8aa0162c2ebc57b86e81dac657437503821c9065fc31b86380bfe60f05ea077a2ff865c8cb6196432be65705d88ed7⟩,
⟨3480,0x353b9bb133092c1fa0f607383841920be03d01e40e2068032817808203f01d00c0058028,24,0x328058a4a5d96772dbc5b7069e1751124c3dd0a61950111ba2378451081c1f6e614cc3a197232d86590caf8bb1⟩,
⟨898,0x1a6f1258284120079038816c082019,60,0x30ac0c784ce88dd1626660449302d0095a105c6cc0c341d4617247411759151a34a458b0f24175e22d057b86ea0dd0241ccbd83820ef43b58cae97901b245ff0c29986015403a9c7890bd4065a18a49ec863a1eda18c4c368e4832fe18dc31c05ff176260f0cb9196c32c8657ccae0ed7⟩,
⟨3369,0x1a6fce8e6e849609003d01e40e204101d0078038019,43,0x2374493031f095a5ed429608b403b0660412806ea0dd0037c00d009105a0122000b842132961cf83028d922f7c5ff0c29986032e465b055005ea17623a9c789196432be65705ea032d0bfe485c9ec8ed7⟩,
⟨3480,0x1ac9cdd89984960fd04001e80f20710340140074030,14,0x4708fb71a0639d864b8c9315682494493185332e465b0cb20ed7⟩,
⟨3288,0x34df977133092c1520a004381e40e206f02d8144082019,45,0x141c2cbc5c246e796f028905b6071b990b31c0637466c0ffd22545b2c61a0f50192e17802e48db81a062e44684179030c0374c7b6863130da3920cbf86370c702ec4c1e197232d86590caf8d3d1a78657031d05ff⟩,
⟨3288,0x1a6f133092c120079038816c082019,65,0x165e19665bc068d16d81c6e642cc7498e031bc63747f10ffd2a022efc61a0c3e1a065b2c64b8cba19883b784978cd807e410842568d3c1a7a3660bc818531ba63c087538f121eda18c4c368e4832fe18dc31c0bb1307865c8cb6196407042070cbd89371540657ccae0d290c3618e831485ff27b21a006ea8ed7⟩,
⟨3480,0x1a6f0f083a01b40d8068032415208a,6,0x7f38ffd31be3e0cc85190d⟩,
⟨3533,0x1a6f08003fc1fa0e806d03601a00c90548280114060,7,0x5c1471a0e381b303920caf995c⟩,
⟨898,0x69bc4960f8038816c082019,53,0xab419742494493168e1a7a373461a0f740bc017246dc0a5e32f028c04ef8cd8103865ec49b8d2907043920cbf8f6d0c36485c31d06370c5218e031886801baa4f642ff983c30a661b4cb9196c154000f46e98f0217623a9c79e0f1232c8657ccae0ed7⟩,
⟨2654,0xd6482000e2068028013c09a030,9,0xe761a202454493185332e465b0cb20ed7⟩,
⟨3288,0x1a6f07c03841920a905002280e206002d8140082019,37,0x145523d625e452f0d0119745a40b470dcd2c423dd0cc1997814c656a44ef8e4c1dac6574bc8196c1540374c7538f12177e3c085d88f3c32c853c0b1e03822a02657ccae0ed7⟩,
⟨3288,0xd37e6ec1f00e106482a414007102d8140082019,27,0x5154b108f7413b047ac5ca0a810b6617982ee0cd829e05e40cb60aa01e042ec47538f3c1e246590caf995c2c780e089158ed7⟩,
⟨3369,0x69bc0f207102080a403200a,11,0xabc41e02d315402ec47538f1232c8657ccae0ed7⟩,
⟨3634,0x69bf3760f807083240e205b0280104060019,51,0x5c24b7e96471c845b2cb470cba15683dd0365998332f0277c72605dc1dbc2e4449289262ff8614cc30197232d82a807538f12177e3c085d8877a17946434c9e11ec178c336076b195d245653c040e0d2906703cf0cb2195f32b858f01c10ed7⟩,
⟨3721,0xdeb816c07c03b019008003a019,2,0x26184ea⟩,
⟨3721,0x37ae0e106082840b603e01d80dc032010,8,0xa04148434b03f71d1226243bd1439⟩,
⟨3288,0x34df9bb07c038419207102d8140082019,35,0xc0833f03f52200177072c0e4c13b0277c7448937091a25147191414178c3360a808bbf2f2065c8cb6003d1ba63c085d8963c0704207069483381e786590caf995c⟩,
⟨3634,0xd3781e40e2050024810403200a,14,0x1650b6c05a81724c06997232d82ec47538f1232c8657ccae0ed7⟩,
⟨3721,0x6b244940f80780380100019,6,0x2d989df1c905d2ccb20ed7⟩,
⟨3288,0xd37e6ec1f007102d8140082019,12,0x186833607190e8907042ec479e19641e04657ccae0338⟩,
⟨3634,0xd9189280f20710288124082019,7,0x39304ef8c4113fc17245d88ed7⟩,
⟨3564,0x34de26612503e015208a0388144082019,40,0x1d0447bcb658e84327832e87b28a83172847b06618a810bca17706f60e4c1e146578cad8ed632ba6180cb9196c15403a9c7890e8917623c08a78163c2a0230d07190f3c32c8657ccae0ed7⟩,
⟨3823,0x35922300f006a02000ff07e83841b00d006683241700b705802a4114060,14,0x9a2132f2cbc5c24a4116fd2eb239088f796cb32c85e40a80993c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨3288,0x69bf3760f8038816c082019,62,0x29082500d2c13a821003f5094432e877782f7231e62dc7c20f7e220047b0a0a1439178c1de86e68f74330665e05318e672b52277c6f60d98177e540461a0e321a7a3360a78081c1a520ce09158ed632ba5e40bdf197232d82a8001e8dd31d4e3c48b1e0e8907042ec479e19641e04657ccae0ed7⟩,
⟨3369,0x359223008003f41c20de06c034019e0ca06482380c004e,6,0xb8616761c8433d4c8698f3⟩,
⟨1018,0x1a9dcdd04001fe0fd07083241820b80480218100071030016c0a204d02080e006e019,36,0x976182c275094307ea0fe87ca8d290a081abc29d0695243e1dc091392092db83e10ca60d010840108465f84a22f965f48cb9196c32c817a8ca70d3d177e657c7811621⟩,
⟨3369,0x69bc4fc10007403841bc0dc06c032413c098048022c0e206002a0144098037,30,0x68084a4251408fc8e002f7194a356cc7498df31dc6424c8519081c843b58cae97be32e465b0cb2195f1a7a482090492271c2432e8cae0ed7⟩,
⟨3369,0xd3789f82000ff07403841b80d806482f0170098048022c0e206002a0144098037,27,0x356c17b98df047e63a82520ca51a025978b6e16fd1a52384890f922724103b58cae97be32e465b0cb2195f1a7a32e8cae0ed7⟩,
⟨3369,0x34df9ba13f03fc1fa0e106483041700b705802a412008003881800b605102080e006e019,26,0xc5b8eef1efc47b06cc0d292d9632e81fd11002f2017a86e98d661a7a2efc7810a6332c83b58cae96212a02657ccae0ed7⟩,
⟨3369,0x1a6fcdd09f81fe0fd07083241820b805b82a412008003881800b605102080e006e019,16,0x1b9a2f189110d292a02374c69e8bbf1e04298ccb2195f32b83b58cae8ed7⟩,
⟨3564,0x69bc2000ff07e83a01c20da06c034019a0c905b8280114060,19,0x3860ae316fc2dee3fe089491301fce44a0c6f8f8332126428c868e382d965e40caf995c⟩,
⟨3564,0x1a6fcdd03fc1d00e106483041700b7058824011407903881800b6059028810406e019,38,0x4f181ab0dd21abc39e86951c16653000b0d0108420fe865f84a2197437b05e309792ff865c8cb605ea1ba634f45df8f0214c63b58cae998317623a9c7890aa032c8657ccae0ed7⟩,
⟨3823,0x8003fc1fa0f207083601a00c105b82c0140060,6,0xc860e3131a4633ca2a9621⟩,
⟨4628,0x6f5f374267070830414209004001c40b604101c00dc032005,17,0x34c00bc0fdc128008f0a421a540c200df2f7c5f2cbfe05ea329c1de8a1c9414⟩,
⟨4649,0xdebe6e84ce0e106082a014209004502000e205b02080e006e019,9,0x8ef3296252c00b801624285050a1c97fc⟩,
⟨1018,0x353b9ba08003fc1fa0e106483041700a0048022810c08003881800b605102080e006e019,10,0x71c16cb321a32e87c183fa1a7a2efccaf8f02⟩,
⟨5211,0x6b243c010007f83f41c20d80680304140060,2,0x71a0e30⟩,
⟨5900,0x6b2444a22107f83841b40d806a032416e087,7,0x4d84ae3108a22565bf0b7b9790⟩,
⟨1018,0xd37e6e84ce0ff07083241820b8054024011407903881800b6059028810406e019,52,0x26ae4d147fc10fa2b9c4cb08cd8ee02eb206fc49797631dbc591cb8297092e1864e0c6f98c832126428c86945b002c0fe86f609791dde48a4bc8185332e465b06e98d3d177e3c085318ed632ba660c5d88ea71e242a80cb2195f32b856d8ad48ed7⟩,
⟨1018,0xd3783e00e205b028810406e019,41,0x6af0d2e366c90f880807f434a42d395a92c423dd071e8e4c330665e05180a630b663b58cae997232d82a802f5003d1d4e3c48ca3963c1d122ec47810cd8186838c81c10f3c32c8657ccae0ed7⟩,
⟨1018,0x69bc1f007102d8144082019,55,0x519c1fb96cf06043a08b6e03371e443a10b108d01084032e87b28f74151a2a0c5ca0d281a0e12986618a810bca177072609df07f42efc61a0e321e146578cad8ed632ba6180cb9196c154000f47538f122c783a241c10bb11e786590781195f32b8653866c0ed7⟩,
⟨3369,0x1a6fcd209f81c20c104801e40e206102d8140082019,55,0x6430c9d94682c8e50b032d83f72d202efc1a60c3400bc019400196dc0840108412f020f1a023b782468f2209ee663469009051eca3dd05b60a8d17222e5054085e50bb81668785195e32b65ef8be5985330c065c8cb60aa01e042ec47538f1232c8657ccae0ed7⟩,
⟨3564,0x4001fa0f407603841bc0dc06c0304140060,4,0x321864ec71e1647⟩,
⟨3634,0xcdd65df29011c08003fc1c20bc05c02700b805b0268104040019,12,0x243e1a5400b860b00fe12ec1a604ea0ce4196cca6194e⟩,
⟨3634,0x1b23cdd65204ce10007f83841780b804e02400f207103401700b60590280134082019,24,0x9ee278c12809150a58123416804211c640cdcbdf17cb2ff8614cc30197232d82a805d889df0e7817a8ca70ed7⟩,
⟨3564,0x6a7737426708003fc1e80ec07083781920c105c028012007903881a00c005b02c8140082019,25,0x32c05f2196c210194b1c641cf0a160de71bd832e8a3397cb32e465b02f5194e1b705884cc189df17622a80cb2195f⟩,
⟨3564,0x353b9ba13384001fe0f407603841920c105c028012007903881a00c005b02c8140082019,26,0x65d0a5e2d1c25e471c14583218634cc9d993c2c8e3404b8296dc2dfa37b06dc16213306277c5d88aa032c8657cadb15a9⟩,
⟨4649,0x34df9a408003fc1fa0ed07083601920c105b828012007903881800a0041,38,0xb9220035654b474717621cec3a5868819151a0232e8c6796902d1c1080a2a8eef091a25e44928d201dbc3b58cae979030a665c8cb60f0217623a9c789196432be6570b108ed7⟩,
⟨5223,0xb804001fe0f607083781820bc05b828010007103401940a004d,10,0xc9e9629319c3b8ca2a8d2012f2335048a95b6⟩,
⟨3564,0x1a6fcdd099c1fe0e106082e014009003c81c40c005b02c8140082019,47,0x3e0c845190d24443860a2d8eef2d965a3865d14672cf43c90bac96fd2dee278c5d7976a2e123c886f612292f20614ccb9196c1ba66538ad48a631dac65746dc16213306277c5d88ea71e242a80cb2195f32b830d02e48ed7⟩,
⟨4649,0x2e010007f83d81c20de06e03601a00cd05f021810007103401800a004c,14,0x6900ede1dc632b4b149227241063a4c9e8f8332126420c868e42⟩,
⟨5885,0x66e823c09e048016c09e03e0100058020004,7,0x84034a800332981080210994e⟩,
⟨4649,0x353b9ba13384001fe0e106e03601a00be04f027013009004001dc0e2068030016c0a004c02080e0040004,24,0x41a1a5400008fb06521234b7e8d012db837b89148542162c3c90be917fc30a665c8cb6196432be277c00b0cba⟩,
⟨3230,0x69bf37426708003fc1c20d806482f817809e04e026012007903881800b60500260104040004,28,0x193c63ac7c1993a32785844b2f96cf1d043a385d792292d965a3865d0ed632ba660c4ef8bb11d4e3c48550196432be657000b0ed7⟩,
⟨4649,0x33759490a0027813809004001c4082037,5,0x48d11de1080ca5994e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨898,0x34de0f8038816c082019,56,0x5041a5424682d00cb80fdc33b8e32002e0cdc9148c9e24285050a1c877a1bd856d861a16211ee817246dc198332f028c053195a913be38f47260d2907f4653866c0e892c78651c1c10ea717623c087890ed632ba5ff0cb9196c15403cf0cb2195f32b817a801e8ed7⟩,
⟨1018,0x19a404e0228032015,5,0x194b002e196c06f84ea⟩,
⟨3230,0x6b242000d8068030416e0b0050027c13a060,7,0x634ca2c190d287e3898ad5141a⟩,
⟨3288,0x4700b602000e8050022005,2,0x3b834c⟩,
⟨3369,0x67441e20e1066832414009d045816406e019,25,0xa3a149c3cf0c5205dc24703848a10920832c836e0a0d0a622c784f6490b995f32b83b58cae9521244048849120ed7⟩,
⟨2618,0x67441e20e106d032413e09d04582000c204101b806402200c,42,0x5758f951ee8575090f8943147457d411b0f3c1b5434942ee10000ee0488816803332f205ec46dc04332f7c65c8cb6196428342988b1e13d9242e657ccae0ed632ba5aa0a90922024424890b4a0ed7⟩,
⟨2618,0x33a20f1070836819209f04e822c10004101b8064022005,29,0x15a9193c393051d0079197434a4b4a12221b7010ccbdf197232d8659090e0a622c784f6490b995f32b83b58cae9521244048849120ed7⟩,
⟨2618,0x19d1070832413e09d04582000b604101b8064022005,39,0x1b487ca921f2a1057d440c048d0704171877c0a3a14c440003b80dca1ba60b401998ed632ba5e40bfe0db808665ef8cb9196c32c8657ccae152124404884912141a2c784f6490b8ed7⟩,
⟨2795,0x33a20e004f824011605b02c80dc032017,28,0x2b942c082c0992b1e783e1c2ee05420a7856a4a218e482e964000b1e13d9242e65b0cb2195f32b854849101221244836e02a1921c⟩,
⟨3230,0x197704582000b604101b806402e011,50,0xa2c00022bc4160471e8e4c1e7812e82e48c3414742988575941a0cb6336090e00000a7413a410985ea06661dc0911194e245658f09ec92171ba612c076b195d2f9636e021997be32e465b0cb2195f32b85484ca6994c244048849120ed7⟩,
⟨3288,0x674413a08b02c812406e019,28,0x2bc451606e980022828592c2c08d521c7a39307240f3c0b8617202e4922232c8657ccae1521244048849120db8283458f09ec9217⟩,
⟨2618,0x32ee0f9070827411605b02080dc032011,53,0x150831482060918800609f428e81280695193c09c06d78e4c00045160af105812bea16b4904122b0ee0488816803332f205f946dc141a1868336021997be32e465b0cb20a6232be657076b195d2a426534ca6122024424890a0a163c27b2485c6e98ed7⟩,
⟨165,0x1977070827411605b02080dc032011,41,0x18a02462633c27d145804a0029464f0e3d1c98127851c8f3c147416b4904077024440b4019997be32e465b0cb2141a14c4657ccae0ed632ba5484ca6994c2440488491214142c784f6490b8ed7⟩,
⟨165,0xcbb838413a08b02080dc032011,43,0x64b4c5395ca0a4c0008ad482501c98160427605d40bb435480528a620b5a1dc0b1e13d9242e6578cad0fa020000b401998ed632ba36e021997be32e465b0cb2195f32b85484ca6994c244048849120ed7⟩,
⟨2618,0x1bd704581840b604101b807c032011,9,0x41a023c35f06af06661dc0bdf17d2⟩,
⟨165,0x65dc13a08b02080dc032011,55,0x5948ae40f7431482b889188ddf175613e827b84f41eda0940a318aeb0c8a1a5451d05811ba63cf02ea05dc000456a4724174b014a1a0c2d6920824561dc0911163c27b2485c25802d0066661b46dc04332f7c65c8cb6196432be6570a90994d329848809109224⟩,
⟨165,0x32ee08b02080dc032011,29,0x136084c31b025005f213a832d80a508665f2cbdf197232d86590caf995c2a426534ca605ad244248909100770329c48ac1680333⟩,
⟨2618,0xd64846011604101b8074032011,16,0x26c109863604a00be427505ad0ee00b4019984332f9665c8cb61964⟩,
⟨2795,0x6b2413809004581740b204101b8070032017,50,0x5848bbc1eda3dd0b10945028b038f0c69190d1b4e2988c54927815d648702930695329a19709121209245648886dc0ed61e125e4078b187432e465b0cb205430a42379c001053c0a8456a8ad48da82c784f6490b8dc31b8a35486b08ed7⟩,
⟨3230,0x359210106081e80ec05e02c80f806e019,12,0xbb83cf07240b0b14c465b0cb20ed61e125e4078b0ed7⟩,
⟨3369,0x4001b80be05c028013a08b,10,0xc6918a328b048e09041222283458f09ec9217⟩,
⟨3564,0x35939d107e83e41b80da05b827411607a03b01780b204c01f00dc032008,37,0x81829041718bac934416145844919192232706290c97192c2b905910af08581197430d0cae0cd82a4248849121220241048886dc19642f203c58ad5141a193c58f09ec9217⟩,
⟨2795,0x359208b02e816408203700e006402e011,37,0x6421bd83db479e0dc41994177072414141a523278a0d0aeb1b8a370c6e995aa1aa4150829e00022b5235846d40de720004888b1e13d9242e12c0168033332d865902a18521⟩,
⟨3230,0xdebe5d81c008b03081780b804d0208044010005,12,0x12aa08ec38b807909421dc0b1e13d9242e12c0bd8983c⟩,
⟨3564,0x6b273a210006e02f816e09d04581e80ec05e02e016408203e01b8064022005,39,0x123477c06ec161437b065d0c9e324464b8ae385811ba63cf02ea05dc1c905050694877024440b4019980a51b705e40cb9196c32c856a8b1e13d9242e657061a0cd82a4248809109224⟩,
⟨3602,0x35939d1133840013a08b03d01d80c205e02e016408203e01b8064022005,38,0x5850ef832441234c9706ec2b8e50882c08cba1ba63cf064f05d41cce17703b8122227b2485c1680333014a36e0bc8197232d86590cae0c3419b054849101221244837b000115a9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨3564,0xd64e7444ce10005e027411607a03b01780b805902080f806e03200c8050022005,39,0x2ba824f0f3c2bac3a08c9680dc15e463407b69458285850507240e121bd830d066c05ad24443b5878497901e2c61b4cb9196c32c80008ad515a92c784f6490b9521244048849120ed7⟩,
⟨3602,0x99c2000bc04f825812008b,13,0x18ce28b03e1c90e10002442488800115aa2b5258f09ec9217⟩,
⟨2638,0x1ac9ce8e6884ce11808002f014008b02080dc032011,54,0xaa90e341c52515cb4a14821d7c3be07240818070428e46cd05da1e782938c8618b932344d0c9a2134b31a66348c6818ce0cae5160904122232bc65687d010001b706590bc80f16000456a8ad4963c27b2485c61a0cd80cb828e82199521244048849120ed7⟩,
⟨3634,0x6c8f4de1f008003e81e20e8070036019a0bc05c022c0f006102f0170082011,10,0x5d58f6d0e2e3cc42548770244460f0cb9196c⟩,
⟨165,0xd64e7444ce10007002f013a08b03b01780b805902080f806e03200c8050022005,37,0x717094c2ea477c0e32197432787b00dec0ee00b4019980a5307865c8cb615aa2c784f6490b995c324464b8ae385812a42488091092241b703cf02ee19641ba6175072415a9⟩,
⟨165,0x6b244ce11808002f011604101b806402e011,83,0x523865d0ede00f224a811b149c10301234bad05c61df05e60b6f16df1dc63d34b1495be2ba034047ba0d231a1836a46e30dc71bdc0294c9e9931325864acae385811ba63cf02ea05dc1c9050505270c3419b0197034a8e1232b85484321100024424890910122b0ee04888b1e13d9242e12c01680db81e2c5ec4c29997232d865902a184e90a420000109833315d628e821980020a78150829b15a9⟩,
⟨165,0x359226708c02f011604101b806402e011,20,0x16043cf02ea05dc1c90298805285420a7858f09ec9217086665b0cb20ed61e125e4078b0ed7⟩,
⟨2638,0x36479d10f804001d00e004582000c205c02d810407c03c01c00c8032011,23,0x17dc6e38abd0b081c5c46684a911543be023e847a091a1b5c3b812222ff860f0cb9196c2a4248809109224⟩,
⟨2795,0xd64e7444ce10007002f011604101f00dc032011,70,0x6809691040e55f811e8ef81eda3dd0692095517522eac5d60a4e1bce000091912ad01be13e827a04f124380940a2c00a50bd416b49040770244412c016803331e125e4078b17b10004657061a05c82bc456a8b1e13d9242e6290c5815c8324464b8ae38db81ba617502c08f3c0bb8392021997be32e465b0cb215212440488491215a9⟩,
⟨1318,0x6b273a2267080038011604101f00dc032011,43,0x13c452702501bbe2eac2930f6d0cb85884a0d0af915d616b43b8163c27b2485c168033314740008c5515c8324464b8ae38db81ba617502c08f3c0bb8392021997be32e465b0cb215212440488491215a9⟩,
⟨2638,0x8742000f9074036017c0bd05b82a412008b02080dc03c01c,14,0x7c3869514a01970a588bc828344000910922b244458f09ec9217⟩,
⟨2795,0x69bc4620f905e02e016e0a90538250112037,6,0xbb4975a264a530c52c11bb⟩,
⟨1318,0x1ac9ce884001c008b02080dc032011,89,0x92a117812ac77c16de2ec23b8ca5d93791f203a08bac935729385284a3f0aeb2438516052708aa31246320c97192b2ba013e879388cd2b90571caf095e20b023dd01280818157a374c61a0f3c2b5427e035788d80a7811a84f40945162017502e405dc000456a42930e482e9617a82d68770244458f09ec921732b43e8080004b005a00ccc76b0f092f203c58bf29853147436e021997be32e465b0cb21521244048849120ed7⟩,
⟨1318,0x19d10ce04001780a104580dc03c01c,20,0x2828149832e057d0cb01a541fa120824562dacb1e13d9242e657ccae152124404884912121c⟩,
⟨165,0xd64899c17808b01b807c032011,23,0x18e01ce8d52041a0814276000004a0023c05282d006661dc04f297be2fa465c8cb619640d5e2dac9ec9217⟩,
⟨2618,0x4780b603e010007c02c00e,3,0x18e01d0839d⟩,
⟨2638,0x353a0f106881fc0be01f,6,0xb6b0d011c901aec360195f⟩,
⟨3230,0xe1050822c038018,8,0xaa050509cb994e245658f09ec9217⟩,
⟨3288,0x353a1fe08003fc1ec0f105f01840be01f,5,0x16df1a0258a435d0dee⟩,
⟨3564,0x35920e004581780a003e00f804401c005,14,0x4aa861f010e0e8c3b80b6b2c784f6490b97b12fa465c8cb61964⟩,
⟨3288,0x34de1fe0f804001fe0f607883a01c00be04580dc03e011,35,0x6241bb0c3400f2334076f169119745604abd95702dbe34041e00dec0000083466c04a906661dc091117902fa46068cb9196c32c81abc5b593d9242e3920caf995c⟩,
⟨3564,0x19d108003801b00b7054822c0f007101f00e003e011,36,0x18683c9c0fe82f7000008f405483be119a22a845a0abd0dae1b54253048d17520ccc3b8122216d64f6490b97902f625ff0cb9196c32c83920caf995c2a4248809109224⟩,
⟨3288,0x34de2670ff07c02000ff07c83c41d00e004580dc03e011,4,0x19b05740ad48002⟩,
⟨165,0xce8899c2000f907403601780a904580dc038011,52,0x161215086e284fd1aa41c5c30f870d0d802eb07ba0cd809523be06f60e48193c02943b809e52fa460f0c3a197232d83d20c9e992b324464b8357852628b0634c91115aa000458f0c5219302b946590caf995c2a42488091092242b522dac9ec9217⟩,
⟨3564,0x6b240c205a01c0080032016,8,0x96413b02ea0d522f7c65c8cb61964⟩,
⟨3602,0xd3784001b00b7054822c0f006101c006402c014,14,0x79382f71868094025d077024445e40bdf197232d86590caf995c⟩,
⟨3634,0x1a6f0f804001fa0f1074033c1920b0,5,0x17662eb455e8ab61691⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨165,0xce8899c2000f907403601780a9048022c06e01c,86,0xb0116de2a6252dcbac949c1c6451f857596761e4e30d02e415c5045435700fd0d01284a3db400016fd24642e8006f84fa09ee38482820506147435986f6053a0af84e3472403f507ee10840529000066648203b8194e24562794bc817be2fa461b4cb9196c1e9062f0c98992b322a64e0c961922325c4870357852628b0634c91115aa000458f0c5219302b946590caf995c2a42488091092242b522dac9ec9217⟩,
⟨3602,0x14209004580a4038009,13,0x138d0af80fd421082d305c24000199994e245658f09ec9217⟩,
⟨3634,0x1a6f0f804001e20e8070032411603e014807c022008,18,0x7190d010dd8092025484720ee048885b593d9242e5ec4cb9196c32c83920caf995c⟩,
⟨3634,0x34de1f008003c41d00c9050824011603e014807c038018,13,0x138d0af80fd42108e32193c4000ca7122b2c784f6490b8e12⟩,
⟨4628,0xce8899c116037014807c032008,30,0x55e88cd0a04354845504f109ea20a4416025004540c1829083330ee02794bdf197232d86590caf995c2a42488091092240d5e2dac9ec9217⟩,
⟨165,0x67444ce10007c83a01b00bc048022c06e01c,40,0x271a15f01fa842108e423d071912140b8c384840400a50d5e1498a2c192231a66290c9719302b944000911194e24562dac789196432be6570a9092202442489000115aa2b5258f09ec9217⟩,
⟨1318,0x1420900458070030010,10,0x9c6857c07ea1084800194e245658f09ec9217⟩,
⟨1698,0x69bc2000f907883a01b20bc05b828412008b01b80a4038018,33,0x16152b9864e00d11920323e56f471906a20d5e1a542be969e276c220823904760a4c392064f121c24562dacb1e13d9242e5f94cb9196c32c8657ccae0ed7⟩,
⟨1142,0x34de26708003e41e20e806c82f012008b01b80a4038018,37,0x6d22b6650a469485502d3c4ed8441047208ec10842a618a0327a633cc6714580d441dc0911194e24562dacbf297fc32e465b0cb2195f32b80008ad515a92c784f6490b8ed7⟩,
⟨1698,0x1a6f0ff07c02000f907883a01c008b040016003e011,18,0x3600f740e28336025487702444277cba593d9242e3918c1e197232d86590caf995c⟩,
⟨2292,0x353a0f1074038011606102c014006201f,26,0x6748d011ee83db465d06ba0d8037b86b38cc71aa41c50389095b20001dc04aa963c16d64f6490b983c32e465b0cb2195f⟩,
⟨3602,0x34de21d08003e41e20e807003701a00c9054822c100058027013003e011,20,0x29be33bcbac8cb731d264b4c5e192032426490351193d244e4888cb2179032be32e8680995c⟩,
⟨3602,0x1a6fce884001f20e005e027412008b018807c038011,35,0x647c2548e1228405a7865d0c340946128424d8d3d11e836e0052922213be5d2c4aa963c1c8c3be077919642f20657ccae048d10304884910047216d64f6490b9224⟩,
⟨3212,0x34de10007c03a01c008b02c00c403e011,30,0xbb08cef1a02647c64604a3094212a469e998211e84888bc80ef8091a30d05000f3c32c8657ccae09df2e9639184aa963c16d64f6490b8ed7⟩,
⟨3602,0x28413009004580c4038018,52,0xe2e0f0c6e283a30d66185c35f0da119183cf0709183c2fa465c8779196c157a5e40cb208cd32be22a840c0e4632b81a54ca6856e0aa015f48001221244848803b8194e24562f285e4121c193c25544a2963c08e4123423d047d16d64f6490b8526⟩,
⟨3634,0x1bd7070022c0c205b01d80c403e011,16,0xe2e0f0c6e283a30d66185c35f077012aa2514b1e0b6b27b2485cbe9183c⟩,
⟨4628,0x67444ce10007402f012008b03081680b201c,12,0x1e7802946d18db813be6590caf995c2a4248809109224⟩,
⟨3212,0x14209004580c4038018,46,0x9db0c34014a126c64608f4242838c8cb90ef21df065b0bc81964157a657c4668e4632b822a840c15210d2a653432e138d1c2411f423d048d08e44884912122024562f285e40b6b2c7848704ef974b193c4f6490b8526⟩,
⟨3602,0xd3784001c008b01d80c003e011,36,0x19b06488c9e992e32561b28bcc0ef81d7a3cf05d48baa0d4a23a03658abe2b5227947890e462f201bb03b806af16d6277cba593d9242e5ff0cb9196c32c8657ccae0ed7⟩,
⟨3288,0x69bc2000f907883a01c008b04080c003e011,26,0x66c1922327a64b8c9586ca0d4a2eb0579963c2b522794723196c32c85e60376195f32b81dc03578b6b13be5d2c9ec9217⟩,
⟨1698,0x1a6f10e84001fa0f907883a01c008b040016003e011,20,0x2ecc5808ae595cf327064b4c9019210d4464f4c9892242b525d2c9ec92172f20657ccae1798⟩,
⟨1142,0x33460f907883a01420900458160038018,40,0x2eb25734a4e15bf14ae64ac3510cd8103011d891115a90a4c6590bc800a517902f28b1e17980dd8657ccae1521329a4880910922419181dc03578695243848ac5b589df2e9632789ec9217⟩,
⟨1142,0x19a307c83a01420900458160038018,44,0x2b7a5a787ba0c340d800bfc38a0ba9094c3be023b00a506662f285e4163c2b52149872306ec19181dc03578695243848ac5b589df2e9632789ec9217307865c8cb6196432be6570a90994d244048849120ed7⟩,
⟨1698,0x19a3074028412008b02d0160038018,53,0x16d0194632e86638de708b03dd0cbb849e1462280879e0476200048209139222179458f04f285261c8c3b58cae97900dd832303b806af0d2a48709158b6b13be5d2c64f13d9242e65acc1e186032e465b0cb20d5232be6570a90994d244048849120ed7⟩,
⟨1698,0xcd1828412008b02d0160038018,21,0xf3c1736160475d86a216d6277cba593d9242e391864f196432be6570a90994d244048849120ed7⟩,
⟨2609,0x19d1074822c0b0037,19,0x282424f0f3c0b023aec5b593d9242e6180cb9196c32c8657ccae1521244048849120ed7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨1142,0x668c1420900458160038018,40,0xa842a4827e8af70c421b5c24f0f3c08ec28c435f06a20ee0279464606af0d2a48709158b6b13be5d2c9ec92171c8c3278be917fc30786180cb9196c32c8657ccae1521329a48809109224⟩,
⟨165,0x34859d113384001d00bc048022c0c2059018007c038011,60,0x19de647c77194dc16140eb86808ef8197418e82998542094612982508d3d074628e805483be119a22a845a0c340dae20600000a00093c36681068f3c0d7c029490a03330ee048884f286af16d64f6490b89df1e245e40bd897d22ff865c8cb6196432be6570a909220244248906dc0ed7⟩,
⟨165,0x33460a1048022c038018,42,0x61a14ff1400127840c0f3c05fc160475d80a508ec2af470917e532e465b0bc8196432be3918cae15210d2a6534910922424400ccc9158bca17902dacb1e121c13be5d2c64f13d9242e14986460ed7⟩,
⟨1142,0x19a20608284038018,3,0x4e3432e057d⟩,
⟨165,0x50822c038018,10,0x2a812d92594029423b194e245658f09ec9217⟩,
⟨1318,0x33a22670748324116079,17,0x80810aa540475f0b6b27b2485c78919642f20657ccae1521244048849120ed7⟩,
⟨1409,0x19d113383e01d20a004e8244116037,33,0x19831df050b09080d2932f829887240a0032ee30d029315aa000456a4b1e0ed632ba3aec5500b6b27b2485c24f0f3c32c8657ccae1521244048849120ed7⟩,
⟨1409,0xce883e01d20a004e8244116037,28,0x3140486cc450a19241e3af861a0a002e9639302c0922216d64f6490b8f122f2065b024f0f3c32c8657ccae1521244048849120ed7⟩,
⟨1698,0xce883e01d20a004e8244116059,40,0x19742460a10921b2470628041e188a1010483ca808ebe1868349462c920824442dac789179032d85068b1e0ebb093c3cf0cb2195f32b85484910122124483930ba589df0b024f6490b8ed7⟩,
⟨1409,0x67441f00e9050027412208b,38,0xbb18e822c3464f07470f2228583e54b260a8d1b381a88ba589df0b0212785500f3c20002dac76b195d30c065c8cb6196432be6570a90922024424890a0d163c27b2485c75d8ed7⟩,
⟨1409,0x33a20e9050027412208b,34,0x73b021e0f30000015402991078054c42802f5101030d0a8f0ef42d58160475d833316d64f6490b995d2f205f94cb9196c32c8657ccae1521244048849120ed7⟩,
⟨798,0x20c01d00b805800a,2,0x18f0ed7⟩,
⟨800,0x21401d00b805800a,2,0x1900ed7⟩,
⟨795,0x5d02b815808a01d00b805800a,2,0x18d8ed7⟩,
⟨1698,0x1e40e607201c80cc064,2,0x7348ed7⟩,
⟨2560,0x10a01c80cc064,2,0x7370ed7⟩,
⟨2585,0x10c01c80cc064,2,0x7378ed7⟩,
⟨3212,0xf807803a81a40cc054,2,0x6ac8ed7⟩,
⟨37,0x8c811007402e00a0030010005,2,0x128ed7⟩,
⟨3230,0x36fdb51,2,0x76b0ed7⟩,
⟨3288,0x6d441e0070,2,0x7660ed7⟩,
⟨3417,0x36f9b4f,2,0x76a8ed7⟩,
⟨3441,0x1baad6383e00f0056,2,0x6b88ed7⟩,
⟨3602,0x6de81e0070,2,0x7668ed7⟩,
⟨3634,0xdbe6d341e0070,2,0x7650ed7⟩,
⟨3689,0xdbf6d3c1e0070,2,0x7658ed7⟩,
⟨457,0x3300e806c02e016009c014006,2,0xe48ed7⟩,
⟨3694,0xd6384a41ce064,2,0x73f8ed7⟩,
⟨3692,0x10681c80cc064,2,0x7360ed7⟩,
⟨3690,0x10281c80cc064,2,0x7350ed7⟩,
⟨3691,0x10481c80cc064,2,0x7358ed7⟩,
⟨3693,0x10881c80cc064,2,0x7368ed7⟩,
⟨797,0x20901d00b805800a,2,0x18e8ed7⟩,
⟨796,0x20501d00b805800a,2,0x18e0ed7⟩,
⟨3695,0x36f5b21,2,0x7698ed7⟩,
⟨3711,0x36f5b4d,2,0x76a0ed7⟩,
⟨799,0x21101d00b805800a,2,0x18f8ed7⟩,
⟨801,0x21901d00b805800a,2,0x1908ed7⟩,
⟨3777,0x1b2107c03c00f0070,2,0x7608ed7⟩,
⟨2173,0x1ac707801e40d2029,2,0x43e8ed7⟩,
⟨239,0x6d3b64211905400f00740300148074032005,2,0x778ed7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<102 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x8000fc01f003c007600e801c8038006e662c01b0035006800cc0190031006000bc017002d005800ac01500290050009c01300250048008c01100210040007c00f001d0038006c00d00190030005c00b00150028004c00900110020003c007000d0018002c00500090010001c00300050008000c0008000 else (if page<2 then 0x10001fc03f007d00f801ec03d007900f001dc03b007500e801cc039007100e001bc037006d00d801ac035006900d0019c033006500c8018c031006100c0017c02f005d00b8016c02d005900b0015c02b005500a8014c029005100a0013c027004d0098012c02500490090011c02300450088010c0210041 else 0x184030406000bf017c02f405e00bb017402e405c00b7016c02d405a00b3016402c405800af015c02b405600ab015402a405400a7014c029005180a10140027c04f009d0138026c04d00990130025c04b00950128024c04900910120023c047008d0118022c04500890110021c04300850108020c0410081)) else (if page<4 then 0x204040408000ff01fc03f407e00fb01f403e407c00f701ec03d407a00f301e403c407800ef01dc03b407600eb01d403a407400e701cc039407200e301c4038407000df01bc037406e00db01b4036406c00d701ac035406a00d301a4034406800cf019c033406600cb0194032406400c7018c031406200c3 else (if page<5 then 0x28405040a0013f027c04f409e013b027404e409c0137026c04d409a0133026404c4098012f025c04b4096012b025404a40940127024c0494092012302440484090011f023c047408e011b0234046408c0117022c045408a011302240444088010f021c0434086010b021404240840107020c04140820103 else 0x30406040c0017f02fc05f40be017b02f405e40bc017702ec05d40ba017302e405c40b8016f02dc05b40b6016b02d405a40b4016702cc05940b2016302c405840b0015f02bc05740ae015b02b405640ac015702ac05540aa015302a405440a8014f029c05340a6014b029405240a40147028c05140a20143))) else (if page<9 then (if page<7 then 0x38607080e081c0037e06f80de81bc037606e80dc81b8036e06d80da81b4036606c80d881b0035e06b80d681ac035606a80d481a8034e06980d281a4034606840d0019f033c06740ce019b033406640cc0197032c06540ca0193032406440c8018f031c06340c6018b031406240c40187030c06140c20183 else (if page<8 then 0x408080c1010201040007fc0ff01fd03f807ec0fd01f903f007dc0fa81f403e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8038e07180e281c4 else 0x4880908120824003ec08fc11f023d047808ec11d0239047008dc11b0235046808cc1190231046008bc117022d045808ac11502290450089c11302250448088c11102210440087c10f021d0438086c10d02190430085c10b02150428084c10902110420083c107020d0418082c10502090410081c1030205)) else (if page<10 then 0x50a0a10141828205020a0013e827c04f609e813c827804ee09d813a827404e609c8138827004de09b8136826c04d609a8134826804ce0998132826404c60988130826004be097812e825c04b6096812c825804ae095812a825404a609481288250049c093c12686500498092c12502490490091c1230245 else (if page<11 then 0x5860b0816082c0057e0af815e82bc05760ae815c82b81c220adc2e302b6056a0ad015982b205620ac015782ae055a0ab015582aa05520aa015382a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a50149829205220a40147828e051a0a30145828a05120a201438286 else 0x6060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f405e60bc817882f005de0bb817682ec05d60ba817482e805ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b4816882d0059e0b3816682cc05960b2816482c8058e0b1816282c4)))) else (if page<18 then (if page<15 then (if page<13 then 0x6880d0c1a1034106800cfc19f033d06780cec19d033906700cdc19b033406660cc81988330065e0cb8196832c06560ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8317062c0c5418a031306240c44188030f061c0c341f2830c06160c281848308060e0c181828304 else (if page<14 then 0x7080e0c1c0838006fe0df81be837c06f60de81bc837833140ddc1bb037506e80dcc1b9037106e00dbc1b7036d06d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a5034906900d1c1a30345 else 0x7860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d08a3a07400e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c30385)) else (if page<16 then 0x80a10102018402080210001ff83fe07fa0ff01fd83f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e407c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c4 else (if page<17 then 0x888110c2210441088010fc21e843c087410e421c0437086c10d421a0a39086610c82188430085e10b82168318085810ac21504290850109c21304250848108c21104210840107c20f041d0838106c20d04190830105c20b04150828104c20904110820103c207040d0818102c205197a081210202038406 else 0x908120c2410481090011fc23f047d08f811ec23d047908f006886cd047708ea11d0239847208e211c0237846e08da11ac235046908d0119c233046508c8118c231046108c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229045108a0113c227044d0898112c2248448088e1118222843b))) else (if page<21 then (if page<19 then 0x988130c26104c1098012fc25f04bd097812ec25d04b9097012dc25b04b5096812cc25904b1096012bc25704ad095812ac25504a90950129c25304a50948128c25104a10940127c24e849c0936126824c8498092e125824a8494092612482488490091e1238246848c0cc0122c24504890910121c2430485 else (if page<20 then 0xa04140428004ff09fa13f06f604fb09f413e427c04f709ec13d427a04f309e413c427804ef09dc13b41fd04ec09d613a827484e83310139c27304e509c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d509a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c5 else 0xa8615082a085400a7e14f829e853c0a7614e829c85380a6e14d829a85340a6614c829885300a5e14b8296852c0a5614a829485280a4e149429205230a441484290051f0a3c147428e051b0a34146428c05170a2c145428a05130a241444288050f0a1c1434286050b0a14142428405070a0c14142820503)) else (if page<23 then (if page<22 then 0xb0616082c0057f0afc15f42be057b0af415e42bc05770aec15d42ba05730ae415c42b8056f0adc15b42b6056b0ad415a42b405670acc15942b205630ac415842b0055f0abc15742ae055b0ab415642ac05570aac15542aa05530aa411d82a8054f0a9c02942a6854c0a9615282a485480a8e15182a28544 else 0x70416fc2df05bd0b7816ec2dd05b90b7016dc2db05b50b6816cc2d902430b6216c02d785ae1b3616b42d605ab0b5416a42d405a70b4c1694cbd85a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0e16182c28584) else (if page<24 then 0xbf817ec2fd05f90bf017dc2fb05f50be817cc2f905f10be017bc2f705ed0bd817ac2f50e890bd217a02f385e60bca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce0b9a17302e585ca0b9217202e385c50b88170c2e1003d066a2dfc2e085c0 else 0xc7818ec31d06390c7018dc31b06350c6818cc31906310c6018bc317062d0c5818ac31506290c50189c31306250c48188c31106210c40187c30f061d0c38186c30d06190c30185c30b06150c28184c30906110c20183c307060d0c18182c30506090c10181c30306050c08180c30106010c0017fc2ff05fd))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then 0xcf219e033b86760cea3b4833a06730ce424c033886700cde19b8336866c0cd619a833486680cce3cac333066532e6199033e86620cc2197832e865c0cb6196832c86580cae65d851986560caa195032986520ca2193c327064d0c98192c32506490c90191c32306450c88190c32106410c8018fc31f063d else (if page<27 then 0xd761ae835c86b80d6e1ad835a86b40d661ac835886b00d5e1ab835686ac0d561aa835488f40d501a9c35306a50d461a84350069f0d3c1a7434e069b0d341a6434c06970d2c1a5434a06930d241a44348068f0d1c1a34346068b0d141a2434406870d0c1a1434206830d041a04340067f0cfc19f033d867a else 0xdf21be037b86f60dea1bd037986f20de21bc037786ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e20dc21b8036f86de0dba1b7036d86da0db21b6036b86d60daa1b5036986d20da21b4036786ce0d9a1b3036586ca0d921b2036386c60d8a1b103618a4e0cbe1b0836086c00d7e1af835e86bc)) else (if page<29 then 0xe701cdc39b07350e681ccc39907310e601cbc397072d0e581cac39507290e501c9c39307250e481c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b07150e281c4c38907110e201c3c387070d0e181c2c38507090e101c1ccc687060e0a1c1038187020e021c0037f86fe0dfa1bf037d86fa else (if page<30 then 0xef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076d0ed81dac3b507690ed01d9c3b307650ec81d8c3b107610ec01d7c3af075d0eb81d6c3ad07590eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d0739 else 0xf721ee03db87b60f6a1ed03d987b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d187a20f421e803cf879e0f3a1e703cd879a0f321e603cb87960f2a1e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3bf077d0ef81dec3bd0779))) else (if page<34 then (if page<32 then 0xff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb865f43ed87da0fb21f603eb87d60faa1f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c20f821f003df87be0f7a1ef03dd87ba else (if page<33 then 0x107020dc41b0835106820cc4190831106020bc417082d105820ac41508291050209c41308251048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c40308051008200c401080110001ffc3ff07fd0ff81fec3fd07f9 else 0x10ec21d443a087310e421c4438086f10dc21b49e4086c10d621a8434886810ce2198432886410c62188430886010be217842e885c10b6216842c885810ae215842a885410a62148428885016f4213c427084d1098212c42508491090211c42308451088210c4210841108020fc41f083d107820ec41d0839)) else (if page<36 then (if page<35 then 0x116c22d445a08b3116422c445808af115c22b445608ab115422a445408a7114c229445208a311442284450089f113c227444e089b1134226444c0897112c225444a089311242244448088f111c2234446088b11142224444087d110e2218442888411062208440888010fe21f843e087b10f421e443c0877 else 0x11ec23d447988f211e223c047788ee11da23b047588ea11d223a047388e611ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca119223204638fb7118c231446208c31184230446008bf117c22f445e08bb117422e445c08b7) else (if page<37 then 0x126c24d449a0933126424c4051092f125c24b4496092b125424a44940927124c2494492092312442484490091f123a247048d891a1232246048b8916122a2450489891214bc2444488090f121c2434486090b121424244840907120c241448209031204240448008ff11fc23f447e08fb11f423e447c08f7 else 0x12ec25d44ba097312e425c44b8096f12dc25b44b6096b12d425a44b4096712cc25944b2096312c425844b0095f12bc25744ae095b12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094b129425244a40947128c25144a20943128425044a0093f127c24f449e093b127424e449c0937)))) else (if page<44 then (if page<41 then (if page<39 then 0x136c26d44da09b3136426c44d809af135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44be097b12f425e44bc0977 else (if page<40 then 0x13ea27d04f989f213e227c04f789ee13da27b04f589ea13d227a04f389e613ca27904f1998313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7 else 0x147028dc51b0a35146828c85180a2f145c28b45160a2b145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b143448a450c0a17142c285450a0a13142428445080a0f141c28345060a0b141428245040a07140c28145020a03140428044ff89fe13fa27f04fd89fa13f227e04fb89f6)) else (if page<42 then 0x14f229e053b8a7614ea29d05398a7214e229c05378a6e14da29b05358a6a14d229a05338a6614ca29905318a6214c2298052f8a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a5114a0293c6138a4d1498292c5758a4a149229205238a46148a29105218a421482290051f8a3e147a28f051d8a31 else (if page<43 then 0x156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a985528aa415462a885508aa0153e2a7854e8a9c15364af454d0a99153065dc54b8a96152a2a505498a9215222a405478a8e151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a else 0x15ee2bd857a8af415e62bc85788af015de2bb85768aec15d42ba45740ae715cc2b945720ae315c42b845700adf15bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb15942b245640f43158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8))) else (if page<47 then (if page<45 then 0x166e2cd859a8b3416662cc85988b30165e2cb85968b2c16562ca85948b28164e2c985928b2416462c885908b20163e2c7858e8b1c16362c6858c8b18162e2c5858a8b1416262c485888b10161e2c385868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e8afc15f62be857c8af8 else (if page<46 then 0x16ee2dd85ba8b7416e62dc85b88b7016de2db85b68b6c16d62da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b5816ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d185a28b4416862d085a08b40167e2cf859e8b3c16762ce859c8b38 else 0x17702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002df85be8b7c32ea2dec5bc8b78)) else (if page<49 then (if page<48 then 0x17f02fdc5fb0bf517e82fcc5f90bf117e02fbc5f70bed17d82fac5f50be917d02f9c5f30be517c82f8c5f10be117c02f7c5ef0bdd17b82f6c5ed0bd917b02f5c5eb0bd517a82f4c5e90bd117a02f3c5e70bcd17982f2c5e50bc917902f1c5e30bc517882f0c5e10bc117802efc5df0bbd17782eec5dd0bb9 else 0x187030dc61b0c35186830cc6190c31186030bc6170c2d185830ac6150c29185030986128c24184630886108c20183e307860e8c1c1836306860c8c18182e305860a8c14182630486088c10181e30386068c0c181630286048c08180e30186028c04180630086008c0017fe2ff85fe8bfc17f62fe8cc60bf9) else (if page<50 then 0x18f031dc63b0c7518e831cc6390c7118e031bc6370c6d18d831ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c491890311c6230c451888310c6210c41188030fc61f0c3d187830ec61d0c39 else 0x197632e865c8cb8196e32d865a8cb4196632c86588cb0195e32b86568cab195432a46540ca7194c32946520ca3194432846500c9f193a327064d8c9a1932326064b8c96192a32506498c92192232406478c8e191a322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c79)))))) else (if page<76 then (if page<63 then (if page<57 then (if page<54 then (if page<52 then 0x19f433e467c0cf719ec33d467a0cf319e433c46780f4219de33b86768cec19d633a86748ce819ce33986728ce419c633886708ce019be337866e8cdc19b6336866c8cd719ac335466a0cd319a433446680ccf199c33346660ccb199433246640cc7198c33146620cc319843304a338cc0197e32f865e8cbc else (if page<53 then 0x1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c1a5634a86940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a0d131a2434446880d0f1a1c34346860d0b1a1434246840d071a0c34146820d031a0434046800cff19fc33f467e0cfb else 0x1af635e86bc8d781aee35d86ba8d711ae835cc6b90d701ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d601abe35786ae8d5c1ab635686460d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c)) else (if page<55 then 0x1b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4636886d08da01b3e36786ce8d9c1b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c else (if page<56 then 0x1bfe37f86fe8dfc1bf637e86fc8df81bee37d86fa8df41be637c86f88df01bde37b86f68deb1bd437a4cc38de81bce37986f28de41bc637886f08de01bbe37786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e3738bc10dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc0 else 0x1c7c38f471e0e3b1c7438e471c0e371c6c38d471a0e3328b638c47180e2f1dde38b87168e2c1c5638a87148e281c4e38987128e241c4638887108e201c3e387870e8e1c1c36386870c8e181c2e385870a8e141c2638407078dcd1c1c38347060e0b1c1438247040e071c0c38147020e031c0438047001986))) else (if page<60 then (if page<58 then 0x1cfc39f473e0e7b1cf439e473c0e77143228007368e6c1cd639a83510e761cea39d07398e721ce239c07340e671ccc39947320e631cc439847300e5f1cbc397472e0e5b1cb4396472c0e571cac395472a0e531ca439447280e4f1c9c39347260e4b1c9439247240e471c8c39147220e431c8439047200e3f else (if page<59 then 0x1d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb41d663ac87588eb01d5e3ab87568eac1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a8e941d263a487488e901d1e3a387468e8c1d163a287440e871d0c3a147420e6e1d063a087408e80 else 0x1e0a3c107818f021e023c0077f8efe1dfa3bf077d8efa1c24336077c8e691c643be077b8ef61dea3bd07798ef21de23bc07608eee1dda3bb07758eea1dd23ba07738ee61dca3b907718ee21dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed11da03b3c7670ec91d903b1c7630ec51d883b0c7610ec0)) else (if page<61 then 0x1e8e3d187a2849e1e883d047a00f3f1e7c3cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2a1e523ca07938f261e4a3c907918f221e423c8078f8f1e1e3a3c7078d8f1a1e323c6078b8f161e2a3c507898f121e223c407878f0e1e1a3c307858f0a1e123c207838f06 else (if page<62 then 0x8943e107c18f821f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db07b58f6a1ed23da07b38f661eca3d907b18f621ec23d807af8f5e1eba3d707ad8f5a1eb23d607ab8f561eaa3d507a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d2013f0526 else 0x1f8a3f107e18fc21f823f007df8fbe1f7a3ef07dd8fba1f723ee07db0fb51f683ecc7d90fb11f603ebc7d70fad1f583eac7d50fa91f503e9c7d30fa51f483e8c7d10fa11f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f911f203e3c7c70f8d1f183e2c7c50f891f103e1c7c30f85)))) else (if page<69 then (if page<66 then (if page<64 then 0x200a40108019002200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd21fa23f407e78fce1f9a3f307e58fca1f923f207e38fc6 else (if page<65 then 0x208a411082190422082410081f903e207a40f081d903a207240e081b9036206a40d08199032206240c0817902e205a40b0815902a205240a08139026204a409081190222042408080f901e203a407080d901a2032406080b9016202a4050809901220224040807900e201a4030805900a201240208039006 else 0x210a421084190822102420083f907e20fa41f083d907a20f241e083b907620ea41d0839907220e241c0837906e20da41b0835906a20d241a0833906620ca4190831906220c2418082f905e20ba417082d905a20b2416082b905620aa4150829905220a24140827904e209a4130825904a209241208239046)) else (if page<67 then 0x218a431086190c22182430085f90be217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae215a42b085590aa215242a085390a6214a429085190a22142428084f909e213a427084d909a2132426084b9096212a4250849909221224240847908e211a4230845908a211242208439086 else (if page<68 then 0x220a441088191022202440087f90fe21fa43f087d90fa21f243e087b90f621ea43d087990f221e243c087790ee21da43b087590ea21d243a087390e621ca439087190e221c2438086f90de21ba437086d90da21b2436086b90d621aa435086990d221a2434086790ce219a433086590ca2192432086390c6 else 0x2288450c8a11141228044fc89f113d227844ec6cc913a227032b089b9136226a44d08999132226244c0897912e225a44b0895912a225244a08939126224a449089191222242448088f911e223a447088d911a2232446088b9116222a4450889911222224440887910e221a4430885910a221244208839106))) else (if page<72 then (if page<70 then 0x230a46108c19182230246008bf917e22fa45f08bd917a22f245e08bb917622ea45d08b9917222e045bc8b7116d22d845ac8b5116922d0459c8b3116522c8458c8b1116122c0457c8af115d22b8456c8ad115922b0455c8ab115522a8454c8a9115122a0453c8a7114d2298452c8a511492290451c8a31145 else (if page<71 then 0x238a47108e191c2238247008df91be237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d791ae235a46b08d591aa235246a08d391a6234a46908d191a2234246808cf919e233a46708cd919a233246608cb9196232a46508c99192232246408c7918e231a46308c5918a231246208c39186 else 0x24064808900920023fe47f88fe91fc23f647e88fc8d9823f047dc8fb11f523e847cc8f911f123e047bc8f711ed23d847ac8f511e923d0479c8f311e523c8478c8f111e1330047808ef91de23ba47708ed91da23b247608eb91d623aa47508e991d223a247408e791ce239a47308e591ca239247208e391c6)) else (if page<74 then (if page<73 then 0x247c48f491e123b247448e491c1974246e48d891a9234246648c89189230245e48b8916922c245648a89141227000448989129224244648889109220243e487890e921c08d8486c90d1219243065f06949217123c485890a92130aa24848908920f0b024838906920c241648289049208240e48189029204 else 0x24fc49f493e127b24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b24d449a4934126724cc4994932126324c44984930125f24bc497492e125b24b4496492c125724ac495492a125324a44944928124f249c4934926124b249449249241247248c4914922124324844904920123f) else (if page<75 then 0x257e4af895e12bb25744ae495c12b7256c4ad495a12b325644ac495812af255c4ab495612ab25544aa495412a7254c4a9495212a325444a84950129f253c4a7494e129b25344a6494c1297252c4a5494a129325244a44948128f251c4a34946128b25144a249441287250c4a14942128325044a04940127f else 0x25fc4bf497e12fb25f44be497c12f725ec4bd489c92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b3896692cc25964b2896492c8258e4b1896292c425864b0896092c0))))) else (if page<89 then (if page<82 then (if page<79 then (if page<77 then 0x267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f263c4c7498e131b26344c6498c1317262c4c5498a131326244c44988130f261c4c34986130b26144c249841307260c4c14982130326044c0498012ff else (if page<78 then 0x26f84dec9bd137926f04ddc9bb137526e84dcc9b9137126e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ad135926b04d5c9ab135526a84d4c9a9135126a04d3c9a7134d087c198c9a6134b26944d249a41347268c4d149a2134326844d049a0133f else 0x27784eec9dd13b927704edc9db13b527684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd139927304e5c9cb139527284e4c9c9139127204e3c9c7138d27184e2c9c5138927104e1c9c3138527084e0c9c1138127004dfc9bf137d)) else (if page<80 then 0x27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee27da4fb09f593ea27d24fa09f393e627ca4f909f193e227c24f809ef93de27ba4f709ed93da27b24f609eb93d627aa4f509e993d227a24f409e793ce279a4f309e593ca27924f1c9e313c527884f0c9e113c127804efc9df13bd else (if page<81 then 0x287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe else 0x22e251f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828cc5194a32146328c45184a30145f28bc5174a2e145a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a21944228825100a1f943e))) else (if page<85 then (if page<83 then 0x297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c027f14af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f else (if page<84 then 0x29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be else 0x2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe)) else (if page<87 then (if page<86 then 0x2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559c3ca15662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e else 0x2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d) else (if page<88 then 0x4fe57ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd else 0x2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc)))) else (if page<95 then (if page<92 then (if page<90 then 0x2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c else (if page<91 then 0x2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c else 0x2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc)) else (if page<93 then 0x2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fc else (if page<94 then 0x2ef85decbbd17792ef05ddcbbb06a42eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e else 0x2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217812f005dfcbbf177d))) else (if page<98 then (if page<96 then 0x2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf else (if page<97 then 0x307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff else 0x30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b30946124c241847308c6114c22184330846104c20183f)) else (if page<100 then (if page<99 then 0x317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f else 0x31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf) else (if page<101 then 0x327c64f4c9e193b327464e4c9c1937326c64d4c9a1933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff else 0x32e465c4cb8196f193c3564cb7196d1cfe65b0cb5996a32d239bccb4196732cc6594cb2196332c46584cb0195f32bc6574cae195b32b46564cac195732ac6554caa195332a46544ca8194f329c6534ca6194b32946524ca41947328c6514ca2194332846504ca0193f))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 56, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6520) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6515, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank55234) j)) : ∀ i<6520, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
