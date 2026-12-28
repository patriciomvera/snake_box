import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
    let pair : Nat × Nat := if page<102 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x1404081d0705032eab028b30027e4f0908100904019d0c40030d0315070201c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c190403019d2f32a90b0c044421140c0a022f8501eb04400c307f090107201f0c031c0f140d0f050303c520020518031d0704042a03061201020c07031b02a201d920010f040b0909025b33a10401a4040c030306090203b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d060330f948496f09010211080301b55b34ed1112130b0d080302bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e051007040802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050131ba1f200908703c070104b43284380c022806016e0c020424050103a938040321050130a303b357201d050133d001801a030102e9019e328f180809372024190a010c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d11b010209040c080101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c201025b200183051305020402040300,537) else (if page<2 then (0x1801023001031010020208010233e5091728030185060331c6041721070f79070333e50642030e7706033c01031c01030c01032f8502b301e11e080408070103db2fb103a3105420180702110e050c140b0d070230a403e121120e150807021b02bb1601b119100f070330fa01b608043607090106080a03260a09080405039b0832080715030507090106010102a101a916320107100313090233fb01b601073a07100f05090133c618474004023c0102039d300c03240502328c08670303202002021c0102300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020d0210010e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12040735b90210010707060301e007090b040401bd01d70713040501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf050a12010e11300c0236d7032404282506023484671040392f060304872f8603b240280504049d2ebc03ee100f071a071907210b0201c0300f031e0502318a018040200404318a0180411f1805032eea1b02bb166a402010180902070802022a0a0903090903378a0425071503050700,510) else (0x33fb300801c7040301af0848030301e333c620205009112e080301cf210b0420050334a601b730030401c0271803035b019d329b7c11050332c701af0f030534ab0186020635aa07083a040401af1138030402a301af1237040401c03008030401c1300707040336f22d0b04180502018732ff38019f09110e082109032f8502bb01c1030636ff0108061910060333b62f091728034620080502bb01af14030602bb01c0031d04054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f1111080301af11200110050301c1061910010e0602019f1c44030333af01fc0d375b200604019f300c24040334e8251f030303c51b020437241b0a0e0c060301c0201c03040301e11c02041c0e1b010205033a03d61a02010c060201fc030309040204b52ebc1c03a90188050301c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301b632f5306e3a0504019f2138030401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803378a010603c0010603bc042510040331863b040801991c0c030c090101c020100304019f2127090f0503080425110709030c03090a0101e02f32a5570801910843080201e01008073c0502380102202008050400,518))) else (if page<4 then (0x19f22020501b70a200304018e1130030533b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18040436e3380505120106070204872f8503ea0c38050336f60c142404032d3488716c020a070c04090237820c2c0202050236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e08100202420a0201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a026237070708121a02040121020f0d010201f72f8502b320600187070233e31a1050040230871b028301804e12100146090233fe07020e040501a708020707020f070334b30186020635b20712010e050301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0802100f11270b023192743b18040432c51b03cd0214100807191f0a0236da0c44030336e605300f1c0c050700,587) else (if page<5 then (0x3860d01021906071108070a0231a93001873a080624070101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b02151e13090236da28020636fa081904060e1f07012d01f931866f1c042c251c0902318a018008391f1806024330df7a064021060331850185241802021c0401170a02019d5b30e672020c2f180f0a100b02318a018040200f05035c02fd31d9780f19170a0e0903328a0e1808060c171107091b0b01318a01801f2216221a070136de180c0c2c050236e313090314050301bb140204601f03060b0c240702000636eb3c03100402038c0441060e07060236da25033503180601039538040612030315080132fe7c04600748060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d05022008781f040301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e12030333c6112f0a0707031e08100609081b0204011e120236d70711112e05032d33fb01b7030533fb42025a19050533f9300186013018060301c00120030410570a4f270a0e07032d35ae45030401c038020436a05f210707050301c039020401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb018821170714050b00,565) else (0x31865b200838061a0702318a0180083817050232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e940412806022fac028c183f18110e321808330b0131b87a060859050201f92f8503b3372a05023293441b1204025a31952020210f30070331b87a0640170a060204872f8602e940040431b83720206901320701038c0c090329050436f2010603a410020510038c1c09031904062d090101f730cf018010313706023192740c2f04042f853f02fc260905040c0c041804032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b04190902319360206711050231f320700804024331d9021c1f061a0a072b0a0101805b150c030917070236da301d0328050103ad30ce3017100801a0070230a502f160123e050232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c20060234f10807051b05021f01402830050332f003a64107142406032f8502b30180030531b87a064017050331b80180400116050301b728081804023485120807110f060201c11e02042e33e77606041706042d33f901af0508150e070401ef010801bd2001b608120807120e090230a402f1017930050302a301af30030401da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050433df01f8020501c01f0811040302850804032d080724050900,591)))) else (if page<9 then (if page<7 then (0x201de020e020d0504080210260201c601090608030d0f0b1024020206110004872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c1304032ef1029544201807030c0d1c0a0235a9083851040335d5404504080f5c070102b343020402db1b3d41040232df02db16422819060201b632fc2040180f13070202f63d380952050101b42d5a2f338c08403d06510a0102ba33bd1453245006012e2d30fc03b33806064f080133a31812025a18040849090132f3041d137b050236da15020433af01fc0c181b4d0c070436e303090318050236e313090308050207080309150306022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa04018301072107022d34b2042054111f070236da0105038c0c0c030335a60b010705050336da1104031c050235a9083860040331924f10150338060333a34f0c10180502028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de010503941d07030336e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a4180403113f06012ebb02a7287c0408100f30090231865b20083d1b3c050800,571) else (if page<8 then (0x30e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d101070387010702ff40201008060107080002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e04061001d01707010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101c02010080703060101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120402060f00,485) else (0x2e901f831eb3b1918060402eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a060201e0308702a601a313130642070c0903090d017a0204080554270808010a290609060516070201c020100f0306060101ac29040803041d070230e60180402010050303d730dd2702601e0809340d140b02019f28082104042d31fd018e11411e010925410a055b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080330e601c020110e050301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070234b37e08320107071f080201c0011f18040401c02117070403018e3217220404018e32201801060f02080900180802021e01030e0103060240030102a301c11e190722060120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05021001e10707090712070130010220200202100102380103180802021e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d060101c0200717010e06020180311106080a0601380102180102101002020801023e01031e01030e0208070400,466))) else (if page<10 then (0x32db01913f030707070504180a01318a01800d3339050234880180570a18050236bb040d0b49071117080101f82eac03b3180f0709182b160a0133b82f1041055b060301b531de01f0070e1925041207130b0230e60180053b2310060231e628180f14040903080230e60180053b200504328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a70a0e0a073007022ee91d02b2776226060204872f8503cb3f1117060234a6019d1a3a0404019f1111200e10060232f004aa0d070907060235f6562a2a18050302b301c020180106060201c01724041105012d32eb018e2f3b077f0807050d0f0c01338d03944f1e120e13070201b22c040e050e060201c0201807030e060131bc03ee0f022c040f07045a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a1006020e0220190c04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060131d903ca07210f38060201d7190f030233060230e002cb20510f0729070201853c021d1f050230a102bb01c00f210503019d5a2eac02bb01c0160a1008030199040b21041d06046001900f091f1a0f0f080201c0011f030532dc01c0160a10010e070201853b2112040301b730850482290408070c0c09080b00,625) else (if page<11 then (0x1e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b0602029033cb7c07210f110f0802039b043e030334b365193b040301b5019d31e17e38030e070230fe03d20f3a040301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d20f3204042d31d602a301c0040533ef0711030530a402a301be0230050402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c0300807031e060132934030080c05022d33a95001a807210f20080333ae297738040433ae29018827040401b70a2618040335ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a7080623040501af30081104044e2b0190030501c030020501c1010633c6404510052f0605019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c0300f030401c038020501f0080703021c060130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb0180402010060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a0707050418080b00,539) else (0x35af722909040536fb041724040f06012f8602b277094044060201c12e0907050a060133ef0f07120f191f070201c0270a030401b70930010e050334a601af1127110718070201f00807030213060235901d04387f0702180f090236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d0203080542030210100202180103080840030120023e030138082003012d31f11302b4110f121806080a5e0c03400103041c0240203e060308021e030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d07010838020262010320180202300103101002023001031008080301400103200206030120100f077d050220040202020204030131b108473f0402201f0202300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e020807080233da01bd230707020b0441090101e010020501e30d0807033e060133fe0712030501e010020501e10f0807040301e010090605050201e0100f03023c080700,430))))) else (if page<18 then (if page<15 then (if page<13 then (0x2ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090135f6018023021d02070206090201c020100f03020c070036c6010134e3010133b0010132bd010104a60101049201010180010136b867020130010124010122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020032dc50301f283f060103860d010202033030080131f3120e3e3a260601039f290204032119040f24060103df010403da010403d7010403d2010403cf010403cb01040c02225004040385012120040c0603300403050222060101c11e020f0f050201b728080a0e0502039b2907090805020187339f380186210811070336ef1008071108060333a75e3303042d33f901df030535b1290205339f38018621040501c01f020536ef1008071207071f080101af121e120e050330bd02b81e01402841070401af30081107051a070101e0130507052b060233ef0f071208071917080230a403e102380710060201c0012e030432f004b7020536ef380709040301c03305070f0a0600,460) else (if page<14 then (0x43c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e070133d1600b120b0502027e6010020d0603018060100c03050302bd60120306028e01801f020a020109080232d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b02403641009020405170a0236e60c241421050103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad010603a8010603a5010603a00106039d01060398300c0309050202fd31d3018104081a1d110203180b01542b030608030904140901348401bb0b152411060101c0201c03030e060130e11c02d2019f031a1c03040d0a0133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020433ad01bb25030501c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e021a020109080c0900,470) else (0x202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a010180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e0301400808030131c6011a031f061276040d0a00,448))) else (if page<16 then (0x19e2f85038a100189050202be32f3180741710602180a5e030233bd09681804023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070130a20390030710046e060a0e0a0131e1010431c320200185040231ad0c7403020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041156f050301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a0108010201bd4101180401201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc023133020186020f0900,412) else (if page<17 then (0x33ae29018f2003061b070230df03d10408070c060236eb3c0309070502400103200402025b358b665418050332d001db1012040333b82f10083e5b110703379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d01831728060204b531a51c0452540603018d12182a0403018d33170a1e05022f8502bb019f241d17060202e932d6018d0b490505018e1b0c2607070710080233af010340010320080202019f300e0a180503020602020401030201914d030a12020408090101bd12111f0905060101bb14111f090502018d33201f050311070030a302da40080199050131ef400191030132af010331d94002032eef038a20080189050131e601025b31b9018003012f851a0380081f050231d3250b151b040f7a080131ad3f017904012f8501bb01af141d280602318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb0196193128017709012eef03aa08137605012eef02ea404604022eef03aa083e4b050101e001f831a60304290713383e0a0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a040233a53e5403022f33e2020433d60d431127050132ae01801f08194808200801038a10086f0c050301c0300f03021c060132f4386554070719100800,536) else (0x19d3390020432fa010432a967070920050101f00f05051e050330ae38018005231008071909024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090232ef0205030e312c540803359812073b040334d438651a3a0503019d1212300e050234e90103400103100103019d339702043381010432910186020408783e09080502368f3d2338040301b623182004032eea02bf019d0b410f0707020206020201c0300b030304041803010f0919110f050336f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a201042eac03b337400402103002022f850104432eac048a030330b801c00197030320200202200103101010030132bd61020c09085a061f0504380c0232bb7010124e1f090137090233946d13601f03150703018060071805132907025b5b02a52ebb02e640290e29081b06180d026e2f8502bb6858050402a13220071701153a20100a0233fe071a030536ef180f18040302e9019d5b3285091816110803309f01a90f300a0e060330b61801a83f0a0806090f090102e901cc3281080e0b4918080232dc01af180f0a11060240010320020e030132d05c643e0d050132de01851a280f1d060201c00f020601c10e3003061b0c110800,494)))) else (if page<21 then (if page<19 then (0x50741c1f030e20100f0a27241c0d0336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080301e00b0218041405070333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b0902328f201030061d02051e090231a769772010050201e32d34c7071148060360019b042216210707024028170505180605080101be1d021c010207070201c02018070302140700368f01010180010104892fd901c91f0c05070f1a19274f0c011b02d1018903031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06035a34a20f28201e2a07031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132c51b02ce7c10201030080132ac245b2008194926080133c401032e3380061277050233cd010333ae4f02033398010432911802040612370303019d2f8603ad022b40060233986702033010020233ae06126e040333e351020333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab070920110500,481) else (if page<20 then (0x36fc010701be0107241d030912050301bd12110f0f0109070101c0201e010504060132f901b221030334e8072218070502018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e0101100101380802010402060301308601e01c157205023288127103023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0132ef01020c212010160412140803410e0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c042407011d01893209040336e4010534d4010503a10105039137020432fc7d033404045e019101f807050c2c070407061b1c040401c30402180414060236e33903011305020395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e0709140800,428) else (0x180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070235901b7e070708121a07090301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280a050108080232f11b03d21230070713080101804038030401804137030401a907030e2a07060301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b0109160800,431))) else (if page<23 then (if page<22 then (0x1b90720190602060131b2018040271d011907002f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef02f043030230a3038a02022505022eef03902303022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a201004022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a307700502019d329118106705022eac03a31027040303a310081f40050210081f3010050233c511081f310f1907012f85028b43250b370e083f0306080c0230fa5f202021050530b765202003183f0a07180a01018a31d502d2380199050230a303a317086110060131e120018503023288010431db047c030201f7319f38060e700602160103308601052fdb01fc156f04022eac02eb48572005060231df40037a0403401073030301c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a020103180700,529) else (0x32f70187161a0402590e20030302ea33bc1f310718060234b3770f131628060132be0e03773927060132c40180402707050232ac01b0103f030202210801329118020333ae06126f0402400102082002012f8602b201c10e111f0601348818103060050334ab087016092a060201ff050d1e0403318a018d2a1812050201a0070a07200503318a018d330f080a060202be32ce2e10511f32070301f631b2018d020826230703048732b2060805301d070802021e020134a2202001801018060102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef070f103105025001a807121e20060201872d31bc03a6483818070210010235bc03072a040330fe03d241080403580706540707060232c401e70a08061006010830481f07120f070132ef01032eef03905a030331d9023b400402083802022f850104432eac048a03032eef03bb4f030320200202201808030101e00f1003021329070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f111008022f8602a3101c018b1d2b090709016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f2305050133b101b704261a05020180403f111305024001032004020201c02118020405010180601f060b3502190800,517)) else (if page<24 then (0x36dd0106039e0106039b010603921c02011130060134d4350321040136dd0105039f0105039a01050396010503920105038f0105038b3c03091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e031b03031a080033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070130a502d2083f50050201fb0411074805010232cf01f807110e06025a33d7790807090741080134af1301870302028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e030333e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040234c2087803030851271f28190600,419) else (0x1e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e30050230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c020101811a0600,418)))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then (0x20010304100202020e0202080830030133ef0140441127060133a12b40121a240602038c0b060605202407014001020420020133cd7c010b08301f070136d703221d031e060131ce01bd0a4651121107011010020101cf102003150c0601028e34be23073107050708012020040301018061021c03063803080104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f60300304338f60260a072a06026003031903061a031c090236cc2d030e0f02050703038d0242030436d8023f030418060236d7251d0e040334c2550b1f09080f030608110b024001032002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090131a2421e070e050231ca201807030b6f070131ca2018070e036c070101e01c03030638060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e0201801b0400,479) else (if page<27 then (0x20010302100202040c020208083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d23070201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070132c72b4c0917050136da22020501091b1d030913070133ac0908552a09081f1209013192740c052a110719080232f10e224e30120e070232ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d0401328c084f0303202002030132bd6f20044d1f093808020180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040101c03f020501fe0105040810060134b1100f0301039023084f20031e0700018001012d33ad01fc0c03444c07031c0440030103f0010220010304023e030134d66b04073905012001030408381d0400,498) else (0x180403f0302040602019d3191018040450318070134eb3f080801b00503018041023c0a0502018040013e040433b301ff21213610300505170a0135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230a102bb01802f18050330e60180063d0419060235af3c4738040301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f3009050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030601c31c20030605030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050334eb420201bb04042d34e93f08380180060402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c5738200a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070201c10e3005050e090701308501f601f1182711070504200a000180010133ac20520303339d0f090117061a220f200a025b33c5086d040335d81e384704031e0240030120010302043c03012001030208381f0400,542))) else (if page<29 then (0x404002022f850104432eac03ea030330a3039a08480403020437030332880105020c0204328c082f0303202020030102b1261909080503019d309101c046030770070234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c0202080810030113381070040233840847090847190721090032e002da10176940060102860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070132e6018f0838111f09013709010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f09010707020180601f0309053007010180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101b543319742021c3007032d33e960220e0706020180601f0a080629070132d903fe0f030d06030909260a01018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c070130c0743b141d07180a4c090235f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f0602432fe001dd4f0a271a150a073f050418200f00,533) else (if page<30 then (0x1f82fdd01ba261c02017a080102d0182a067805012ef01902b12821071709080232b801037131b102032eef02f04303032eef039023086f050102f310020d0207086d08016a0101018b01c0182718050427041418096706014302a50915202202090d660a0132b80103432eac03b303032eef02f043030333ae2802032eef0390230303028f31c1180b2d113707022f850104712dfe03bb03032eef03900204052b0203328a01042eef03b3020430a402f043030428082f030231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11e321111273f0a010180023e03010180010320043c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040231ef200a1b0312060304080f200a1b03080a090332b809084620210600,419) else (0x7032a0043b0408074904140a0230100202300e0202380802023801030801f702051a082707030806020301030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d0807032607000180010150010108010204400201202002011801011401010e010132936e0c090401400102380802013c01023808020232c60b490707050204042503002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060202cd3e050330050401b70a260a0e050201af12020501b70a300707050235aa1237010605060101c0300807030224070001c03f0307040302ca4302043f03010607018f06010180010101f83197053d027b210700,410)))) else (if page<34 then (if page<32 then (0x1cb30a901c0032e303f070201f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080132fd4071030232911868030201b433c30c045905022e70329f205118060131fa1076030232a302046d040232ec3f050507100103025f130b0133b209710303370920510612060131de019e610654050207051c170a1e080a500f0a0130c702b30130070184060233ad0704057b050233b80104329b0e7203023384101a25630e060131fe01c828010e090315160a080b0132cf30100183040233977902026f32aa20590605012f31e030100185050232d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002011001020801020240020106020601051c2107012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f02270700,425) else (if page<33 then (0x34ab010433de4f070908050130e203e7070841050230a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030133d9018a2e0b040240010310040429040035b1102001a104012f8a02b80335030403018f080130a102da400302018731fa020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080132ec3f0604170f02670801339001c00f210f0366070133c6010332a91d020230c101f007080663060130bc018801b147040431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a096009013288380401050203190c015f0b0133c6225e030101e15b7131f01008081031070809400d01329010043d093f060101f0080703040602060103023c07015a33a026182f1029280800,507) else (0x33fe010435b1010534a901860107040301e334ce09030433a10291305602060140080110010308023e030110010308043c030132ac0180471838050131df019f11400f060b2235090132bb0718030332c20810030332ee10305709050333ef070f0207073107012d31d701d201f90621060234af020c640707020612090235a3070708040e2f070135a3070f12012e060135e301032d35b8020310010308010301e334dd020434850104358c010533d70186020435b1010503970801200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f182004022d33a901f807051c060335aa080910171806014001020810020101b632f134480721060333cb04086a061018200f090130ce018f100216093107022d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f370908290600,452))) else (if page<36 then (if page<35 then (0x400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b0401349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d70187040202be32f408285f050235b2721d030235d3010334b3010433d7771003022d35b0020331d90187020334dd01820203080802022e3584080186040333a75e020334d001045c018734ce030433f601045d34b102050377020401b633a54f0f040334b3010533cf087e030435aa0708030334d8070140290500,397) else (0x180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad023c7f04034330b701a2021c050431907f20081905042f9f01f1651d071e080a080530b85868170a1e1101073f0a03018041023c040333cd450f0a13123807030e0901090e0f0a070201b50c1e2505050234a77c0708070218180107300b00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00f020401fe01091820050132be02087d040232c2142b0c0401338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d50478081205142008011b01d12c047c5010010f040a0109192d0f00,456)) else (if page<37 then (0x33c637300709050101800103400808030134a220204838050301f9328f0302050e031509281f0a06310e0031f3120e780401339f1d1040110f09070201f00f03020438060132ac0180471831050132e102d10711090404301f1011300c015b33b301f00708050433b301f00906031e060201f00f03021c05022d33f82b027c0f06042d33b101f1020c05040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f106080a040301f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f030535ab027c020d09060435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d07012ef102a138080f21070f29180a0231ff01f00f031e050333b301f00e01051c060331ff01f30c030618060304e131e60523100807070201e332d701f00f0a1806070201f00f0c18041906011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f040234a5021b682117060201ff030607110f060202e833f60810180811070132f10e224e220e120e080101f730e1019f0838110f092e090231c211102f221602020716160a0c012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f05040180430c300404048931e1045c040534a50c6f2020030607021c028a01c12e13020408300900,602) else (0x31d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac35050517481710080118181f310f0501018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca300709310500,425))))) else (if page<44 then (if page<41 then (if page<39 then (0x19d31e9101a150504101a070e040401a33f070710050302b803152a040501cb38071704043c01071e21070704053f070304090712070201b7182603057a01b71b230a050401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d01818080a0e1f490b0901338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb018d02200e3b07080201804f20090601053208000180010133be02047704012fa002ba3505050e096f310900,511) else (if page<40 then (0x36d802041e040335aa2020500a0c1d0702420180360710020f1a080201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a30201960265020c080335901b027c0e050435a4020b0136050235aa4048030436d70106030436d703041e2005025c33c6211f51171e07020404020130a303a317085005024001020802020135a303040f040535a307050a02042c070234a77c0708090d23070233c060020634881810030534a20f013069200137080004b1010133b601023388010232cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060231b601f80303120d060232f94307090763060101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f51506010f060231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f060102b2232005110603070a560a016b01f50a0e03010f0c54090102e707070703100603101a070707030d070408102b07110607030e520a0101c0380601052b0602018701a60f08200a07070a180a0201c03b03011c050301c03f110502041451360900,536) else (0x35aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b072106022d35a4060819050234ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a02041d07012f8a02b81103356706022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f120601338c42061f38050271308901a2020c100f300802339640191602081f07022d33a50601f9060813070301ff0e0a091d050201ff0e0a0c1a050231b8220e270307050207222f0b032d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e050333cd01831809040301e332cf018078180e0217080234a50185180a1605023485018006731e0c14070232f102047837050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e03102007370b00,538))) else (if page<42 then (0x1f807050c040335802d0183030501fb04080911050201f9020421040334a240480f12050318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073005020199070f030401990707080120060233ef070f10040301e332cf7a027c07110e110902019d07030c12050301ff03110d0f05022e348401800870100612010e110b0132a4200180410f0f050c08010230fd02cc060857193f080201b632cf018601084048070415090b015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a070180090140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c2705050710690b013801c705132005050717620a0140010308200202041c02021010600301348d40205604025a33c901020b010907090f0b06010e1e0f0233a538020332fc5110030332fc5a070654050130be02b83d04010e02130b520a01029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad020183030335aa103048040335ad018104113105010801030210020201f807050c013006012d35a4060807042f070131e85e3321370500,535) else (if page<43 then (0x1807c03030301807e020401fc02012120050132ca02022013050101b4019e31d00818395f080709013381067a030232fb40710302019d309101c0490710055b080231e03709180851063a080001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e30030108200202021e20030101ff0c1014140501329b0e67030202f033105704024040020238080201018002060301040101019d31de7a3f013906002c01b531f501970840190741090131bf0450280a3e060131f501882848071031070101f80703020c050231d9780d030301f807060b30050133a748071f0402018732cf01f80711050434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050201f807061b040235a3010608040435a307030507120602339e3111710e050301f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0404018831bd1b02ce2c083818080702100c0234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f100503018732cf01f803065b32cf7a027c071107045a34c9070f020e0220080131b80180080633050201e332cf01807b04080713080235aa20204811111f380800,507) else (0x380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0303011d050201fc03030618050201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc031113041906012eef028b018523183f05070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030135d52020460b062f070101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d0120060101fc03041e0e1206014c0311110b01020909090101fe011110031a0607016a02140504013c01023e0204030101fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b030801023b0200338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101d001fc0201413a0600,506)))) else (if page<47 then (if page<45 then (0x7050c0e0217071f0a510a011001b0102f06031018080233ae1810085005015d01c0011a24070a0b1b09025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c3f28080a0a021f031d0a071111070802019d31d1180e200a07091809031f05020a0f070a110e0901470c01061220112a460601019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012ed44302b348282021070133d0110d0317071a02033b0a0233c93f1113043906020110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c20030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060132e15201f70811102f48080335aa08384b15050301fe0109080d061d070106080a09061a060101fe0111150219060101ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e0101820501018001015a32910410403d0600,579) else (if page<46 then (0x33d101970204018732cf01ff1107071107022f8502b301800e32050334a506780e040434a70183071a040301ff0503190f050203d930d90180030531a831080199040301f90611110e08060134b21001800303104828101807060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a03014302a403043811060204111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f410704650701030108151b071a070201c03f03020405030c0c091b07050401fd0f3005020218070201c03f030e04032d3001c00f050427070502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040230f301f92620040501993f050202180f51400900,508) else (0x31d240330233050135ab027b030334a50477030333d018061a0a36060335b2050c101d031d0713100a02020e0202040c0202080802022d33e0450183030506022d35aa0302033006012f33ff018a7503010d2b080135d80677200402021e0202041c0202081802021010020201ff03020c0720060134b2101769040201b630a102db180f3039070201b630a102db2750191f070101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a1a05012e33fb081006591106100902018732cf01ff11040434d00f02070719060130850386202048050234cc0c0c0c040235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101fb0411030301ff05030911050201a00f02070a050234b3010601e332cf018602770f120116090103880c11030d050201a0070a07070613070135af018912030301ff180414040201ff0903150f050234e04b027c071e0e0c08012d32ab335301ff0513095710250b0c0134a506780718050333d851019304180502019e32a929061f050333ef070f101108410700,532))) else (if page<49 then (if page<48 then (0x18001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c0411050131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a937290707092749080101b534a504770402028f33c90e030301e333cf086f040235b205135f040203060a09372840070133d90f0810493f06015b34b60864023e060103105f04040202023c030102060202040438030135d806185f0937410700,370) else (0x18934a8080801a1050132f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a0701338440370303403106022805015c34af0a40390622070101f0080703040602060103021c07013393014039090f060133964045030201e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800103200103100404030110100202100e0202180103080802022d328402a708064257070318010308010302060247040033b507090f19100f0a16030d06150d01018060100e010504460800,429)) else (if page<50 then (0x31e17710030235db01032d35b0020334dd0182020334bd02730303368237020308010301e33398360108050201e333d70186030333f60f020333cf06027e040435aa010533d50277030532fd284f0708050333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030134a220018018040130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce020433e7671f030335bf010434e801045b34e60204348e010433cf0197070110050101f801061111050201f80712060a050220010308020e03013680361c0d040120010308040c03011b02cc02018c04031b02d1018903031b03cc020c200502081802021b02d1019903031b03cc021c0403101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900,364) else (0x33fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201f1030c15080403050c300a022d34a30f05100f03011909035b33c7030c090c0606030c1124400d0131a75501f003090806035501f00309040502c5080403053d060233cb110b44123f060102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d1030218038666030230b71b02ea105705022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b04000180010103d931e101870302019d31d9503f04025b01b333c6030434aa50221d040235d301032d35a81020490500,535))))))) else (if page<76 then (if page<63 then (if page<57 then (if page<54 then (if page<52 then (0x2d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b093503400801339d010e090756060202ab040a1401063e070202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030120010310010304400202083840030101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070120010304020e03015b34e60407090501200103040808030131d501e0100f410116200802600103041c020210100202700103100c04030170010915031d050517200f090315030f01018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae4c0500,444) else (if page<53 then (0x10021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030333cd025b0303020457030331d501e0100f41170603100103038666091010050104a001020180010320020e0301018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231a902af100414050331f801e0100e0a38404e0800,342) else (0x602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf018022040135cd69020235c838020335e818361c0401028f33d279040e14060101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f302018003010187328101e007090b0441340901038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a3103e060701359c01022d34f102022f33d4019d0302349901850202349e01042f33f1027e04022f319702b10e02070702070f43300c02329401e01f0908032d013f0a0a0235c601035b34ed020303a6010403a30104039e0104039b01040397010403930104180402621805030804020a040333e701800604025406000180010130b71b02fd540920510700,393))) else (if page<55 then (0x31d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec501800301038131aa184f0633060132e102c910780402308902ea711221050101f807030e10050101ff03050907090601442eab01eb01d0100f10030609012f2ec1047c040232f3710b071d0458070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d10410401411f02022eef02b33d43081722070106022003011c0101411f0f130401080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802570400,402) else (if page<56 then (0x30fc02d31868040233950161030201e333ed01035e050235c109373118050134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e3249040301ff0302040810060135a90f314908050333de09680602060a070135ca67070108090601045a1c030435ca6e0804020460070001800101040418030108081003016020025f040001fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e1003016020020234cc010301f931e1280305090b0703041c0403011c03eb0202018001032001032eea03e7051902025d070035af7c06030301fc03030e105c06002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e05012eef1a02e120100f09012c09017c04020202022003011801013282042502861a17490815090135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d349901805a0400,416) else (0x2e7021c1008690601039159020101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e001270404300702018601ff06030f29060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080201020b1109080f0a0710400b0131e901e028030602b00e1109040430070302b00e011009040b29013f0a010201fd050705020529023e0a0102ad0c130903080c24080231e901e01f0908012f070302b00e011009020d070401e01f090b042903070231e901e0280831023d070101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f0702080907064002083108011f03020c121e0109082e0a0101a91f060b33112c07010e1118111f0806070202b150070a030c052b080132ef0102150e0208072009162a0c011f0302043807030e2809010711070c050711181909021f050c03071f0908010e0a1818080231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f0803011e0a0737080a0702011e05020b150a10050a0901270d0134c20103135a26030118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a600b00,622)))) else (if page<60 then (if page<58 then (0x35e601022d35bd02022d35bb020234dd018d020234bd01042f34bb027e04022f34b0082063050231d9018012030203a6010303a20103039f0103039b010303970103039301030c02720c040234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b10802035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012201bd2302040811142a090101b534a5047720050102021c030135ab027b080402020602020404180301280102020e0202040c0202080810030108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040101e01f030204087007011802e702316c050133ef01045b33ed011069600600,343) else (if page<59 then (0x34b720203108050234b1092057040334b109710602066a070033d108018703010180010101e32b33a408285f0601019d31d93003032e01e033ac28203f060132fa2b4f030232a91d1210040108020e03010804020202020c030133cf050182030232fa2b57030201e32b33d44f0403080802020394070108040110040202020204030133d70277030333a74f0f030201e333cf0187030334ab0186020435aa070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102080802020602020131a101fc01021804021e410f0901670d0001e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e640700,406) else (0x3585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f6204028040135ad01042d35ab027b10050102020c030135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b301025b34b1020201e30103018833d7018003015b34aa020301e333ce1079040134b1094039040135ba60020201e333de401920050134a9087803025b34ba71030235a920020432eb0e122049050235c14031080401018934b17e030233d70a0272040233ce104037040231ff01d808100305074101150a0233cf0878030301b732eb40030434ce0f314906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04006b010003ac31d90180030231e82020030331d101f80e1802200f310e090134b109403106080601018934b102032d358b0204018934af0204018833d502018004023591010435b110400303359301055d34b820203905025d31f102be09403108066a0900,423))) else (if page<61 then (0x1c03c9020232e1038b3e030232e1018a01c00f580810070234ab6d020333eb01c060150a08060102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e333e60701035e060130fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090134a60a031817090c34080135bf01032d34ba0203018934af0940040235c1202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f1026104010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018006720500,440) else (if page<62 then (0x1902f702080703060201050804060d0131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e01008070301860600018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e030235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04022b03033e110801018119d60205018319d504027c0406017c01030202027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050103852d133f040102ff330d103505011b02da20401705011b01b201bf110f0a100f0a0d7a0b000180010134a3080710104606022eea02fe203e12790600,470) else (0x2f8501b301c0172805035b32af019f1f3a050402ac07180238050401c00137030401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108022eea1b516a018f10303008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f090810060401c00f120f0f050301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f38070504180805090902580801d8080305080304082c0d0c030f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a020b0c2f0703041d040101870a0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d0226040101c0300807040201c038060121050102cb26190908101a070102b41c4417040101c1071110380706023f050507110613070101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c010702d81a0f110805052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e010901860600,518))))) else (if page<69 then (if page<66 then (if page<64 then (0x1c020020501af18191004041c140c0309040f070302d90830070805030c140c100309030505090104010102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f019907110406019907070a100f11300802010e0a0f08071907035b34a1030903150c07050a0a280c027501af020f31050401c0032e03045001af110709170a0e08030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a06042d32fb020732a101c00206018801b60207019f0a30030502890107019d30a902087901c02e020807060301f10703042105020804030d090204251c09020a350505070709011709020f0402b70a040305072c150101870c00,467) else (if page<65 then (0x19f1038030401af1120070a050301c0200717010e0602028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0201b70a3e030302d1121e030402b7071107110504510291100f300503018d0401cb0424050331d0281703071e060301af121f03041802170304281703070717060302ac2237030402d9082010040402e120070305308a01c02804030907070302ca20410304100f39030402ca46030711050412200706040308019f102024050402ca49020501d70a1a04040302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a0906330503038902081a040305070201ac1029081705030a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af181910040422070818090f060332fa29080a0e10080703200b0507030503070801019f1031100f050501870800,495) else (0x1e01030602100301029e091e01083906024201b607120f1a070703029d08081512020902010301210c0201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f030f080107070a1f121e0603210707050b05030185019f07183a0504019f2237030401b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d191f090202aa0e3a080403029e18290e011e0602081c0c030430bf02b1090e19020420080332a101c02718040301b709310e040301c0013703042f8502d911181905045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030401913f0a03050707310307050504060e030407090f1907090f070201c31a020501bd0a160a180e0a01870800,510))) else (if page<67 then (0x1f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c0010633c907210f0405100801061205041e01a20137040502b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd3102050f3003070e050402b30141030502c901061001b038030501e901061001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e050401c2272103052101fd020903130220051701060c0201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e021001870400,401) else (if page<68 then (0x1c31c110304030c0c092004080703070402a5030701c107073b04042d32f901df03050a0e02080712060401c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e0103060220030102ba0503071e230602080d100f2005030117020807081807032d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b73304020906031f0c0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c050302af2d11010907060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f010417011807010c10030503042c070232f002070509110703130a13160c0101c020020501d7091e010513060101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602019f180c142805021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e05032d32fb020632a101c038030402c9070829040432a101df19030401c031020502d9210205073012030501cd01db02060e10019f3b070707101201870a00,470) else (0x29101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020409014918060e040201c0201f0603050101a7013711031c060202c9102f09070f0602318e0d1a0a0e0a0e0703018d0401bc04120a04100b070a0201980401a403101904060207090f03040201881000018419d40201018419d3020101e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d06012d34a10714041404113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060201b531d101ff1818050401f709190f0818060232ae01c3020631f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07025001a807210f05044f01b0220e12050301b728080a040302b1070831040402b8081021090e060231a402a50106050c38070301a80705020a020e28080302bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f291108072201870700,506)))) else (if page<72 then (if page<70 then (0x1c030080705050201c0300f030401f0080703021c060102ac3f0a08060906020830030213050402b13f030e0703060702182703020c07050418090101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908032f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6290605019801a60a0e020807111809033602c9020601bf1001b0102f050402b401071001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c9102f030501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f0702308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a010401ab020208291b0703019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502d40420030602ec040c040b030601880800,573) else (if page<71 then (0x30c0c0920020a022202018a0b000201f72f8502d32f0502080840030108023e03010804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c0301083802022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705014001032004020202020401890400328101d10f100405040309040305070702328101e01009020441070102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503018801aa070f1226060302920f0807190503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f291207072106012d32d901e007090b0422080201a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e01880800,428) else (0x13029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c02220401318e01f90e020807200702030c18090318060201e130f602b0080711060202b1070831090e060202bb37020402e3070908040202be1e020407240c030402bd01070289100807040401fc031503090f041908030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c0806032d31f202b8030e2a0707071f0a0102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102b20241050902121008010711200a0e050302c9100f190710060202bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c9270304080403210318060301e130be02e80f020f06037901e702080e180602029107090f191006030e2908030213090f080202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a00,508))) else (if page<74 then (if page<73 then (0x402a7040109170b05140702180c0101e10311103c050301bb0c020501c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c030401d6019107112c0c1003030e0a0101c01b020401bb0c1424040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401db21020501e01c03030608060101c020010f010e05070101c020100f040301cf1810080302018c0700019d32c6020132b0010101fc02017004011f4e020140010103a83402010207150604030105041802011d3308013001010401fb040a0a0c242c0801260101240101220101011e2504190502019f1e2a030301bd0327180402020102019f1e4101140501019f1c44030232ad01bb0b1524050201bb0520030332ad01bb0b1a1f05020191421e0303241e06180312060110010131c10840030201be41020301dd0a1803030a38071107050328211701060e060102bc230817070d060101e01f090b040101c719100f040231e84903030334c12a0711020c06025b59338d07113006030109072a040607071a210e090708080201cf0828080706060104010102018b020031a502a50e02023330070102a6070315021902082d090102bb30070927050101a90e01090714130a26018a0a00,462) else (0x19f1e202204030183019f0d1e1321060401c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e0110b0309060201e0100c03030638070102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918018c0700,392)) else (if page<75 then (0x328302ec12020705060101bb14111f0903019107003698010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050102a70c103003020c030d090101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe01091b040240010320010302040c030120080202040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e20031008018e0800,428) else (0x33ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c030101ff090310251b060132c503020c102f06022fd81b4f01fd020903090c20130b02400103019d31f62a0303100103019d32970908040233c90718180404018901b532fa11090f19070331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f85038a0203202002022001031010020202a40f05042c0f09031009012f8502e3100305071910080201c03f0505080f0f070140010320020e0301030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f3003022306021018020230bc02be12030732fa0a0806020f2007032f8502f3270810050201fb04030d040240010320010301c0201908040202060202019f3030030304010301ae0201db120f0104070202ed060a0303050202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e03130501910900,450)))))) else (if page<89 then (if page<82 then (if page<79 then (if page<77 then (0x380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037092001910600,399) else (if page<78 then (0x2001020801020240020110300201380820030140010308041c030103c0010240010308101003012020020233b501032018080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a0106110a060111052b08010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d180403100f19030607070a10200107070306070b0202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0401950300,391) else (0x2ab11070140050120010308023e030120010308043c030102b003040729050220010308010333ef010401b53393020402af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232812001c7110719060301a701c10611072011070332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020202a8021e1d0a0e030808016f01f8070701190f080918070b01400103200206030131d902cd041844050201bb061f011e0502018b0201c03d07040602110902400103200404030131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d05050e08090201c0201f03020401980700,456))) else (if page<80 then (0x33ec01045b33ea04033b050110010202af1c020930050101e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f80703021348060131d101f807050c050301a907070a0e4106011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a61607014001990600,390) else (if page<81 then (0x400103021002020808100301019d329002130d050120200202021e02030102cf031d031b01019f070001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c06010303220311050202b41c0308092706014001020420020101f90309020c0c04290802100102030c0918031d0310080102c3101904060e060202a4301d0309070601202004030160019c03211d041b070260019c0328280d060201bb06200304018101c11d03160503070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d019b0800,443) else (0x7501af073a040501c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f03020408300701018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e200505071007014e01fd3f05130502018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f05040811019f0800,427)))) else (if page<85 then (if page<83 then (0x2ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e040434a30e01050616180807090201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102bc09040330050120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102bf010302b445020202c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002ad030c030402ad080403180425070102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090101c0012f0107070602010e09181908060301c03107010605060101b7092718030201a40700,410) else (if page<84 then (0x2ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb0708171120080102a80c0c030302bc080403211b060101ff06023018050133b301024001020810020102b007070a070702200f090101990721030302b0010632ab01f807071a21060202b106050231050302b70819030402b7071109170a0602020e0201291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007090805015001a8070a083706022e308d02c91f04032e32cc1804020b06030f0c180419050201f81206091711060231c401b60a1f120707070101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a70600,402) else (0xe01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f803042106020191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331f302b0070718050331d101f807110e022f070131d101f80721012e060102b007071107042d07012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402be09202001a90500,425))) else (if page<87 then (if page<86 then (0x32b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e080206080a0f0820060101f00f03061b0502030309090c0c03070232b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c09070c0805030c091305030c1107010303090309150603030c0903090c140c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041001ad0300,431) else (0x20418061a050232ab01ff070a07050401ff11010609050301e404180504050302b7070a070702170a0801083802023e0208030101fe0105011b05030501050c070320070201fe01061c021d060201fe01051c0719060201fe0105012a1107070101c40408090c200507014001030204020232a701fd02060635010408014c0401fb030b0a2d030801400102080201b7030003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa020b0109182001b00800,424)) else (if page<88 then (0x4302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a07100602042501f8030601e1010601c1010601a90702055b31cf01f80106110e0703019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021811060202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b110701328801c206030513200601b8090006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b107210f12060101fb04030e27050201ff05011b1d05020204110d1a0a01b70700,493) else (0x1ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e0709050201ff040d0b0520060101fc030c0c0a1f060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850390020102024003010401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005015101f90802160a06080f090101f9060a1719050201ce02110e02170701ba0800,464))))) else (if page<95 then (if page<92 then (if page<90 then (0x10100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101ff04081014050201ff0c1c080c050101ff081c0c0801c10600038a01c00200,367) else (if page<91 then (0x1f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b70718030333e8070110040120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e0208030110040401c70400,326) else (0x2b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120010304020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e01cc0500,331))) else (if page<93 then (0x4100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f8060111100501040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b01d40600,355) else (if page<94 then (0x8020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e01dd0400,321) else (0x35be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e03010206080301040c04030110020201ed0400,294)))) else (if page<98 then (if page<96 then (0x1c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b0200,278) else (if page<97 then (0x19f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc02c50200,280) else (0x1940101018f038d020001a8010101a40101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a402e90200,280))) else (if page<100 then (if page<99 then (0x6f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197038d0200,268) else (0x3f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017303b10200,219)) else (if page<101 then (0x2101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014403dd0200,216) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701015901012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902002b2ff10200152df702001804e702003504ca02002f01012701012301011b048102003101012d01012901012503ff0200,247)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6520 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6520, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨35,0x6bd358e0f803c015809202400a0030010005,2,0x118ecd⟩,
⟨3571,0x6ea82020f206081e00e0060,2,0x6f98ecd⟩,
⟨3777,0x36fdb210748324152070,2,0x7608ecd⟩,
⟨3106,0x1e00e407003481980c8048,2,0x6110ecd⟩,
⟨3773,0x36460f207481e00e4070,2,0x75e8ecd⟩,
⟨3785,0x36460f207482a40f0072,2,0x7648ecd⟩,
⟨111,0x2200e806202900a0044018005,2,0x378ecd⟩,
⟨2985,0x10482000fa07203601980b8041,2,0x5d48ecd⟩,
⟨304,0x42220504081e40ee06c02a80dc048005,2,0x980ecd⟩,
⟨3690,0xd9181c80cc064,2,0x7350ecd⟩,
⟨3691,0x36460e905481e00cc064,2,0x7358ecd⟩,
⟨3774,0x36460f207483240e4070,2,0x75f0ecd⟩,
⟨3065,0x7503301680ac045,2,0x5fc8ecd⟩,
⟨207,0x11903901a00c205a02c0124022005,2,0x678ecd⟩,
⟨394,0x1c80cc05a02b013408a005,2,0xc50ecd⟩,
⟨84,0x11903901a00b40580280124010005,2,0x2a0ecd⟩,
⟨219,0x6b241f80f807383800e405a02c0158028005,2,0x6d8ecd⟩,
⟨3695,0x69bc0cc064,2,0x7378ecd⟩,
⟨662,0x8c81c80c804101800a4048008,2,0x14b0ecd⟩,
⟨359,0xce8092c4180900308124060005,2,0xb38ecd⟩,
⟨2813,0x6dfb64624a08081e40ec03d,2,0x57e8ecd⟩,
⟨3568,0x1c80e004301980c8060,2,0x6f80ecd⟩,
⟨1297,0x6ea42320fe04001e40e405801f00dc064016,2,0x2888ecd⟩,
⟨2568,0x6c8c10007902c0124082037,2,0x5040ecd⟩,
⟨2579,0x6c8c1000790340160082037,2,0x5098ecd⟩,
⟨2127,0xd9182000f207202c010406e029,2,0x4278ecd⟩,
⟨2625,0x6d4364607f03c81c40cc037,2,0x5208ecd⟩,
⟨2676,0x46410007903901a4092038,2,0x53a0ecd⟩,
⟨200,0x4640f20610248104022005,2,0x640ecd⟩,
⟨215,0x4640fa07203300f007003701700b0028005,2,0x6b8ecd⟩,
⟨2709,0x6c8c10007903b01c40b0038,2,0x54a8ecd⟩,
⟨2158,0x6c8c10007903901980b0029,2,0x4370ecd⟩,
⟨2049,0x1e00e407003481980c8028,2,0x4008ecd⟩,
⟨2577,0x8c82000f20720340160082037,2,0x5088ecd⟩,
⟨2704,0x92823210103c81a00b0038,2,0x5480ecd⟩,
⟨2961,0x46410007903401980b0041,2,0x5c88ecd⟩,
⟨2697,0x6c8c10007903881980b0038,2,0x5448ecd⟩,
⟨1218,0x7903901a40b203c01900a4048014,2,0x2610ecd⟩,
⟨196,0xdbd89282320f804001c80d005802480e0022005,2,0x620ecd⟩,
⟨3776,0xdbf6c844600f207482a40f0070,2,0x7600ecd⟩,
⟨3567,0x37540e003901980c8060,2,0x6f78ecd⟩,
⟨2159,0x36420f2078039010007903901c00b0029,2,0x4378ecd⟩,
⟨330,0x40a14809401c80b005002480dc052005,2,0xa50ecd⟩,
⟨3783,0x1baadbe83c81e0070,2,0x7638ecd⟩,
⟨595,0x92c1f80f8078036810007003401680b003800f8064028008,2,0x1298ecd⟩,
⟨65,0x1e40e406803300f00640290130074010005,2,0x208ecd⟩,
⟨213,0x85040a08003c816007803701900a4028005,2,0x6a8ecd⟩,
⟨2180,0x3647a6d06401e40d2029,2,0x4420ecd⟩,
⟨294,0x668813008a03901900b004101800a4040005,2,0x930ecd⟩,
⟨2616,0x36460f004001e40b0037,2,0x51c0ecd⟩,
⟨331,0xb081c80b005002480dc052005,2,0xa58ecd⟩,
⟨132,0xe406602080c005202000e804401c005,2,0x420ecd⟩,
⟨112,0xcd104a00e406601800a404001f00c8044018005,2,0x380ecd⟩,
⟨2585,0xd9184041e40c103c8160082037,2,0x50c8ecd⟩,
⟨3662,0xf8078022c102061,2,0x7270ecd⟩,
⟨2615,0x69bc19008b04001e40b0037,2,0x51b8ecd⟩,
⟨114,0xd37892c0920370148050018005,2,0x390ecd⟩,
⟨2162,0x69bc2020f106081840b4029,2,0x4390ecd⟩,
⟨199,0xd3782000e20580248104022005,2,0x638ecd⟩,
⟨708,0x69bc0e20580280124088008,2,0x1620ecd⟩,
⟨696,0xd3782000e20580280124060008,2,0x15c0ecd⟩,
⟨3190,0xd3781e40d2049,2,0x63b0ecd⟩,
⟨2634,0x6c8c1e00e106c8264100037,2,0x5250ecd⟩,
⟨2578,0xd9185e01000790340160082037,2,0x5090ecd⟩,
⟨335,0x69bc0b005002480e0052005,2,0xa78ecd⟩,
⟨2161,0x69bc10007903401840b4029,2,0x4388ecd⟩,
⟨2932,0x69bc100079034016008e041,2,0x5ba0ecd⟩,
⟨2186,0xd3783200d2029,2,0x4450ecd⟩,
⟨2151,0xd3781a4092029,2,0x4338ecd⟩,
⟨2175,0xd3781c40d2029,2,0x43f8ecd⟩,
⟨695,0x1b2304001c80e20580280124060008,2,0x15b8ecd⟩,
⟨2322,0x1a6f0b802000e2068028013408e030,2,0x4890ecd⟩,
⟨3693,0x1b7ed9183900cc064,2,0x7368ecd⟩,
⟨3689,0x6dfb6420f007201c00cc064,2,0x7348ecd⟩,
⟨2576,0xd9185e00f20710340160082037,2,0x5080ecd⟩,
⟨3694,0xd6383cc0cc064,2,0x7370ecd⟩,
⟨565,0xda6e5d82320f207802400e40610168080018008,2,0x11a8ecd⟩,
⟨3191,0x1baad6383c00d2049,2,0x63b8ecd⟩,
⟨2108,0x69bc49612803c8124060029,2,0x41e0ecd⟩,
⟨2149,0x1ac707801a4092029,2,0x4328ecd⟩,
⟨2152,0x1baad6381a4092029,2,0x4340ecd⟩,
⟨2142,0xdd56b1c0e00690330190090029,2,0x42f0ecd⟩,
⟨680,0xd37892c25006801c00c0052008,2,0x1540ecd⟩,
⟨2691,0xd91eb2410007903401680b0038,2,0x5418ecd⟩,
⟨3696,0x6b240cc064,2,0x7380ecd⟩,
⟨108,0x49412904000e006e0300100074014005,2,0x360ecd⟩,
⟨110,0x20d03900e006002900a0044018005,2,0x370ecd⟩,
⟨2957,0x23207903401840ae041,2,0x5c68ecd⟩,
⟨389,0x34de05a024811c08a005,2,0xc28ecd⟩,
⟨2348,0xd3783f010007f03881a00a0030,2,0x4960ecd⟩,
⟨773,0x1a6f04001c40b005002480c003200a,2,0x1828ecd⟩,
⟨2173,0x36420f803901c40d2029,2,0x43e8ecd⟩,
⟨3185,0xd3781c40d2049,2,0x6388ecd⟩,
⟨2714,0x69bc10007903401840b4038,2,0x54d0ecd⟩,
⟨2617,0x36460f807802000b0037,2,0x51c8ecd⟩,
⟨2043,0x1e00e40690330190090028,2,0x3fd8ecd⟩,
⟨170,0x125881425011002800e80700300148080022005,2,0x550ecd⟩,
⟨1220,0x6c8c1e40e403881b40cc04101c00b4048014,2,0x2620ecd⟩,
⟨2715,0xd91eb2410007903401840b4038,2,0x54d8ecd⟩,
⟨2584,0x8c82000f20720388160082037,2,0x50c0ecd⟩,
⟨3053,0x69bc0fe07903b8168092045,2,0x5f68ecd⟩,
⟨3786,0x1ac90fc04001e40da06c02e0152078,2,0x7650ecd⟩,
⟨2174,0x1b2303901c40d2029,2,0x43f0ecd⟩,
⟨2176,0xd6481c40d2029,2,0x4400ecd⟩,
⟨2978,0x359207903401840b4041,2,0x5d10ecd⟩,
⟨70,0xdebe6e84fc09004001c40a004901800a4010005,2,0x230ecd⟩,
⟨208,0xd3781c40d005a02c0124022005,2,0x680ecd⟩,
⟨1100,0x69bc0e205002080a4040011,2,0x2260ecd⟩,
⟨2339,0xd3784041f2071034014009e030,2,0x4918ecd⟩,
⟨3753,0x1baad6383e00e2069,2,0x7548ecd⟩,
⟨3182,0x1b2303901c40d2049,2,0x6370ecd⟩,
⟨3184,0x1ac707c01c40d2049,2,0x6380ecd⟩,
⟨3183,0x1a6d07c01c40d2049,2,0x6378ecd⟩,
⟨3180,0x6c841f00f203901c40d2049,2,0x6360ecd⟩,
⟨552,0xd3781a00c205a0280124014008,2,0x1140ecd⟩,
⟨698,0x6f5c10007903401980b4058028012406e008,2,0x15d0ecd⟩,
⟨2336,0x1b2304001fc0e4071034014009a030,2,0x4900ecd⟩,
⟨1539,0x16807402e016007803801b,2,0x3018ecd⟩,
⟨3692,0x6b1c1f20da06c82640cc064,2,0x7360ecd⟩,
⟨326,0x7203781a00cc06402480c0052005,2,0xa30ecd⟩,
⟨756,0x2000e806202e01600a002000a,2,0x17a0ecd⟩,
⟨801,0x10281fc0e407103781b407400a,2,0x1908ecd⟩,
⟨2633,0x6c8c1e00d90648264100037,2,0x5248ecd⟩,
⟨2612,0x3645ac707c03a41920a904001680b0037,2,0x51a0ecd⟩,
⟨325,0x29007203781a00b005002480c0052005,2,0xa28ecd⟩,
⟨772,0x69bc49606801800a403200a,2,0x1820ecd⟩,
⟨107,0x1b2309401c80e20300148064014005,2,0x358ecd⟩,
⟨3754,0xd3783200f2069,2,0x7550ecd⟩,
⟨3755,0x1ac907903c00f2069,2,0x7558ecd⟩,
⟨3781,0x1b4fd6383c81e0070,2,0x7628ecd⟩,
⟨1446,0x34de08003c8168052019,2,0x2d30ecd⟩,
⟨1976,0xf00750348120050027,2,0x3dc0ecd⟩,
⟨789,0x7403601980b805800a,2,0x18a8ecd⟩,
⟨2673,0x47410007903b0160092038,2,0x5388ecd⟩,
⟨3181,0x20503901c40d2049,2,0x6368ecd⟩,
⟨2183,0xd3781e40d2029,2,0x4438ecd⟩,
⟨2677,0x23208003c81a4092038,2,0x53a8ecd⟩,
⟨2567,0x6c8c0fe07902c0124082037,2,0x5038ecd⟩,
⟨2703,0x6c8c10007f03c81a00b0038,2,0x5478ecd⟩,
⟨2695,0x6c8c0fe07903401840b0038,2,0x5438ecd⟩,
⟨2144,0xd91e9bc2020f10708168092029,2,0x4300ecd⟩,
⟨2125,0x36420f207802000f207002c00e006e029,2,0x4268ecd⟩,
⟨3788,0xdbee7441f0078,2,0x7660ecd⟩,
⟨2710,0x6c8c10007f03c81c40b0038,2,0x54b0ecd⟩,
⟨273,0x6b1c2020f006082dc1600a90530220100070030816407c03c01c00dc032005,2,0x888ecd⟩,
⟨2178,0x358e0f807801c80d2029,2,0x4410ecd⟩,
⟨2541,0xd9182000f20740340190070037,2,0x4f68ecd⟩,
⟨414,0x6c8c0fa0720388194092005,2,0xcf0ecd⟩,
⟨259,0xda86c8f5920f807001f40e406102d0080032005,2,0x818ecd⟩,
⟨2289,0x36460fc04001e40e206802800e006e030,2,0x4788ecd⟩,
⟨212,0x11905b82000f207202c00f807803801b8058028005,2,0x6a0ecd⟩,
⟨2130,0x1b7b09483e0100072032016006e029,2,0x4290ecd⟩,
⟨2777,0x6f582020e106081ec0e003b,2,0x56c8ecd⟩,
⟨1458,0x6c8c1f00f0040018406e019,2,0x2d90ecd⟩,
⟨780,0xd6384a01e004901b80c005200a,2,0x1860ecd⟩,
⟨3782,0x1baad9083c81e0070,2,0x7630ecd⟩,
⟨1509,0xd91eb241e407903881840b4019,2,0x2f28ecd⟩,
⟨654,0xf307801c009203801800a4048008,2,0x1470ecd⟩,
⟨2675,0x34de08003c8168092038,2,0x5398ecd⟩,
⟨785,0x1b4ed6384a01e004902080c005200a,2,0x1888ecd⟩,
⟨27,0x29207202480dc05202400a0030010005,2,0xd8ecd⟩,
⟨2586,0x1b23d3783681b20990400160082037,2,0x50d0ecd⟩,
⟨26,0xe406802c012408803801b80a404801900a0030010005,2,0xd0ecd⟩,
⟨2614,0x6c8b4da23010e83c81d20a904001c00b0037,2,0x51b0ecd⟩,
⟨3108,0x6dfb6440f307482a40e0048,2,0x6120ecd⟩,
⟨3778,0x1b7c0748324152070,2,0x7610ecd⟩,
⟨3775,0x36400e906482a40f0070,2,0x75f8ecd⟩,
⟨3780,0xdbd03a4152070,2,0x7620ecd⟩,
⟨85,0x1a6f0a401a00b40580280124010005,2,0x2a8ecd⟩,
⟨379,0x364626707d836c1760720388124082005,2,0xbd8ecd⟩,
⟨387,0xd6483c00f206c0330194088005,2,0xc18ecd⟩,
⟨613,0x364626703c81a00780380148090028008,2,0x1328ecd⟩,
⟨3444,0x37adac707a81f00f0056,2,0x6ba0ecd⟩,
⟨656,0x8881c80c803801800a4048008,2,0x1480ecd⟩,
⟨2944,0x34de08003c8168092041,2,0x5c00ecd⟩,
⟨683,0x6b2449607901c00c0052008,2,0x1558ecd⟩,
⟨687,0x359224b03c80c0052008,2,0x1578ecd⟩,
⟨800,0x33760c805b02a006000a,2,0x1900ecd⟩,
⟨2593,0xd3783641320800340180082037,2,0x5108ecd⟩,
⟨2542,0xd9182000fa0790340190070037,2,0x4f70ecd⟩,
⟨783,0x34de0c801b80c005200a,2,0x1878ecd⟩,
⟨551,0x1b2307801c807003701800a4014008,2,0x1138ecd⟩,
⟨333,0x1af5d6383800c806002480dc052005,2,0xa68ecd⟩,
⟨2694,0x6b241e008003c81680b0038,2,0x5430ecd⟩,
⟨324,0x69bc2500c802080c0052005,2,0xa20ecd⟩,
⟨184,0x69bc25007901800a4022005,2,0x5c0ecd⟩,
⟨2569,0x1ac707002000f206002d0124082037,2,0x5048ecd⟩,
⟨2185,0xd6481e40d2029,2,0x4448ecd⟩,
⟨443,0x6b241e00ed06281e40d8005,2,0xdd8ecd⟩,
⟨635,0x34df9771258260100071030812403c008,2,0x13d8ecd⟩,
⟨2141,0x359226703c81c4082029,2,0x42e8ecd⟩,
⟨3787,0x19d10748324152078,2,0x7658ecd⟩,
⟨2179,0x1b2307801c80d2029,2,0x4418ecd⟩,
⟨183,0x6c8c1f007201800a4022005,2,0x5b8ecd⟩,
⟨2172,0x3755ac703c81c00d2029,2,0x43e0ecd⟩,
⟨2955,0x1baad6385e01e40f003c81600ae041,2,0x5c58ecd⟩,
⟨3751,0x1b2303c81c80e2069,2,0x7538ecd⟩,
⟨3186,0x69b41e00c803c81c80d2049,2,0x6390ecd⟩,
⟨2956,0x36460f003c81600ae041,2,0x5c60ecd⟩,
⟨205,0x6c8c0e205802b8124022005,2,0x668ecd⟩,
⟨2181,0xf307801e40d2029,2,0x4428ecd⟩,
⟨2182,0x36fdb2107801e40d2029,2,0x4430ecd⟩,
⟨2177,0x1b2303c81c80d2029,2,0x4408ecd⟩,
⟨3188,0x1b2303c81c80d2049,2,0x63a0ecd⟩,
⟨3187,0x6b1c1e40f003c81c80d2049,2,0x6398ecd⟩,
⟨1468,0x36460f003c815c082019,2,0x2de0ecd⟩,
⟨182,0x6c8c0f207201800a4022005,2,0x5b0ecd⟩,
⟨2157,0x364608003c81600ae029,2,0x4368ecd⟩,
⟨2148,0x1b2303901a4092029,2,0x4320ecd⟩,
⟨2106,0x6b2416e08003c80dc060029,2,0x41d0ecd⟩,
⟨3465,0x6c82600f2057,2,0x6c48ecd⟩,
⟨89,0x40a14803c81dc0d005802b8124010005,2,0x2c8ecd⟩,
⟨799,0x20902080f405c00a,2,0x18f8ecd⟩,
⟨763,0xd3782000e205802480c002200a,2,0x17d8ecd⟩,
⟨2683,0x6c8c2020c103c81600ae038,2,0x53d8ecd⟩,
⟨81,0xd9181a00b00570280124010005,2,0x288ecd⟩,
⟨418,0xda86c8c1f20f503901c4092005,2,0xd10ecd⟩,
⟨3570,0x6b1c1d20e003c01c80e0060,2,0x6f90ecd⟩,
⟨3784,0xdd56c841e0070,2,0x7640ecd⟩,
⟨2147,0x20903901a4092029,2,0x4318ecd⟩,
⟨2150,0x1b7c07801a4092029,2,0x4330ecd⟩,
⟨3779,0x1baa07c83a4152070,2,0x7618ecd⟩,
⟨2187,0x3755b7c07c03c00d2029,2,0x4458ecd⟩,
⟨2689,0x1baad6385e01f007d03c81c40ae038,2,0x5408ecd⟩,
⟨2184,0x3755b4ed6381e40d2029,2,0x4440ecd⟩,
⟨786,0x40a04101d00c405200a,2,0x1890ecd⟩,
⟨74,0x1b4ed9088142f014803c81d00b005702480e0010005,2,0x250ecd⟩,
⟨2702,0x1babd9189984960fd068832412207903881a00b0038,2,0x5470ecd⟩,
⟨3395,0xe406603201680ac054,2,0x6a18ecd⟩,
⟨79,0x10285200e20570268124010005,2,0x278ecd⟩,
⟨2671,0x6eab6f817807c03c010007002c015c092038,2,0x5378ecd⟩,
⟨206,0x6c8c1e005802b8124022005,2,0x670ecd⟩,
⟨2004,0x1e00e40700348190090027,2,0x3ea0ecd⟩,
⟨2171,0xdd508241f00c803901c00d2029,2,0x43d8ecd⟩,
⟨3189,0x6b1c1f00f207801c80d2049,2,0x63a8ecd⟩,
⟨3752,0x1b2307c01c80e2069,2,0x7540ecd⟩,
⟨2980,0x3643af307c03c01c00da04081c00b4041,2,0x5d20ecd⟩,
⟨432,0xd91e9b41e20d104881e40ae005,2,0xd80ecd⟩,
⟨3789,0xd9084641fc0fc060010406e020,7,0x1bf07b68f662ff65ef4bdf996b⟩,
⟨1634,0x6b244ce079034018403e01d,22,0x29f0baf09f613d025e060e0d842a6c35989e830c25f4cbe6197732dc659433b8bb115502dcc3370662⟩,
⟨6520,0x6d38250071024810405200a,7,0x656c00c195f02a00c444218efc⟩,
⟨6521,0xda7099c41a0790388104052024,14,0x5508e8e0fb039d03c2883830ba5f8878989e81118210c5dc0aa8⟩,
⟨6522,0x34d80f304f0260082037,7,0x13e828f074f0d3815e8ca71955⟩,
⟨6523,0x190078838412208b,9,0x122e25c859009ed9222240a481090a1316⟩,
⟨6524,0x39c0ff078838419e08b,10,0x6810d2332904f6c914120524285b8cb7016da⟩,
⟨5012,0x36460fd07c838413a099,28,0x286a5c5cba4961f327a5074af819312f3250b031f06022db038e471e8e672ea250b8c871908239c48509ed9391267c4ea89e41394⟩,
⟨6525,0x19ba070828412205b,5,0xdd02c804b6896f12e4⟩,
⟨6526,0x37560fc032818409a041,4,0x170e3d9cc371977⟩,
⟨6527,0x34de0710308104052011,3,0x11302508456⟩,
⟨6528,0x36460790308124082037,3,0x28206300bb1⟩,
⟨7,0x18409e04101b807c032011,55,0x88846a03ae076e348cca4060209fa1868644831c000e3518273048908f011d42e905cf09dc08ac1260238044a3c3c00002cc32be656c00c008e06686574cb0196532dc6134bd7981e2f765e88cbb97d12fa05f3cbe717d308480ef035f051e0d6612784f78456⟩,
⟨546,0x6c800c204101b807c03a019,16,0x9f65f34be304bc0c1c1b082c685c532b6657ccb104e60cee14783598596⟩,
⟨6529,0x69bc4ce0790388184082029,5,0x83d32c065744218bb0⟩,
⟨6530,0x69bc1f80790388184082037,10,0x4f60a9a1d565e44cb2996032ba2aa05d80efc⟩,
⟨6531,0x92c280079030810406001d,6,0x36f86700cee2f6c5d88aa8⟩,
⟨6532,0xce882a0116071034019c092038,21,0x21900000a88421815005e2207c910922424400cbc5b993db24285f98cbb996e32ca6580cae922c⟩,
⟨6533,0x24a0b801c40d006702480c004e007,7,0x24386240e4d13d008703eb0b73⟩,
⟨6534,0x1a6f133028012208b038819c092030,29,0x188f31e848b868113122dc03db86830e9d1a2a3b6448c8c4817605d347269204240a48a09110b7327b64850c2a197732dc6594cb0195d⟩,
⟨6534,0xd3783e41d00bc054828012208b0388190092030,28,0x14c25488a5918d431a2516891395ac13d0661837b877724445e44cb715f82c804f6c90a0ea31cde5dac741196532c06574cb9995e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨6535,0xd37899c4600f907403201520a004e8260116080038819007c03b,39,0x4e10af09427285c5928a2996551eb43d9c58a8e9d148827dc7b714ed327a64c4c7f12221e185e44c3a997732dc57e0b2013db242839bcbb58e8232ca6580cae997332bc27a0ad61227⟩,
⟨6535,0x69bc4ce0f907403201520a004e826012208b03881a00c803b,40,0x1b8c08a07b7071e1c8e59586f382f32dd23504a2d1239226e48b8c6a18a5311e661c913832f240848143bb9222307a65dccb7196532c06574afc0953129c661861d941c2c802dcc9ed9214⟩,
⟨6536,0x4cc231050027412208b,14,0x72f1239245c6294c479204240a4888a0e16401c9a5d349ed9214⟩,
⟨6537,0x1ac913303e41e80e8050027412208b,20,0x311a628c91712171cba5784af599313310593cba68e4d2408481491115f8283859009ed9214⟩,
⟨6534,0x19d107c83a01900a004e826012208b03881a00c8038,27,0x235c4598ac511b822e0cc3998633084884912122016e65070b2013db242839bccc4976b1d046594cb9995e32c0657461d922c⟩,
⟨4664,0xce883e41d00c8050027413009104581a00c8038,41,0xa61296457d87bb992e30f66344c67913728b448e076d0eee330c3fe8902120524443c30bc8996c1e8457e0a0e164027b648507518e6f13d056b091399892ed63a08cb2997332bc6580cae922c⟩,
⟨4664,0x67441f20e8050027413009104581a00c8038,34,0x42186da1db4518c40f920c1f0a48e0ad609e833125dac7410ffa24424890910077724442dcc786197332bc5e44cb6196532c065749160f42283859009ed9214⟩,
⟨6534,0x1a6f07c83a01920a004e8244116065,28,0x174c391ca1594222d465a88b8f134c1bce48c091c98a1311664c49060f881ff448109110b7332c06574a0e164027b64850bae0e91⟩,
⟨6535,0x19d10c883e41d00a004e8244116065,42,0x189881f1db4520ca3195ac13d066249a2934c246062e8c50988c311648849121220065e48109110b731e185e44cb617e632ee65b8cb2996032ba3d08afc141c2c804f6c90a175c1d2230eccc3122c⟩,
⟨6538,0x33a20f907b03d01900a804c022c112037,32,0x326057d876d187c30f20ac41898f77103e3fe8910922424400cbc5b98f0c2f2265b0bf3197732dc6594cb0195d1e8457e0b2013db242830ec91602f3⟩,
⟨6539,0x2000f907b03d01e40be05e02a414008b,8,0x31a85488a2d12222bf059009ed9214⟩,
⟨6538,0x67441f20f4074028013a098048822c0d0065,42,0x1140dc81c8e59545340eda1ee6662ccc515d0244e56b04f41989065e3c30cb9995e2f2265b0cb7196532c065747a1141c2c804f6c90a175c1d2230eccc3122c1a8248b81799137330e48109111205⟩,
⟨6538,0x33a20f9074028013a098048822c0d0065,36,0x197c4c40cbf174d1c9a56b0a418f77317461ecc5112312f324d30a56998a226e48b8cc399862eb83a447fd1204240a48885b9996e32ca6580cae922c2bf059009ed9214⟩,
⟨4664,0x19d107c83a014009d04c0244116068,16,0x13d066244f7976b24703a08cc50b7327b64850cb9995e32ca6580cae922c⟩,
⟨6538,0x34de0f907a03a017c0bc05b82a414009104581a40ce037,25,0x14b214c26344cc5945a1db431a861d8f851ff44888786197332bc5e44cb6196532c065747a115f82c804f6c90a0ea3⟩,
⟨6540,0x69bc4ce0f907a03a01780a0048822c0d2029,16,0x28c63b68906087f11144888b2013db24283c30bc8996c32ca6580cae8f42⟩,
⟨6537,0x19d107c83d01d00a004e8244116069,30,0xcc58eda2ba031c474b0c3b33143e14407998c244e56b04f419891ff44888786197332bc5e44cb6196532c065749160f42283859009ed9214⟩,
⟨4664,0x19d107c83a0140098048822c038018,36,0x2e9a56b0cbd94831ddc203c638888a187662e8cc3998631445d7074112312ed64d30a569989247015349021222329e48accb9995e32ca6580cae922c2bf059009ed9214⟩,
⟨6534,0x353a26607e03e41d0099048822c0e8065,28,0x32486238abe997b1da85b1c7770af0197c593c7290ddf176465f8ba68e4d24445900c37197715f43d9ccb7196532c02dcc9ed9214⟩,
⟨6535,0x19d107c83d41d00a004c8244116070,51,0x8a04450d4105e230ec7238dd3101c48b8a4193b927904ea0c4718ba1f1e6350c6998d125a23b687770ffa065e481090292221e185e44cb60f422bf059009ed92142c5052b4bae15ac244e6618741176b32ca6580cb9995e2f323c70cae922c⟩,
⟨6535,0xce883e41ea0e8050026412208b,26,0x7c7945a2c9e391c77d8e52330e489ccc30e822ed65e64b140f1c1ff44888cb9995e32ca6580cae922c2bf059009ed9214⟩,
⟨6537,0x67441f20a004c8244116071,29,0x313103e30ec9038e122b5827a0b278e4d1c8e3bec7291221244848801978b732f225f98cbb996e32ca6580cae922c2bf059009ed9214⟩,
⟨6538,0x10007c83d01e20e8070826412208b,9,0x192e311857accbd93c82bf059009ed9214⟩,
⟨2165,0xcd183e41d00d8050026412208b,57,0x2280d8435041798c3b10ea48b88ae8bb211144d207c4188f31323d9c34d081f25a264c4a32120f240e3e3caf58ffa24424890910032f24084814915922216e665b8afc0e472b58489cba6998a1db45e44b200f0c32d83d08777198932ca6580cae922c330e65389ed9214⟩,
⟨2062,0x19d10c80320140099048822c0c205a,16,0x45022286a082f1101c48b8916832f24084814911164027b6485061d922c⟩,
⟨2165,0x668c1f20e8050026412208b,48,0xe401b106ef8bb21edc1a687b395d224225894c9718a628c66230c45080e1ba64ee49e38db810ea56b0723974d33143b687771989330e48ac3bb922216e659009ed92141e185e44cb6183d32ee65b8cb2996032ba48b0ca70f42⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨6535,0x674416e0a0048822c032009,14,0x7c2880f18760b3c1680ffa065e4888cb9995e32ca6580cae922c⟩,
⟨6537,0xce883e41d00e00500244116019,37,0x2b12ca4207cae58f851f10374c61d85d60b9436e011299872b5827a0723974d1ff448849121220065e1ddc911164027b64850786197332bc5efccbb996e32ca6580cae922c⟩,
⟨6539,0xd3783e41d00e1064828012208b,45,0xaee1bbe2be87628bb31d0a38dc7b3957e1edc3a0877f16482bd057b4aec95e032626494c8716a326143e209110b7332be656c7cd8ffa1e1865cccaf179132d865b4cb7196532c065747a115f82c9e59009ed9214⟩,
⟨6540,0x69bc0e206102c012408c008,9,0x2c618e23120c07197732dc6594cb0195d⟩,
⟨6541,0x34de0f907403841b00910458184092019,31,0x64b8b23188c31166228cbd8eee3318374c1098d5604cc13a000005ca096a04543bb96402f7e65dccb7196532c065742da8b7327b64850168032f⟩,
⟨6541,0x34de0f907403841b00a004c0244116019,56,0x1a2a349474b0cdb18e22ee4a418cbe1a0c52947628f7726204c486a0945a32f644dc91718d430fa62f4c478f6732625190adf12272b583934cc69204240a48885b9995f32b63e6c7fd197332bc5e44cb6185432ee65b8cb2996032ba57e0b27964027b6485061d998b⟩,
⟨2165,0x668c1f20e8050024411601c,27,0x13a06b0025a2e265c146dc198d05a030eccc599890b6a48e043a832f0eee2dcc9ed92142f7e65dccb7196532c06574916194e⟩,
⟨4664,0xd6483e41c20d901c0080032008,10,0x2740d6004b45c4cb828db82f7e65dccb71965⟩,
⟨6537,0x69bc1f20e807083681b00d6050027c12c094048022c0c20580248118038008,34,0x15f0bff093c3418996192d07e0512873215eb243249dcb8598a531565bec77f0ffa240a3c30bc8996d301c65dccb7196532c065747a115f82c9e59009ed9214⟩,
⟨6537,0x33460f9074038414008b02c0124038019,42,0x93b98ab289a5780cc48dd30d343558726820d042614fc27404f7000027a0133025a00780894902922b2f7e65dccb719652bf021d4b27964024700b4019785b516e64f6c90a196032ba48b0ca70777⟩,
⟨5563,0x19a307c83a01c20c8050022c038019,52,0xa02e8445081f07e045fca0e14a51eea5168c3e95e52be456ec6e992272b5827a06ab0e4d0b8c1728cc492382c9e3fe8910922424401ddc91117912f7e5f98cbb996e32ca6580cae95f82c8021d42f685b516e64f6c90a02d0187648b0ca7032f⟩,
⟨5563,0xcd183e41d00c8050022c038019,20,0x44a17284f40e472e9a56ec1680c3b065e1ddc9ed92142f7e65dccb7196532c06574916194e⟩,
⟨6537,0x69bc1f20e807003601920a9050022c110058,34,0x4b30af10e323db86ef8afa0db43b68b2b0f731ece3c84a32077724442dccb200f0c2f2265b0c1e997732dc6594cb0195d1e84391c4f415ac244e5d349ed9214⟩,
⟨6537,0x33a20f907403801920a0048022c0b0019,41,0x1189315662e09068f820a6c14fc27c8dd32d446624407841c059e0bcc21782251ff44884197922b0eee4888bc897bf32ee65b8cb2996032ba17b42da8b731c8e48b04f415ac244e5d349ed9214⟩,
⟨6542,0x1a6f12504041f80f904001700b6037,19,0x28785770f6e1db45958b200f0c2f2265b0c3a99771e842be87b3996e32ca6580cae8b73⟩,
⟨6543,0x6f5c1c009c04582000c205c02d807c032011,18,0x1df871e04f80e70361051e0d661ddc5b997d3307a17b44f4174d27b64850166032f⟩,
⟨6537,0xcd183e41d00e0050022c038019,59,0x1440f80dc1f0609309bc053f1f041a68cc782cc07e05070a52945a3258572caf295cd331c377c5d90f671ba651902eb0db83312489cad609e81c8e5d347fd122124484880197922b0eee4888bdf97e632ee65b8cb2996032ba48b0ca715f82c8021d42f685b516e64f6c90a15bb⟩,
⟨6543,0x1a6f11804001f20e807083681b00b8,9,0xefe2bc03c30bc8996d32ca6580cae8f42⟩,
⟨6544,0x1a6f04001fc0fa05e02e016c082037,14,0x7378b0c1d1e372c5758a0230dc61d4cbb996e32ca6580cae8afa⟩,
⟨6545,0x668c35019c0cd03a01c20b8050027812008b03080dc038019,24,0x22fe48e840783f0059e0b30179826c0d343fe8912032f240848ac91113db242865dccb7196532c06574916194e⟩,
⟨6546,0x1fa07f03ec1b408b,5,0xf481eb448909ed9214⟩,
⟨6547,0x19a307c83a014008b04001840bc05c02d80dc038019,59,0x59a8b2c132a26f849dc99d96f82d9e399072f16442c9a6648c70993931ac64c8c98192f325a64b07c816252c903d9ccc80f6e24366644ace8a671ff448909028b7332dc659443a85ed1cd057c8bc8996032ba62acc4f98a5331e374cb5195bb2c9e6624afc164027b64850916194e⟩,
⟨6548,0x4620fe07e83e41e40e807083681920a004f8260116061,38,0xb35165826544df093b933b2df05b3c7320e5e2c885934cc918e132726358acc1932288264c0c97992d32583e40b1294642c903fe89121205244457e0b27964027b64850b5198ab⟩,
⟨6549,0xd3783f81f20e8070832414009f04c024011608003081780b805b,48,0x2ccc5beca451373294a3e08a2d120e16422c30c96992c1d0439bcaf58ed41d1e3c705788aeb1b962be87b399941ff448849110b7332e66578bc8986e30ea65dcaf2998f1ba65a8cb2795f82c804f6c90a0f6e32dc6594cb0195d⟩,
⟨6550,0x1ac904001fc0fa05e02e016c08203e,11,0x39c07478b0c15d6372c57d186e30ea65dccb71965⟩,
⟨6551,0x6b243e01ec08003b41d00dd068022c10007f03d01840bc01f,17,0x15331d2255f87380ed916181ae0910122230ea65dccb719650d762dcc9ed9214⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨6551,0x33460fe07c83a014008b04001840bc05c02d8140038019,59,0x204001037417bc08346478503332e32f8b678e5e1da85934b031992329864e4c8b19320cbe57ccc96992c1f205e64b240f67332c1aec34d19951edc3fe89120777329e48ac5b997d3303665dccb7196532c0657443a85ed331e374cb5195bb2c9e6624afc164027b64850916194e⟩,
⟨6552,0x1a9d070834419208b028007c022008,21,0x48904863b1468316982d281ddc5b993db2428657ccad8f9b1ff45e44cb617b232ee65b8cb29960⟩,
⟨6553,0x19d111883fc1fa0f907403841920a0048022c10005001b007c038019,46,0x44e0ac5077422f456302380dba1224762957f33300b301f815b916423e40a321224065e1ddc911195f32b63e6c7fd179132d85ec8bfe997732dc65942da8b73324664bcaf6964f2d4657e0b2013db24286580cae922c⟩,
⟨2,0x6f5f2900e104581f40c2050018007c032011,17,0xdc049800081e10238040e1b803bb97b22f7e5ff42da8b7327b64850166032f⟩,
⟨2,0x33a21f008003a01c20c904e024011608003e81840b805b028007c038019,35,0x375c56a0ed4158a55f446b8eee1166122423a847800046660ca602cc0cbe0fc07fd1221244848801979222329e48ac5b993db242861b8cbb996e32ca6580cae922c⟩,
⟨3978,0x19a307c83a014008b0308164038019,68,0x116623384180833103e3e0c7c9967e26c01b8c7c50b211cc8515ca2d123a242e48e4a0e00021ece6664c91992f0d3457b490d9997332662dcc4998a5313e62accc795e51ba636bc6950daa1b4e17587fd122124484880902122b0eee4888cb7196532c06574916194e2bf021d42f685b516e6593cb2013db24285a8ccc495bb⟩,
⟨6547,0x1a9d0f004001c20d80648280116060028007c032011,21,0xdee041038e80001998011c1acc3bb8b732f7e5f4ccbb996e32ca65804f40e4d27b64850166032f⟩,
⟨6551,0xcd188c443a10007e0384138090045818003c011,27,0x11b040f86d81c221a4c34d0ffa24424890910122b0eee48885b997fd32ee65b8cb2996032ba48b0ca709e82b5839349ed9214⟩,
⟨6547,0xcd183e41d00a00458180038019,46,0x6f70e3a041035040001993011c1accccb83f028385168c8698d4326064b0c9894642b9a489cad609e81c9a3fe8197877724442dccbdf97d332ee65b8cb2996032ba48b0ca715f810ea593cb2013db24285a8ccc495bb⟩,
⟨6551,0xcd183e41d00a004e022c038019,54,0x6ef99961ece2ecc6f719941edc2c8493b921b24f262accc78dd30d343558106853f09d00000133042201200b301f80ffa24480cbc902922b0eee5e44bdf997732dc6594cb0195d24586538afc08750bda16d45b9964f2c804f6c90a16a3331256ec7c51993⟩,
⟨3838,0x34de0f907403841b00a004e822c032015,21,0xefe2bc0374cc528d56246213a027b92041e185e44cb6996532c065747a115f82c9e59009ed9214⟩,
⟨3978,0x668c1f20e8050022c038019,40,0x2be445fca151345247248c0c511190101e0b3c179825a1dfc5070ccb8f8a33265a8cb2799892b7616d419792040eee48885b997912f7e65dccb7196532c06574916194e2bf059009ed9214⟩,
⟨1352,0x19d107c83a01c20da06c028013a09004580e0038018,55,0x3db857895b91da83e4cabe8f831d463bb84078e6f091211b05d315f30dc62ec857d14231cbc379c99f1345269810707268f67247248c02a4122716423e40c5b98a528b4663caf28ffa244248103bb922216e665b8cb2996032ba48b0afc164f283859009ed9214⟩,
⟨5563,0x1ac907c83a01c20db06c028013a08b,26,0xa2793d5286048a8b2415be2bda64b8c9918ca3144628090a921928545c54910922424506594bc895f82c9e59009ed9214⟩,
⟨1352,0x67441f20e8070836014009d048022c038018,42,0x777156c19b63b5065f0af0284639786f3934c1c9a3d9c91c9230244e2aa45588aa61f206294a2d0548331e5794add8ffa240848885b9986e32ee65b8cb2996032ba48b0afc164f283859009ed9214⟩,
⟨1352,0x33a20f9074038414009d048022c038018,53,0x14e11f2655f88c491831ddc203c638888a0450125c72e8e4d1eea489cc91992e317461ecc591215314a628cc5118a005e010706e99429243230ec2bc97212e265a8c9e405481ff448841979222329e48accb2979132c0657491615f82c9e59009ed9214⟩,
⟨4633,0x6b2444a0f907883a01c20d806b030416c0a9,11,0x533ca4015a7294c5c7caf6992e325062e8afc164f⟩,
⟨6537,0x6b243f01f00f604001f20f1074036015208b,12,0x2a6055d4ac2150c2c9057a091012222bf059009ed9214⟩,
⟨6547,0x1a9d0f804001e20ee074038411606102c0154092011,32,0xe2e30284af0bde057c09205f38cd51a0c32f876a16da2aea5610abf077724442dccb2013db24285ec8c07181b307a65dccb7196532c00b381978497⟩,
⟨6551,0x69bc1e20ef06601b00c205802a812402200a,23,0x87c68300002dc201e074b0371057c0b085f38cd5197c65cccaf180e303665dccb7196532c065741670497⟩,
⟨6551,0x69bc4420f107783b41c20db064022c0c2011,16,0x19485b3067419972de03b5019793db24285c1c6ab196032ba315c61d8dd3⟩,
⟨6547,0x33a20f907403841b60c805b0264116011,50,0x7ad0af227ac35c46ef8bb215f4397872f8f672afa5914ccb9993325a6624c9d1922322e4864407888a1ddc08a062b8e52092e3934ad6122824442dccc37197732dc6594b27964027b648509e402ce18760cbcb8a8d561ba66580cae922c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨943,0x69bc3f81f007c83c41d80e8070835811606e02a812403e011,40,0x44239bc1d7800019b40e3803c0af0045625781de0248199a341865f0d7115f45b68b638d411ece55f4b22877724442dccbd9182130dc65dccb7196532c06574b27964027b64850167032f⟩,
⟨943,0xd3788843e01e007c83c41de0e8070836c1b00c8050022c03e011,16,0x1c6e665cb7803af1db2593cb2013db242830ecb8a8d561ba66580cae9939⟩,
⟨943,0x69bc4421f00f003e41e20e8070836c1b00c8050022c03e011,45,0x1464244e3d9c7268aea189e0af810f800000f008ac4a6095e077809205f38d06197c3b50b6d0d412aea5610abf03af0eee48885b997b2301c61b8cbb996e32ca593cb2013db24280b3861d832f1aac374ccb0195d⟩,
⟨5027,0x33a20f9074038414009904581c4092011,28,0xdb051909d1922713d0203c726844c09301224729077724442dccbfe997732dc6594cb0195d24583e3c7fd13c82c9e59009ed9214⟩,
⟨6551,0x6c8c4ce10007c83a01b00c8050026412008b,22,0xa3f0f7626f0457498d187d317a62649a414a532625168ae692272b584888afc164027b648507c78ffa⟩,
⟨6552,0x32ec110048022c0a004d018007c022008,7,0x1000078047008d81978777⟩,
⟨6553,0x19a3cbb03e41d00e106402f816e0a004c8240116011,69,0xf6e19e86658212094e333032f899986c22df637081d797552e221a68a41936e241e48acbc897b22fa665dc167032f1ddc4e8c24b8c3b294a2ec85b98ddf1ece5190cb70e4d332e6594cb0195d24586538c9698bd324664bcc8699300a7e4c687bb115d31324d20c3e99312bd658a0a2d12221f1e3fe89e415f82c9e59009ed9214⟩,
⟨6553,0xcd1e5d81f20e8070832017c0a004c8240116011,47,0x2e98aba8e82299c5d907c9999929663dd88ae9923316e61f4c4c992f326257ac6ef93482c503d9ca2d1464244248885b9997332bc65b8afc0f8f1ff43bb89d18c3b1c9a665c9e4164f2c806594cb0195d245865389ed9214⟩,
⟨6554,0x11883e41ca0bc05c02c8152094,3,0x4c98a4e976b⟩,
⟨6555,0x1a9dcdd668c45a0f407883841b40d8068831013209704a018407c011,15,0x4db034d16f808484cbc6830e5e2db45e44be9997732dc6594cb0053f⟩,
⟨6555,0x334623111687f03f41c40cc03e41e20e106d03301900bf05b02a414009904a022c0c2011,38,0xb7c136c2c8850c0cc9157633365e64cbf165f2eb83a08ccd131a244248ac911197332bc5e44cb7196532c057e09e40b2117b059005b993db242832f8cae922c329c6338ace9224⟩,
⟨6555,0x33460f907403841980c805f82d81520a004c822c0c2011,46,0xb80143026cc4d60a6794cc1f265be0a3f91af26804d14ccd993931ac64c8c98192d325862dcc67116a2a12663caf115f233263fe8910922424445e44afc164f2c804f6c90a13c81ddc4e8c61d996532c06574916194e⟩,
⟨943,0x19a3cbb03e41d00e106402dc140099048022c09a011,62,0x72f157e2c9a3b647b38ace332c234462b88b30e2e11d423c19920d882eccccc03af321a648cc9c99321edc1a68c98192f325a64b0adc920f2b9a4880915877724442dccbd9183d30ea65dccb702ce065e3bb89d1849718762c84ccc8cd51c9a665c9e4164f2c8065949ed921432c06574916194e⟩,
⟨6556,0x34de0c80458140052011,11,0x112c445077716e64f6c90a197732dc6594cb0195d⟩,
⟨6557,0xd4e87f03e00f907883a01c20cd04581840b603e,25,0xf6e2ec62c0c5d916d21a0c3b647b3957d2ae655d4b2196c724442dccbc8987532ee65b8cb299602c9e59009ed9214⟩,
⟨943,0xcd1e5d81f20e807083301900a004c8240116011,20,0x75e666c65f1999101e667024b8e4d332e4f20b27964032ca6580cae93db242830ec916194e⟩,
⟨6555,0x33460f907883a01c20cd05f82dc14009904581840a0049,34,0x38b8ddf18ae3d9ccce96430d882eccc9199391edc1a68c97992d2b72483cae6922b0eee2dccc1e997732dc6594cb0195d24586538b27964027b648509e40b21⟩,
⟨943,0x668f2ec0f907403841900a004c8240116011,44,0x175435c46ef8bb21da835587b3957d333a590cc919939325e64b4a84999333365b1c1d7880f33382c84ccc84971c9a665c77713a3187648885b9986e32ee65b8cb2996032ba48b0ca7164f2c804f6c90a13c8⟩,
⟨5027,0xd4e87f03e00f907883a01c20d0066822c0c203e,21,0xbaa1ae23b506ab157d333a4888c3719772c9e2ec85b98ddf1ece590cb2013db242865b8cb29960⟩,
⟨6547,0x33a21fc07c83c41d00e106c03341920b6045818407c011,26,0x371846c1556207ca6e95da2746590c910922424401ddc9110b732f2265b8cb2996032ba48b0afc164f2c804f6c90a1698⟩,
⟨6547,0x19d107c83c41d00e106c03341920b6045818407c011,16,0x2aea57a0c91992e327664e8cc9922232c0657491615f82c9e59009ed9214⟩,
⟨6553,0x35921fd08003e41e20e806c03401700b0,6,0xabf15e8324664b8c9d993a⟩,
⟨6555,0xce887c01f20e8070832416c099045818407c011,42,0xbae156f2ed03418371824805ba11b0555881f27486384c5e992f326257a0abe957e24424890910077724442dccbd9197732dc57e0b27964027b64850b4c0cbe33263bb8729196532c04f20cae922c⟩,
⟨6555,0x67441f20e8070832416c099045818407c011,27,0x65f874116482ec864b8aed1922333632f8cc98b7332e66578bc8996e2bf0593cb2013db24284f207770e5232ca6580cae922c⟩,
⟨6555,0xcd1e5d81f20e80708280132090045818407c011,42,0xccc02dd08d832f840f93a309484e88c9198bd0d3464bcc98920f2b9a666c9109224244048ac5b997912f6465dccb719992d300ebc7770e5232ca4f20b2795f82c804f6c90a196032ba48b0ca71222⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨6555,0x668f2ec0f90740384140099048022c0c2011,52,0x1cde0a4840f8e8f0f5046cc1798af022ba3b50c4c956c2bae377c9a416281ece5168a320af8129c2a9c58c0b2133365a607770e5224424890910122216e65e44bf3186e32ee65b8cb2996032ba48b0ca715f81f1e3fe89e4164f2c804f6c90a03af⟩,
⟨943,0x668c1f20e8070828011601c,62,0x65f1332049038d467a169808e411b0158881f05e629689d1115d26346434c5e9899269058a0c98192d32625168ae692272b5827a0726999b075e3e3c9e4065f07e015342a4164f1ff4488491212202444653c9158b731e185e44bd9197732dc6594cb0195d24586538afc164027b6485043a8f8a⟩,
⟨1138,0x19a307c83c41d00c9050026411601c,47,0x207c23613a207e01b80c5e86b328383d9cc98869a28b451909cb920f1f1e4ee47fd122124484880915877724445e44bfe997732dc6594cb0195d2bf021d4723922c329c56b091389ef13d05d341d78b732ca459009ed9214⟩,
⟨1138,0xcd183e41e20e8064828011601c,45,0xf67176450ac38c96a21b701290ae69923325c6348c688de728b44854a0e041c0a9a15e423916520eee4888ca7922b16e660f4cbb996e32ca6580cae95f82c8021d47c50e4724586538ad612272e9a0ebc9ed9214⟩,
⟨1352,0x19d107c838014009004581c4038018,39,0x36e0a77871931a8379ca2d1215101e1bdccbf84a10912507020e054d0af22ec072907772444653c9158b732f2260f4cbb996e32ca6580cae95f82c80391c91615ac244e5d349ed9214⟩,
⟨5015,0x33a2100074032017c0b805b82801300900458184038018,26,0x7ba9189317461ec40798d431a26670a2d0497283810702a685791ff44888ca7922b2c804f6c90a179132c0657461d922c⟩,
⟨6555,0x40017c0b8050027413208b,11,0x6284c68123128b44cf8a0e1204244459009ed9214⟩,
⟨1708,0x19a308003e41e20e8070036c1780a004c822c0b0050,35,0x5da0b0315c02b9c1bc8c9c992e32641ab035998d031a2633c34d145a1f1c3fe8912122b0eee48885b9996032ba57e0b200e47245865384f415ac244e5d349ed9214⟩,
⟨1708,0xcd184001f20f107403801b60a004c822c0b0050,20,0xe32377c5d90f672c4a1ab03bb8b732c804f6c90a183d32ee65b8cb2996032ba391c916194e⟩,
⟨943,0x33460f9074028011601c,34,0x24b83f00d58666c9e38db8332e4e5c61d84721db43bb82a412272b58391cba683af1f1421d47fd0f0c2f2265b0cb2996032ba48b0ca70f422bf059009ed9214⟩,
⟨1138,0x23008b030812403e019,12,0x41a000013305ca022a0b4019787770b6a2dcc9ed9214⟩,
⟨1352,0x23008b02c007c032008,10,0x106800004cc00f019787770b6a2dcc9ed9214⟩,
⟨1708,0x19d107c82dc14208b030807c038009,35,0x13e46e9851e2d4427a0790974d101e0fc816782cc05e60cbc3bb9222329e48acbc88f4217a259002da8b7327b6485061d84720a945efccbb996e32ca6580cae922c⟩,
⟨2165,0x34de1f00ce03c41d00a104a0240116074030816c06401f00e0058020007,50,0x5220f6e1d2c55fcb4a956f1ece14146830ba7040a0830281839e0d6627a06f3974d24640fc81f80ffa24081ddc911194f245665cccaf17912fa65fccc370bd1179e59002da8b7327b6485061d84720a945efccbb996e32ca6580cae86c2⟩,
⟨2165,0x1a6f0f806701e20e8050824011606100f807002c008,32,0x129c08e01ce0200094821d400000dc09ee13d0277024c065e1ddc91117b22fa62f44b2005b516e64f6c90a05d60a905efccbb996e32ca6580cae854a⟩,
⟨2,0x67441f20f107402dc142090045818403e01c,48,0x3324587cabf97991ece00086d78d2a1cb63964a0b0da82e9a27a028f087524445e445e78c3b08e4374c2eb18a5326264c8c961939325a648cc9795cd1b701520356054a2f7e65dccb70bd12c802dcc9ed921432ca6580cae922c⟩,
⟨2165,0x33a21ce0e602dc14209004581e00e206100f807002e008,54,0x94591ba1a0c32a865f024333303c84244865f101e34a872d8e5907e45058087947c2e9a00004f4020d0a3c0cbc902120524501ddc911194f24566520cb9995e2f225ec8bf30bd12c802dcc9ed9214187611c86dc05480a945efccbb996e32ca6580cae922c⟩,
⟨3978,0x708284116071030807c038007,10,0x244820707e4653c9158b732c804f6c90a054a⟩,
⟨2,0x33a20f907402dc142090045818403e01c,59,0x235c4598ac51170081027f86dd073c1acc4f4174d1f14000006e04f109dc093043a8bb01d8a0008c7518ef325a64b036115cd0bac36e02a406ac24424890910032f0eee657ccad8f9b1ff45e44cb617bf2fa65ff4cbb996e32ca6580cae922c1e842f44b2005b50a942dcc9ed9214⟩,
⟨2165,0xce882d814208b038818403e01c,34,0x45988ce00ee0298118800009123e2891092200eee2dccbd9026c1a54152016603f22c80653c915832f0a945efccbb996e32ca6580cae922c2e9a56b09ed9214⟩,
⟨2,0x19d107c83a0142090045818403e01c,42,0x45988ce08ea11e0ccc0cbe33263bb843a86af1a5409b02a402cc0cbe0fc8a0b174d28f256b0001122124400cbcca7922b16e659009ed921432a85ec861d84720a945efccbb996e32ca6580cae922c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨2,0xce883e41d00a1045818403e01c,57,0x8300604207c8d6913a261222cc68308d7311e08101060ac52b96000035b8db81ba603701ce050304cc13e412606ac0d661478ad609e82e9a4b900010c3b08e448849121220065e4810902877724445efcbe9997732dc6594cb0195d24582f44b2005b50a942dcc9ed9214⟩,
⟨2,0x19a307c83a011601c,37,0x39c1aac0800274000004981acc047051e059827a01f90e4d1c8e000834d05b5243815281d7832f0eee653c9158b732c804f6c90a17bf2fa665dccb7196532c06574916194e⟩,
⟨620,0x8c00e006e02000f8074032008,3,0x93028f04e6⟩,
⟨943,0x1a42ce8822c062011,9,0x8b311ae11d423c122124402dcc9ed9214⟩,
⟨1708,0xce884001d008b04080dc03e01d00b0044010007,41,0xcf91ddc341869f8c0e1db207c81d5021a11ae22cc1bd0d41045408e06f7020804003fe89109220240a48a091117b22fa61acc5b993db24280ebc562843732ee65b8cb2996032ba48b03bb9224⟩,
⟨3978,0xd21674411601f00e8044010005,28,0x17ec3558011034701ba04c845988d7077408a804f0076244248803bb97b22f9865dccb7196532c06574916067716e64f6c90a03af⟩,
⟨1708,0x67442000e804f026012008b01b807c03a008,20,0xd58083c0000f8a04f80ebc56284370474489019787772f7e65dccb7196532c065749160688⟩,
⟨3978,0xce883e41d00a1045818003e01d,35,0xfa016e82cf103e3c84b518c3b05e00bcc35615ac13d04b909cd0e4d1c8e48849121220065e4888ca7922b32ca5e44cb0195d24583d085e8964016e64f6c90a121c⟩,
⟨735,0x353a10007c83c41d00be05b822c0c203e00f807402c009,49,0x15302ed65610ae115f532466458c9716c3328264fcca00cf92c5a5b8cae98f6e0d8837b8683039d041807d4000005d068a13b03400d560c1c0b7c910032f240a48a03bb92222f985f4ccbb996e32ca6580afc16400cee2dcc9ed9214⟩,
⟨4538,0x6b240c203c0100074012005,7,0xd1802e80dd2f9865dccb71965⟩,
⟨5015,0xd21674411607103080f8078038,19,0x235c45988dc11701b745d8122124401ddc5b993db24285ff4cbb996e32ca6580cae922c⟩,
⟨6547,0x67442000f907402f811606101b807c03a009,32,0x2e9a56b067a02df1ddc4e5c7b70ac50d880b801ce820c0d6627bc91217d332ee65b8cb281f503f200008dd067716e64f6c90a196032ba48b03bb832f⟩,
⟨6557,0x6a744cc0f9074032414208b044018407c01f00e805801c007,37,0x11a0197c6384211992f07d057b417f0f6e09d836a86ee06c41aac34181ce839c04180cbc3bb994f24565f30be9997732dc6594cb015f80cee2f44b200b7328f25d349ed9214⟩,
⟨501,0xce883e41d00a1045807c03a009,43,0xfa016e82cf103e3c84357999d18760bc0972139a2e9a51e44f4199303f207d400011ba05e648849121220065e1ddc911194f24566550cb2979132c065749160f420cee2f445e80b732c804f6c90a0f8a⟩,
⟨6547,0x46007002000e806402c008,2,0x12604e6⟩,
⟨6557,0x11001800b404001f00e8044010007,3,0x800115037a⟩,
⟨6558,0x6f5c1c20a104580e006002d00f8074010007,13,0x24c041a13981f4199d0eee653c915964027b64850bd917bf⟩,
⟨6558,0x19d1070828411606101f807c03a008,29,0x34600fa0374000199e1166235c56286a40d6c253855392212448488019787772c805f30cbb996e32ca6580cae922c0cee2dcc9ed9214⟩,
⟨6559,0x1ac9070828411606100f8074010005,18,0x13505d607d012f005080dd329e48acb2017bf2f9865dccb719650cee2dcc9ed9214⟩,
⟨6560,0x46011601f00c8050010007,7,0x93010685b50eee2dcc9ed9214⟩,
⟨6561,0x19d107c83a014208b01b007c03a014,57,0x1923325e55ccae68eee1a0c2790250849e197c22cc13b037b06f40ebc2bc83e833402b1430684b60d00355825e0346244848803bb9222329e48acbc897b22f7e5f30cbb996e32ca19dc5e88b7328f24e6897216400000667cba689e827b648500fa8f8a32c06574916032f⟩,
⟨6558,0xce883e41d00a104580d803e01d,30,0x1cf86c20c1c08006ab03e809d81398cd08000333e6678ba689e8065e1ddcca7922b2c804f6c90a17d332ee65b8cb2996032ba48b07c501f5⟩,
⟨6559,0x19d1074038414208b01b807c03a008,9,0x6ac25c84e685e8964016e64f6c90a121c⟩,
⟨6561,0x8f01840b603e010007c03a016,3,0x13ec361060e⟩,
⟨6562,0x353a0f9074038019e099045818407c038016807c03a00d,25,0x156c278e5b0cb6a15c02f3232f835406f2070a0e283bb92222c8065b833b8b732b585d349ed92141ddc3948cb29960⟩,
⟨498,0x33a210007c83a01c00be04c822c0c203700f8074010007,53,0x18f2328233f0b1696e32ba63db83620dee182e0e740f902040434235c45999a2158a18341a284b609d81a006ab19a11a0c08301078ffa24424890910120524501ddcbe617d332ee65b833b89ef0d662dccad6174d27b648507770e5232ca6580cae922c⟩,
⟨538,0x353a10007c83c41d00b70548264116055027013008801d,26,0x679172e277c19ec65215cd274464b8c5e992132446480c9295732d86341891119652f226580afc164027b6485065f0d72⟩,
⟨498,0x19d108003e41d00e005f026411606101b807c03a008,57,0x3aa12bc23a83900e6f0f1a05b02960532078e1af827e021a101e0a2846b8ac50c1a12d834008b31aac01fc040807d09780d1809100dd000007c87770e5224424890910032f0eee5900be617d32fcc60f4cbb996e32ca6580cae922c0cee27bc3598b732b585d349ed9214⟩,
⟨6562,0x67441c008b030815409e03700f807401a005,43,0xea84af08ea0e4039bc3c6816c0a5814c81e384fc11ae22cc03f807d24424880b2017d3307a27bc35995ac2e9a1af8562860d096c1a00be6197732dc6594cb0195d245813b033b8b7327b648503bb9224⟩,
⟨524,0x8f018409e03e01b808003e007,2,0x106020f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨6562,0x19d1070022c0c204f01b807c03a00d,21,0xd560978668806e800004180cbc3bb97cc2fa665dccb7196532c0657491606770d662dcc9ed9214⟩,
⟨4402,0xce884001f20e807002f0130091045818406e01f00e8034010005,66,0xa70928e29644e1052891ad2b9a44c8c9718fb31de4cf0c5e988f32446480c92880f2ae60a2877708d7272e2b1430684b60d0035c89878d56116632f825e007f00fa048806e92212448488090292280eee4888bc897cc2fcc65dccb7196532c057e0b2006880cee27bc3598b732b585d349ed92141a0c6688cae922c⟩,
⟨6563,0x6eac2000f1074034019e08b030817c09c01f,8,0x2dc63db867c86c41bdc48149141222⟩,
⟨4402,0x67442000f9074038017c0bc048822c0c203700f807401a008,54,0xb7d962a2b80574cb6a0cbe0d501bc81c2838a1166235c102039d33464c4c7771397158a183425b04ec0d0035c86ab19a1041e00008990d06334448849121220065e1ddcb2017cc2fa665dccb7196532c06574916067713de1acc5b995ac2e9a4f6c90a01f2⟩,
⟨501,0x19a307c83a014208b,38,0xcd0820f1aac000027600dd068c44c835601f2333e1accccf01f51f141a6890e0bd0179e2f44197922b0eee5900be617d332ee65b8cb2996032ba48b0ca7067700042dcc9ed9214⟩,
⟨3978,0x6b2411606101b807c03a015,16,0x3342083c6ab000009d8037419787772fa665dccb719650d662dcc9ed9214⟩,
⟨498,0xce883e41d00e0067828011606101b807c03a016,54,0xabe8ed432482bc06b88bb2311c3d9c9171625262644c835601f205be489cad6174d24084814911186e0d920d187770eda272e2b1430684b60d00355825e17cc32ee65b87c5077724481acc4f7867716e65e44b2013db24283c30cb6196532c065749160f42⟩,
⟨735,0x67441f20e8050022c0c203700f807402c007,46,0x46b88b304080e281ce86a8334633d0b6d01f21a0c083091092202fa60d187770eda272e2b1430684b60d00355825e17cc32ee65b87c5077724481acc4f7867716e65e44b2013db24283c30cb6196532c065749160f42⟩,
⟨498,0x33a20f9074028011606101b807c03a016,51,0xf2c1ce86a8334633d0b6181f21a0c13f046b88b3197c01f4091000005be4884910032f2fa60d187770eda272e2b1430684b60d00355825e17cc32ee65b87c5077724481acc4f7867716e65e44b2013db24283c30cb6196532c065749160f42⟩,
⟨735,0x67441f20e8070833c14008b03080dc03e01d,64,0x2bd64f20b1406ac28b450c0917192e31a86338c479922324a33d0ab98d23244248109029222329057e03648eda2f225900786196c1e8401741a316c7197c0488000020f03e40cbc7771397158a183425b06801aac12f0be6197732dc3e283bb92240d6627bc33b8b7327b64850cb2996032ba48b05338e68⟩,
⟨4402,0x1ac903f81840bc055027810407c03c01b80bc02e005,12,0x1ce005b05220531161e23b05d9987532ee65b8cb289ef⟩,
⟨6558,0x1a6f08003fc1f20f1074038419a08b03081680b203e,16,0x2bb44e8c61d95763332315c6dc12222f226580cae95f82c804f6c90a16c7⟩,
⟨735,0x33a20f9074038414008b03080dc03e01d,60,0x2ad03a08b6796251adc3d9c091811d333c3db88990d0605be5b1c911197332bc3bb876d13970d6627bcbc896401e1865b07a10525197c048846b88b300fa000010781f2065e0d189100ac50c1a12d83400d5609785f30cbb996e32ca3e28cb0195d245819dc5b993db24281ddc9121221⟩,
⟨498,0x19d107c83a014008b03080dc03e01d,64,0x311e48b8c9286ac2ae65b0c10d0d062b586688ba682df101e0a2846b88b3197c01fc040807d02440174000020f03e43b687771397158a183425b06801aac12f01a30f8a24424890910032f240848143bb92222c803c30bc8996c2f985f98cbb996e32ca6580cae922c1e8419dc36489ef0d662dcc9ed9214⟩,
⟨538,0xd6487c41f20f1074038419a0b7045815403a005,17,0x11d1ece36e0b2195be327264b8c9099220eee59009ed92142f2265dccb71965⟩,
⟨538,0x6b241f20f1074038419a0b7045815403a005,29,0xf4d15d43db857786811ae20474bb18f672da45b5076a157d2afc0868b63877724445e44c37197732dc659433b8b732c9e59009ed9214⟩,
⟨735,0x4700aa04d01e008003a005,4,0x68a01f833e00dd⟩,
⟨1708,0x19d107c83c01c20be05b828011605c01b807c03a005,47,0x5c84a298bbc120e1b7446e08d7101e22cc1588ac500fa01743068345096c488491212200eee4888b200f0c32e66578be617fd32ee65b833b89ef0d662dcc9ed921401ba3b14bc8995f32b63e6c7fd196c32ca6580cae922c⟩,
⟨1708,0x33a20f9074028011605501b807c03a005,37,0x16152b9c64e4c9718d031a2633ca2d16251ece1a046f386ac043432f816f877724445f30cbb996e32ca6580cae95f80cee2dccb278e4724585900ad612271c9a07c89ed9214⟩,
⟨1708,0x19d107c83a014008b01b807c03a005,28,0x1ece1a10a3204b62e4218386e98d560d5803743bb92222c805f30cbb996e32ca6580cae867716e6391c91612271c9a07c89ed9214⟩,
⟨3917,0x353a0f9074038417c0b7050022c0b603e00f807402c007,28,0x2b683d1c7b7193e32641b0cc9614641a0c13ecae517210a06082c3070dd324481ddc91117d332ee65b8cb299602c9e59009ed9214⟩,
⟨4402,0x1fa07e03ec1b408b,5,0xf471eb448909ed9214⟩,
⟨5203,0x3f210007f83e81f20f2070835017c0b7,5,0x15b82e0064b4c9f192c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨1736,0x690b3a20fe07e03e41e80e806c022c0b803c01b807c01a007,33,0x6c82ad80e74777020411b8235c76a08b315e20e285e186d81edc4884910077724445900be997fd32ee1acc5b993db2428083c7b3996e32ca6580cae922c⟩,
⟨1736,0xd2167441f80f907403601a80a004581800b803c01b807c01a007,33,0xf471eb45cc071e94532e001b20b14145a321a64c8c6a1930325a64b0c9895cd24484888cb2979132c06574afc164f1c8e48b0b2015ac244e39349ed9214⟩,
⟨4645,0x17c07f83e41e80e8070836c19a0c405f02dc11607d03a017009803c,18,0x6560ed431d42bbcc968f5a2bea4894b9895d3240848a0afc164f2c804f6c90a16cc⟩,
⟨1708,0x19d107e03e41d00a004580dc03e01d,66,0x457184911b85e9446b800611662bc41d7838a17861b607b712252ed632f87410be717d62ffc61d84e02e425a8c6dc06c8158a18341a284b60d0235c47b39221244848803bb997332bc5f30bfe986e32ee65b8cb286771ae413b06ab0f4d041e0000356032f244e56b07268e4703e41acc5b993db24286580cae922c⟩,
⟨498,0xce883e41d00a004580dc03e01d,35,0x4e0453214ac2b9c5708b031939325c64c8ae018d031a2633cb9093c828b45190b1286ac244e56b0b278e4d1c8e07c8912122232c0657491615f82c804f6c90a0688⟩,
⟨1708,0x35920fd07c83a01c20be050022c0c201f,32,0x16221b1035d8bb31e3c3db8afa97341eb464b89ea98d1319e3988730972128b45190914122216e661d4cbb996e32ca57e0b2797992c4a59009ed9214⟩,
⟨1736,0x69bc1fa0f907403841b208b03f818403e01d,41,0xca925f83bb820e0c421a72312024b87170af21a002390d601876398472e97132d464f20b828db824081ddc911194f24565efcc1e997732dc6594cb0195d2c9e5894b200bb316e64f6c90a06c4⟩,
⟨3917,0x69bc3f81fa0f607802000fe07e83d01da0e106e036014008b030817807c01d,34,0xa9796982d2430ec62b87171a821a0074894681aac39c0b990dd3161866487ad161f24401ddcc1e987532ee5894b200bb31edc65b8cb2996032ba2dcc9ed9214⟩,
⟨4645,0x33a221d0f804001fa0f607683a01bc0d806b834012008b03081780b804d01f007c03a014,43,0x5d70b4497682afc3bb8729057926c4083429f839d0408235c56288b3083818341c28423096c0d18910922424401ddc911194f24565f4c33b800002445f30cbb996e32ca6580cae922c16e64f6c90a032f⟩,
⟨1736,0x19d107f03f41f20e8050022c03e01d,67,0x80c1cf99a10c1c355827612250000572009116fb197c48b8b9797082d9e399072f0de71e9a5818a18190d324664e4c8b1932319c623cc98192f325a64b0c9895eb0d901b107b7122124480cbc90212050eee48885b997cc2fa665dccb719652bf01b24b2796402f322c84356174d1c9a27a00f913db24286580cae922c⟩,
⟨4645,0x6f5c11606102d80f803e01d,16,0x80c06e839f33421b0825e060e065e1ddcbe617d30cee2dcc9ed9214⟩,
⟨1708,0xce883f41f20e8050022c03e01d,36,0x116622d84f208cd158a183425b04ec0d00355891295b90d902c843561221244848803bb964032a85f30cbb996e32ca6580cae922c0cee2dcc726974d13d007c89ed9214⟩,
⟨538,0x69bc4cc0f907402dc14008b03a016803a005,40,0xaf210707290f8832623b1461d95cd0434315c6dc0cbe01da048c09100a12444653c915995f32b63e6c7fd179132d85f30cbb996e32ca19dc5b98e4d2c9e5d34b2013db24283558cb0195d⟩,
⟨1736,0xdeb81fc0e204101f00bc04c00e,3,0xea847788dc⟩,
⟨6558,0x6a743e010007883b01d00e1058017808c00e,12,0x7663b646830d412b085b68abe982132ee65b8cb29960⟩,
⟨6559,0xd6489983e20fa07c83a016e08b,16,0x27b0398873097212b7c64b8c91992224505900cb297911c9a5d349ed9214⟩,
⟨6562,0xd3787c02000f1074038416006d030803801a007,19,0xec410f838e1a0c30ec65f0ed92db45a60b6395842afa6084cbb996e32ca6580cae8ed4⟩,
⟨516,0xce883e41d00a004580f803e01d,60,0x75423b410d88dc15dc3b14cd1199f0408000010d08d713c822cc5628f5a071818345d38af0096c0d186b884ec1aac4894910922424400cbc3bb922232be656c7cd8ffa2f2265b0be6186e32ee19dcb27974d2c801a185d90f670d5865b8cb2996032ba48b05b98e4d13d007c89ed9214⟩,
⟨538,0x6b240fa07503080f003e01d,8,0x1aac12f06b884f42f9865dccb71965⟩,
⟨498,0x67441f20e8050022c03e01d,45,0x16c72afa667c65f0eee1eb423104640ed4174e2bc010d08b311ae2b1435206b60d5e08105d906861ece1ab0b27974d1c9a27a00f9122124484880911164032a861b8cbb996e32ca6580cae922c0cee2dcc9ed9214⟩,
⟨516,0x1a6f0f803f01f20f107603a01c20a004f822c0c205c,25,0x155424363a8cc8d98ab1cde64b0c988ba62bd05b68b638e5d2b0855f4910922216e66580cae95f82c9e59009ed9214⟩,
⟨538,0x359222507c83c41d00e106c030416c0a9,4,0x2a104864b27992e⟩,
⟨539,0x19d113303e41e20e8050027c11607d03a01b40c201d,57,0x57905fc4f206dc021a101e107041983af0db0235c4f208b307180d182760ac51aac2b685758f6e243665ecc55988f333e6488c92820424424890910032f0eee653c91596402f985ff433b974d1da83db05d90f5a174e61b8cbb996e32ca6580cae922c0d0c2dcc9ed9214⟩,
⟨1708,0x4500f907a03a01cc0e1050027c116061,15,0x487473115a72bc257acafa921b325264bcc5495f82c9e59009ed9214⟩,
⟨4633,0xe603b01c20d9066822c0c204c,5,0xcb11cc239749021228⟩,
⟨6559,0xce888c41f20e5070837814009f04581c40c201d,31,0x666899e080f2e0619c87c6159d17b02c8490e927725043fe8912120516e65ff4cbb996e32ca6580cae922c2bf059009ed92140d103948c559893⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨539,0xce889981f20e8050027c11607d03a01b40c201d,47,0x32c472f8e64333e64c4af5921931d81ab0bb58cbe1d043a8c5c30aed15dc3b1410d92042450657ccad8f9b1ff465cccaf179132d861b8cbb996e32ca6580cae922c2bf019dcb27974d2c803b507b6068617642dcc9ed9214⟩,
⟨516,0x67444cc0f9074028013e08b03e81b40c201d,53,0x8e81edc3b1490d88d7040862ac56295f3331e5c84459863b0c24374c1c60d56096c0d187688d711e3813d010d86861ed8488491212200eee657ccad8f9b1ff45e44cb617cc30ea65dccb7196532c0657491615f80cee2dccb27974d2c804f6c90a0ed4⟩,
⟨539,0x3f20fe07e83e41d808b,8,0x2c0c64e4c99192d325848909ed9214⟩,
⟨4633,0x46210006f03581780b8050027c13008b,13,0x12771f185104a2d18d4312662ac7fd1205244459009ed9214⟩,
⟨516,0x33a226607c83a014009f04581b40c201d,25,0x1219279064f4b228e622bc2592010d921f2c4a5e647b382041da865b8cb2996032ba48b0afc164f2e9a59009ed9214⟩,
⟨752,0xd3783781ac0d0064028013809804581fc0e206c03081700b4058,28,0x19e434188a00d1405e00bcc38b8d25045031206389220065e48143bb9222307a6150cbb996e32ca6580cae8c3b17662dcc9ed9214⟩,
⟨752,0x69bc1fa0f907403841bc0d6068032014009f04e026011606c03081700b4058,28,0x2ee25d70abf17681ddc0bc0b0315f5327a64dcc9899251edc486490f96252f324890911196e32ca6580cae95f82c9e59009ed9214⟩,
⟨752,0x69bc1f20e8070836414009f04581b00c201d,27,0x35c45780bb21ece0bc03400dd31ac0398872e97212e265a8c9e417051b7061b8cbb996e32ca6580cae86880cee2dcc9ed9214⟩,
⟨6559,0xbe01f40d806102e015408203c,3,0x35c45780bb2⟩,
⟨4633,0x4001fa0f907403781b00d6050027c13008b,8,0x32624864b2416252bf059009ed9214⟩,
⟨6564,0x6b2411607d03601840b801d,18,0x31e84b61aac13d06eb999f15e01ddcbe6186e32ee65b8cb2867717642dcc9ed9214⟩,
⟨6564,0x359208b03e81b00c201d,2,0x34319a4⟩,
⟨6565,0x35921fc0fd03f81fa0f90708358116054,9,0x19922c2e374c6b00d562c4a59009ed9214⟩,
⟨4633,0x1a6f07e83e41d00e106f03601ac0a004f822c0c201d,44,0x1e9a36a8b9784d92df62fc46b704ec1ae466947410cbe2ed0590c7770e52243265cccaf197732dc6594cb0195d2f322c84a3212220436487cb12964f2bf064c8c961916327264b4c8699302c9059009ed9214⟩,
⟨4633,0xd3783f41f20e807083781b00a004f822c0c201d,55,0x460c7ba94ce245c55f8a998e5e2eb85264b0f932a26446648cca133c26d85c54b81921924ee3fe89101204240a5e44cb0195d0d105e6410d921f2c4a593cafc159d288251909111224311e62acc5e987d326264c8c961916327264b4c91992f2c9059009ed9214⟩,
⟨516,0x19d113303e41d00a004f822c0c201d,34,0x7a68e641bdc4864c869939322c64c810d9930325a64b0590921f2c905190b1297991ece669017802042c9e5d34911196e32ca6580cae922c2bf059009ed9214⟩,
⟨752,0x99c1fa0f9074028013e08b,20,0x14b457d493b192e314c6344c67945a2c4a5e64b2a9205244457e0b2013db242827a0ad61227⟩,
⟨3917,0x2670e084001f20f4074028013e08b,15,0x2968afa9276325c6298c6898cf240a57e0b2013db242827a0ad61227⟩,
⟨1649,0x674433c10007c83d01d00a004f822c0c201d,52,0xce21e7069d0966103e3b14a59956c1a8236e038f072026f037b893b12822442489091012050eee657ccad8f9b1ff45e44cb6183d32ee27a0734068617642dcc76a19a41ece0bc0cb7196532c06574916145a1e9a57e0b2013db242848889138204⟩,
⟨1649,0x33a210007c83d01d00a004f822c0c201d,51,0x55f47770d410d961c647b70db82ba6207caf595f514bc648cc9718a6315262a033894a528b43d34910922424401ddc91117fd307a65dcafc16400cee27a0ad612271cd01a185d90b7327b6485076a19a41ece0bc0102196e32ca6580cae922c⟩,
⟨1649,0x19d108003e41d00a004f822c0c201d,35,0x1c806dc0dee2b9a4a08c9718a631a2633ca2d16280ce248143bb9222307a65dcafc16402b58489c734068617643d9c178020432dc6594cb0195d24582dcc9ed9214⟩,
⟨516,0xce883e41d00a004f822c0c201d,30,0x9cb8ac5129c27dc7b706da1db459583388f6705e027bc4f4020424481ddcb200f0c2f2265b0cb7196532c065749160f420cee2dcc9ed9214⟩,
⟨1649,0x33a20fe07e022c0e2037,24,0x11ae22cc56288dc117027dc36c0f6e24424890910077716e64f6c90a0f0c2ffa65dc7b3996e32ca6580cae922c⟩,
⟨1948,0x19a307f83e41d008b,23,0x57d4b14192c2ba6487c3498ffa2bf0593c723922c2c8056b072682040d3407c891581f5000465389ed9214⟩,
⟨3917,0x19d110e03e41e80f1074038416e0a404580dc06201d,40,0xaf20968178841c09d830ec2360d602d464f20b828db8103e5784af5997b14bc64b0c451221244848803bb9222329e48acbdf997732dc6594cb0195d245857e0b27964013de2dcc9ed9214⟩,
⟨6566,0x1ac9070837c13e07f03e810407c01d,8,0xd0866586e11711289e51346f70bc3⟩,
⟨2,0xcd183e41d008b,44,0x1e9a5294b14145a31a66298c55121d334c3bb850106710db03db83ce0f6705e0489cad609e82c9e393472382040d3407c80fa80022bf048ac3bb922216e659009ed92142ffa65dccb7196532c06574916194e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨498,0x67441fc0fc07c03a0116037,61,0xe3a07d037b8c8683af161e64905628e9a2afa2b687378f412c9c2bcc7430ed41c8e35945750da11aac177075589ff15f41b605cd0a481ece48903bb9222329e48acb2017fd30dc61d4cbb92291e783bfc7860a4d2f22657ccad8f9b1ff465b45010f6e32dc6594cb0195d24582dcc9ed9214⟩,
⟨501,0x668c3c019e07f03e01c20de050022c0c0037,43,0x35583618a7814403aac7628f410d3438e890e922b32d86184c3a997724522aa05b98f3c1dfe3c307b7196e149a5e44caf995b1f363fe8cb68a6932ca6580cae997332bc48b0ca716402b5839349ed9214⟩,
⟨501,0xcd183f81d00e1050022c0c0037,50,0xabf0f411db23bb85878a201bdc07d4c91990d314c6348c6998cf28b44888c30987532ee3cf077f8f0c149a5e44caf995b1f363fe8cb68a021edc65b85b9962503e40008534996532c06574cb9995e24586538b200e3e244e39349ed9214⟩,
⟨516,0x33a20fd07403841be0b805b828411608003f81e40ec037,42,0xa4194ad1d6c587c5509939317a3a38c9099252eb83a08abf15681eb43b647770b11161e2880a3a147a1bdc4888c30987532ee65b85540a0216e65894534996532c06574cb9995e245859009ed9214⟩,
⟨1649,0x1a6f08003f41e20e807083781b00d004582000fe07903b01800bc03e,41,0x16fb2cb23aa8b97966a1542390cb0c16d11d1c6434c9c98e031ae5d70741192432426488ab4957e1eb43b645888b0f244465cccaf186130ea65dccb7196532c065745540b732c4a59009ed9214⟩,
⟨1649,0x19d107f03e01e20e80708378138098045818006e01f,55,0x4cf09920a5f32466494a4e94b12afa3ad8bb4176c14f035c8bad8d560d8e1b0c3388f41240a48a0911186132ee48a45540f3c1dfe3c30526979132be656c7cd8ffa32da28087b7196e16e658940f90a6932ca6580cae997332bc48b0b200e3e2b5839349ed9214⟩,
⟨501,0x668c1fc0e8070822c0c0037,47,0x35583618a7814403aac762867104081a68a0b139a243807d4ad60e3e1c9a48acb20197332bc65b0c30987532ee2aa05b993db24283cf077f8f0c1edc65b8526979132be656c7cd8ffa32da6594cb0195d245807c8001194e⟩,
⟨501,0x33460fe0740384116037,60,0x2cb259a86b016182da264e4c7018d72eb86484c9115691e8255c07ad0eee1db22c445100b091b8c355861d8e68141666000fa8a69244465cccaf186130ea65dc9148f3c1dfe3c30526979132be656c7cd8ffa32da28087b7196e32ca6580cae922c16e658940f90002329c59009ed9214⟩,
⟨501,0x19a307f03a0116037,66,0x7c504b60cee1a682a5121c28b46350c92957e0bbc3504390071e2ca6371431e8eee1db22c445100b091b8c3558ad68a0b244e56b0723974d03ea58940f90a02149a3db8915877724442dccb2013db2428657ccad8f9b1ff465cccaf17cc307a6184c3a997732dc3cf077f8f0c2f2265b4001196532c06574916194e⟩,
⟨516,0xcd183e014208b03b01840b6037,24,0xa9448942c706b30d3448709158b7327b64850bdf986132ee65b879e0eff1e185e44cb6996532c06574916194e⟩,
⟨1649,0x33460fd07883a01c008b03b01780b6037,39,0x333c65f071e2d263504ac018d228b408103bb9222307a65dccb70f3c244e56b4ad6174d187666007238eff00043c30bc8996d32ca6580cae8b7324586538b2a01f52c4a59009ed9214⟩,
⟨1735,0x69bc10007903b01840b4038,10,0x54c0d701b423558c30997732dc6594cb0195d⟩,
⟨1649,0xcd183c41d00e004581d80bc037,64,0xaf210709d1049c317a32f8c9294de1f0c3a08abe8d411d6c3a1876a071e15422bc02ef0ddf1e302be85cd0f670ce208103638ffa0eee4888ca7922b32e66578c1e986130dc65dccb7122915503cf0ad695ac2e9a30eccc00e471dfe0008786179132da6594cb0195d16e648b0ca7165403ea59009ed9214⟩,
⟨1948,0x1a9d07f83f01ec0f107703a017c08b04001e40ca061,22,0xc9f163032403d68aba8af3197c377c57d197e1ece48885b9986e32ee65b8cb299602ca859009ed9214⟩,
⟨3917,0x668c1fe0fd07883a01c008b02f01700b603e,38,0x912869a0a944870a2d18d22b0017786a087200e3c48ac3bb9222307a65dccb70f3c1dfe3c30bc8996d00046594cb0195d1c8e48b0ca712272b5a56b0ba696542c4a59009ed9214⟩,
⟨3917,0x668c1fe0fd07883a01c00c904581780b603e,21,0xca82da832f86678de71e9a4810914122232e66578cb2996032ba391c916194e2ca859009ed9214⟩,
⟨1649,0x668c1e20e8070022c0bc037,47,0x32a0b6a0cbe1bce1c4c3900da11e9a1e70bb80e961ce02c785218f1e0ce248109140777244465cccaf183d32ee65b879e12272e9a30eccc00e471dfe0008786179132da6594cb0195d16e648b0ca7165403ea59009ed9214⟩,
⟨3917,0x668c1e20e8070022c0ee037,48,0xd7c1a68683121c2ade5168c9198d43282650cb12962d0f385dc074b0e7014863c78915922232e6657879e12272b5a56b0ba68c3b3300391c77f80021e185e44cb6996532c065745b9922c329c59500fa964027b648506f70671⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1649,0x33460f10740380116037,33,0xcf92d2a5b8c6830d110d8e3d346f706712ca8481491412222c802aa079e01f5187666007238eff00043c30bc8996d32ca6580cae8b7327b64850916194e⟩,
⟨3917,0x33460e8070022c0ec037,70,0x34d06b31f041b749bc048929643a8c20e18d1319e39bc7c3145a1d1c2bfc1020bb624421ddc911197332bc5ff4cbb996e2452489cad695ac1876660054d8eab155015e472905b21e78653c91596252cae6608723964003ea203c42e8ec50ce2657ccad8f9b1ff465b077f80021e185e44cb699652e9a6580cae922c16e64f6c90a194e⟩,
⟨6567,0x3592100074039c1b00c905f02f016e0a9050026011608003880f8070018,28,0x24604d142a6948308826284c5d041c31a063447c3145a1ff448109110b732f225ff4cbb996e32ca56b4b2013db242815e4ca7922b⟩,
⟨1649,0x19a30740380116037,54,0x912869a0a944870cd38e96163c290c7a6880f2cae589454d885d3304394875585b21d8a19c461d9980244e56b0723974d24565900caf995b1f363fe8cb9995e32d865dccb7122915502dcc9ed92141e783bfc786179132da0008cb2996032ba48b0ca701f5⟩,
⟨2165,0x33a20f805b0284116071033018407c01f,19,0x48946d18875151265dccb70aa816e64f6c90a0f3c1dfe3c30bc8996d32ca6580cae922c⟩,
⟨2165,0xcd183a017c0a104581dc0c2037,40,0x32825600b16879c2ee03bb843a86b30d34397072c921c245648885b98f3c03ea29a4b2013db2428299c73406711e3c39c074b0a431dfe0008786179132da6594cb0195d32e66578916194e⟩,
⟨1948,0x19a307883a017c08b03b818407c037,56,0x244a0fc054d84710d343ad840f921b29e43e207c818a928b26494ac016252afc1e70bb80f411ff44884912122024564888cbb996e15503cf00fa8a690ce2590061d998016e64f6c90a0f1e1ce03a585218eff00043c30bc8996d32ca6580cae997332bc48b0ca70875⟩,
⟨3917,0x67472ec0fd070832417c0a004e822c0f2037,23,0x207c23894f208384854906142e242c4884912122024443c30534996532c06574cb9995e245859009ed9214⟩,
⟨1948,0xcd183a017c08b03b818407c037,43,0x3e24407841c0ce411042a68f4d0af2660872905b21d8a1e70ca7922b32be656c7cd8ffa32d85ff4cbb996e24522aa079e06711876660077f80021e185e44cb6996532c065745b993db242848b0ca70875⟩,
⟨1948,0x668c1d00be04581dc0c2037,51,0x24d46860ec51a0c5d8cb710ed92c5a6508c55121b28a41a68359894e0f3821d49158b7332be656c7cd8ffa32d86150cbb996e1e7807d453486712c804f6c90a0f1e1d2c65cccaf0e911ce0290c77f80021e185e44cb6996532c06574916194e⟩,
⟨2165,0x67441f00e1050022c0e206603080f806e01f,54,0x45988d7014c22f456280000dba1b44104048908384830c4698a32434153491285791a5436a86d185b233042a247290efc24424890910032f0eee4888ca7922b2f645f4cbfe997732dc2aa079e0c3b33003bfc786179132da6594cb0195d16e64f6c90a122c⟩,
⟨3917,0xcd183a013808b03b818406e01c,51,0x203c9d204710a9a0fc0cc8994f17ac627cc5298bd1f1064947fd0c3b33006380c91157e2ee03a587a08a6932e665789110eee10ea1a68a2201f524562f405b9964027b64850590879c14863bfc786179132da19c4001196532c06574916194e⟩,
⟨6545,0x1a6f04581e40e806101f007c03a005,12,0x24636846ab122516e64f6c90a197732dc6594cb0195d⟩,
⟨1948,0x33460e804581dc0c2037,61,0x16592cd6508c90b92391e9a6644c7018d7314a6488c9280002afc0830bb80cf41e823bb843a869a28882f405ec0b210f383a387488e961ce0290c197920424561ddc91117d332ee65b891481f514d219c4cb9995e2c8030eccc00eff00043c30bc8996d32ca6580cae8b7327b64850916194e⟩,
⟨2165,0x19d107f83e01d00e10500274116076032818406e01f,41,0xf90324a3d9cabf0ba82ee03d046d38e861ddc2a6055088752eb83a387428e911ff44888c30986e32ee65b85540f3c1dfe3c30bc8996d14d26594cb0195d32e6657891616400d662dcc9ed9214⟩,
⟨3917,0x33a210007f83a01c20c904582000f207603a01900c205e,33,0xc89180032f869194de19e83a6860a0eb61d5634a85508a8c24446520bc8982130c265dccb706c715502dcc9ed92141cde3a08cb2996032ba65cccaf122c⟩,
⟨2165,0xce883fc1f00e8070828013a08b03b018406e01f,43,0x1f64a5914f20f5a628890d080f1ece213078c099c1e9a3a8c737887524445fcccbb996e14d265cccaf1640187666005338e680d661b083638f3c15502dcc9ed92141dfe3c30bc8996d32ca6580cae922c⟩,
⟨4631,0xce883fc1d00e106c028013208b04001e40ec064030817807c037,30,0x9a7880f0fb214fc42607ad0a1c26707a68e6f24445fcccbb996e155029a4cb9995e2c8030eccc0196532c065745b993db242848b05338e68⟩,
⟨2165,0x67441fe0f8074038414008b03b018406e01f,49,0x116a317a62648d999251d6c55f855097631d1c3a4490b8f411ddc39482a68875244a1b082c706b32444653c91597bf30c265dccb7122914d265cccaf1640187666003638f3c15502dcc9ed92141dfe3c30bc8996d32ca6580cae922c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨4631,0x6b243e010007f83e01d00e104581e40ec065,18,0xabf17631e823aac5508e8e1d224888bc8986132ee65b85540b7327b6485079e1965⟩,
⟨3917,0x19d108003fc1d00e1064822c10007903b01d00c8061,15,0x36a87a68a8c30c265dccb7196532c065745540b7327b64850737922c⟩,
⟨516,0x19a3074022c0c2037,55,0x25384260836103e53c890f96251ece3c604ce0f4d1cde485cc9198a924361a6843a82040d8e1e705338c3b1cd066009109224244048acbf317f330c265dccb70aa816e63cf077f8f0c2f2265b400101f514d219c4cb2996032ba65cccaf122c329c59009ed9214⟩,
⟨1948,0xd3783e01c20a104581c40b6031,9,0x3e8091216fcca7922b16e659009ed9214⟩,
⟨2165,0x34de1f008003fc1fa0f807883a01c208b,11,0x56047a0922232bc3bfc786179132da6594cb0195d⟩,
⟨6545,0xce8899c1fe0fd07c03c01d00e105c022c0c805b01b80c806201f,57,0xf5a2c5e17e874c8a610c3464e4a59193e158a6340c6898cf11ae515c459880f0f38237045c085d1d563b14910922424404888caf995b1f363fe8cb6197732dc3cf077f8f0c2f2265b453495ac244e3a08cb2996032ba65cccaf0ea31cde48b0b1296400d662dcc9ed9214⟩,
⟨6545,0x33460e804581d40c8037,59,0xe781de054a07e4199c65f16cf0d7a55a07178cf41e82664436e86b30d34487cb128d561ece35c078c099c15fe1ddc911194f24565f4cbfe997732dc48a45540b731e783bfc786179132da00080fa8a690ce2590071f15ac1c9a08109ed92141d046594cb0195d32e66578916194e⟩,
⟨1639,0x37ae0a104581f40f205b027813406e01f,14,0x28f054a09f6199c31a06bd0eee5f4cc370afa0d662dcc9ed9214⟩,
⟨1639,0xd6483e01c20a104581f40f2059027813406e01f,25,0x34506f615281f40d6509e417706ab06670eee653c915964032be656c7cd8ffa2f9865dccb7196515f42dcc9ed9214⟩,
⟨6567,0x6b242000ff07883a01b00d0058028010007d03001640aa03c,11,0x648cabe990c1da838d45750d7230dc65dccb71965⟩,
⟨1639,0x33a20ff07c03c41d00e104581f40e806002c813406e01f,46,0x45988d7079622e4562839f15d827d031a06bd1aac669c33386dd0d66488491212200eee4888be997fd30dc65dccb7122915503cf07a08eff1e185e44cb68cf414d26594cb0197332bc5900cae922c15f42dcc9ed9214⟩,
⟨1639,0x33460e804581d80c8037,53,0xe3a3212514890e06930d34199c65f0f6729bc29547a08eb61d543aac5508a8c33223a087378ffa24564888c30997732dc48a45540b731e783bfc786179132da00080fa8a690ce26594cb0195d32e66578916194e2c8038f8ad612271c9a08109ed9214⟩,
⟨1639,0x19a3074022c0ec037,45,0x15af14aa64f8c990eb61d543aacc900aa12eb8485c7470e910cce4890c30997732dc48a45540b731e783bfc786179132da00080fa8a690ce26594cb0195d32e66578916194e2c8038f8ad612271c9a08109ed9214⟩,
⟨2645,0x1ac908003fc1f80f807883a01ce0e407082dc116079,13,0x15af327c64c8c90157e2ec63d04912122227b64850cb29791⟩,
⟨2645,0x1ac908003fc1f80f8074039c1c20b704581e40ca037,18,0x5d00a381d8a29547b38b7327b64850caf995b1f363fe8bc8996c32dc3cf0cb28e91⟩,
⟨570,0x6f5c4620ff07e83a01c20b7054829813c08b04001c406e01f,19,0x122411d027c25c84e68179945723063e40c6a18bd1ff448885b997bf2c4a59009ed9214⟩,
⟨636,0x69bc1f00f00708284116031,28,0xbcc0fa03ce0489329e48ac5b9964027b64850c30997732dc3cf0762995f32b63e6c7fd196c1d563bfc786196d32ca5e44cb0195d⟩,
⟨4631,0x1a6f07c03c0116019,23,0x16fc2f30b7327b64850c30997732dc3cf0762995f32b63e6c7fd196c1d563bfc786196d32ca5e44cb0195d⟩,
⟨636,0x69bc1f00f00708284116037,19,0x154813e122b16e659009ed92142ffa65dccb70f3c1dfe3c30bc8996d32ca6580cae9217⟩,
⟨6545,0x1a9d0fe04001fa0f4070830410007103401940a0030,11,0x5b3cb258cbe1da8247c497185432ee65b8cb29960⟩,
⟨570,0x67441fe0f807803a01ce0e104581940c003e01b80c803e016,63,0x2b1427f88d71aac22cc3c688dc11702530cc887a9295a520cc5d18d11a82515c717827c327a08e8a62880f10ba28e07558ec52442489091007772444657ccad8f9b1ff465b0cbb996e24522aa05b98f3c243e589452a95ac1c9a3bfc786179132da38f8534996532c06574cb9995e245859009ed9214⟩,
⟨501,0xcd183a0116037,63,0x18381f90d56077835c81ce84fb2e0037b8b1699413242560071788752ec633d07a0823a0d34487cb128a551d223a5873809960a7c2c785218f1e0cce489cad60e3e1c9a0810534867103ea1ddc911194f245659009ed921432e66578be9997732dc3bfc786179132da6594cb0195d245865389148002⟩,
⟨516,0x4cc1fe0e004001fe0ee07382f016e08b,11,0x3970b1695d128ae56e491116401c9a5d349ed9214⟩,
⟨570,0x33461fe08003fc1dc0e805b0284116074,37,0x54a0bbc489454c06c71e3c1abcb16869a1cb848705e8122b2c806550c30997732dc2aa05b98f3c1dfe3c30bc8996d00046594cb0195d24586538726974d13d007d49ed9214⟩,
⟨1639,0x19d104e024011606102d813c07c01f,26,0x56283af0c340e581cf83bc08481278ca603f00cbe48947fd12240eee653c91597b22fa665dccb7196532c0657491606be⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨570,0x668c1fe0fd07883a0116065,63,0x5964b7d966b2e5e5b3ca3417001ae4355854f06670d5e1a6890d823a04085d8cbae0e8e1d2248accaa122915502dcc79e0e4d19e85894c9098a932186504c6915801e823bfc786196d32ca4888bc8996032ba3e407fd18d731c06488cbd988f324a21d4b271640000448b0ca7174d13d007d49ed9214⟩,
⟨570,0x33460ff07e83c41d008b,56,0x1b46199c38b86af0d7c330834d0cbe28ae486cb678e5b1bce55a0741023a32f63e40c4798d231526494ac008752c4a3fe8915877724446550cb9995e307a65dccb70f3c1c9a3d0477f8f0c2f2265b4cb29960000433d0b2716402e9a27a00fa93db24286574916194e⟩,
⟨1649,0x1a42ce882d8116036,7,0x22d845988cd13c848849101954⟩,
⟨570,0x19a307f83c41d008b,61,0xc00182c3a787a68e851d2c56bc338993e32646480abe8ac51da8323c5688c3b17542bcc6950daa1b4631806ef8f1815f436707b3823a1a4633d0912122232902dcccb9995e304261b8cbb996e1e7839347a0964e2c805d344f401f527b6485077f8f0c2f2265b4cb2996032ba48b0ca70002⟩,
⟨1711,0xd6482000fe07d03c81840b6041,8,0x15d6377c78c0afa30dc65dccb71965⟩,
⟨3676,0xdeb838419c08003f81e40e8067030816c09e038,13,0xc001828323c6950aa11bd42a307510d1630426184c3a8dc6⟩,
⟨3917,0x1a42cd183c41d00b7048022c0ec06e036016c0a004f02500f0048018,52,0xee10701af05791166483c90e000011ae1a6810308e60d76253860003b416124884910032f329e48ac5b9982130ea65dc9148f3c1dfe3c30bc8996d00045938b20174d1b8c39344f401f51edc08e8cb7196532c06574916194e1a4665209ed9214⟩,
⟨3917,0xd21668c1e20e805b824011607b03b01b00b805b028013c078024,55,0xd501f8038a1f200ebc45999250dba235cabf0b1c11d83b647a68c8f0c7a3fe8910922024445f30bfe8aa81e825938b20174d1ece1abc5b985de0e2e37187b7023a0eee3cf0c1e997732dc39344f401f527b6485077f80021e185e44cb6996532c06574916194e⟩,
⟨3917,0x1a42cd183c41d00b704581d80e805c02d814009e03c,55,0x487034d14591db21aec5908dea16223d347c487a61d0c3ad85508ffa24564888c309875245230ec5c195ad1b8c58947b386af2c8039c072e0d2332903db811d174d1c9a27a00fa8f3c15502dcc9ed92141dfe0008786179132da65dccb7196532c06574916194e⟩,
⟨6567,0xd21668c1e20e805b822c0ee06f02d813c078018,52,0x28821a68a2c866732f60fa07c8188f075e649436e957e16363b647fd07772444653c91597fd32ee2aa07a0964e2e9a30ec5c195ad2c4a3d9c3578f6e047439344f401f51e783bfc0010f0c2f2265b45b9996e32ca6580cae922c329c59009ed9214⟩,
⟨6568,0xcd183c41d00b804581980b603f,57,0x166a2c305b44b2c199232726380c6b993231a06344c67968928b4516490e069a0d762c84915922224523d04b27174d18762e0c6e996251ece1abc7b7023a1c9a27a00fa8f3c1dfe0008786179132da2dcccb7164027b6485074b196532e665787488e7032c06574916194e⟩,
⟨2781,0xd21668c1e20e805b822c0e805c02d814009e03c,66,0x6f8796098c264445c9803300e04dc45981e10000235c10303cb18000ed06478b10334e36c87a685de0e2e4884910032f1b2c6084c1e987517062b746e30e700dba66a072e0d2332903db811d174d1c9a27a00fa95ad2c805ff4cbb996e1e782aa077f80021e185e44cb6996532c06574916194e16e64f6c90a0777⟩,
⟨3676,0x69bc1fa0f1070832411604c,16,0x19505b50b678cbe240848a0911197332bc6594cb0195d2c9c59009ed9214⟩,
⟨2781,0x690b3460f107402dc11607402e016c09e03c,28,0x19842b7472e0f670d5e3db8cb70c3b170608e879e0eff1e185e44cb6800232ca6580cae8b731c9a5d344f401f527b64850916194e⟩,
⟨3917,0xce884001e20e8067832416e08b04001e40e8058,26,0xc9114bc2ade5b84b3d94c51d2c3ad878f0a8c15262a60911197332bc6184cbb996e32ca6580cae922c15502dcc9ed9214⟩,
⟨6567,0xd3784001e20d0064822c0cc04e,15,0x6480679956f2dc23a4474b0e70244465cccaf19652f226580683195d⟩,
⟨6569,0x1a6f08003f41e20e8068022c10007f03c81d00ce05e,28,0x2c4264e47ad19211bd455f474d176815423a087510e85244465cccaf186130ea65dccb7196532c065745540b732c4a59009ed9214⟩,
⟨2781,0x1a42cd183c41d00b704581d00b805b,74,0x20e0f890af2203c90787aa0d340f241e383bd1b640edc58488ec11ae152845985de129819dc45e871715ba330869199a7335039c0cd48ffa244248803bb994f24566520bf31821307a61d4cbb922915503d04b2715ad2c80371872e0f670d5e3db8cb70c3b170608e879e0eff1e185e44cb6800232ca6580cae8b731c9a5d344f401f527b64850916194e⟩,
⟨6568,0x10007f03f41e20e807283681a008b,13,0x1621332464e4c991921324055f4bb412222c4a59009ed9214⟩,
⟨2781,0x690b3460f107402dc11605b,37,0xe8e15ba3a0866a99a81cb83d9c3578dd332e665787a0964e2c805d347b7196e18762e0c11d0f3c1dfe3c30bc8996d00046594cb0195d16e639344f401f527b64850916194e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨6569,0x34de266078834019208b04001fc0f205a,27,0x1c5c66a8cc21a263970cd38d9c151835c06d08d560eee60f4c30997732dc6594cb0195d15502dcc726964e2c805d349ed9214⟩,
⟨570,0x19a307883a016e08b,66,0x907854d0a941a6830905de0cce65ec2ff87171f20623c6448cc2324a669cabf0b0c1db22b545670acb158a2b747fd12240eee4888ca7922b307a61d4cbb92291b8c335472e0f670d5e66a47a0964e2c803db8cb70c3b170608e879e0eff1e185e44cb6800232ca2dccba68e4d13d007d49ed921432c06574916194e⟩,
⟨1639,0xce882d8116036,9,0x8ce1166239445e0ac50ce248849121220⟩,
⟨1649,0x33a397607c03841920b704581c40b6031,17,0xf85101e1070421879c09123fe89110b7327b64850cb9995e32ca6580cae922c⟩,
⟨2781,0x668c2000bc04580fc076036,20,0x243e3db834d0acb0d6c48ac5b9996e32ca6580cae922c2e9a27a0ad68667329c59009ed9214⟩,
⟨6570,0x668c2000e806802f011603b,55,0x634ca2b988e170648b861d841c0ce21e7024486dd15ba4810902877724445900bfe997732dc5d3454d8eab15502dcc79e0eff1e1865b42bc8e521d8a5e44caf995b1f363fe8cb6196532c0657472689e827b6485090b823a0cce07d4001122c329c653c9158ac6⟩,
⟨6571,0x6b2410007d03c81840b603b,6,0x5688ddf30dc65dccb71965⟩,
⟨6570,0x19a308003a011603b,58,0x3868b9816e8341863013121876107033884890dba66a856e877732905ff4c3099772e9a15e47290ec532be656c7cd8ffa32d8485cca7922b158c58947b399ab15363aac11d066715502dcc72689e803ea3cf077f80021e185e44cb6996e32ca6580cae922c329c59009ed9214⟩,
⟨6570,0xcd183a011603b,29,0x165033543d9ccd5964032dc5d3454d8eab0474199c5540b731e7839344f401f527b6485077f80021e185e44cb6996532c06574916194e⟩,
⟨6572,0xd6489282020e104001e40c205b,9,0x6af1ece3db8b28165116e65900cb71965⟩,
⟨6573,0x1a42ce889981f808b04001e40e205b,28,0x126a3a784a70bb6272e39bc6950f1815f437206ce0f672c8065cccaf185432ee65b8cb2996032ba48b05540b731c9a5d349ed9214⟩,
⟨6574,0x1a42ce884001fa0e1064822c10007903881a00a003f,35,0x64f0c76961519625a48b678cbe1d04230c46288b311ae239c76a0935125c48849101204245065cccaf185432ee65b8cb2996032ba48b0b12894e2c802dcc9ed9214⟩,
⟨6575,0x1a42ce883f41c20b704582000f2071034018407e018,32,0x1f0a203c20e03e810b4128469519ae187624344a70ffa24445900cb9995e32ee65b82bc8e52329e48accd60a9b15502dcccb2996032ba48b09ed9214⟩,
⟨2,0x668c1d008b,71,0x810c698f6e1d2c3b64ca198a411de23b449a8f902434235c695054d11662a4c4a60677117a2bfc9cb99af2c4a66b4cd60ac533542a6c72912171d563b1411d06672e9a39344f401f51e782aa077f800224424890910194f24562dccb2013db2428657ccad8f9b1ff43c30cb9995e2f2265b0cb6985430c265dccb7196532c06574916194e⟩,
⟨501,0x1a42cd1838411608003c818407c030,40,0xf0a1f2040f89352a023af861d88d71a5431804598a93117a2bfc3d206dd2442489091007771e186578bc897e62ffa6150c30997732dc6594cb0195d2458653875d800215502dcc9ed9214⟩,
⟨501,0xd21668c1c208b04001e40c203e,24,0x1166235c4180833103e3ba09cb894c03ea488491212202c806594bc8996032ba48b0ca7000215502dcc9ed9214⟩,
⟨516,0x334608b04001e40e0030,22,0x17882a91876207c75f0ee8244248909100f0c32ca5e44cb0195d2458653875d800215502dcc9ed9214⟩,
⟨501,0x1a42cd183f41c208b04001e40c205b,26,0x6950a40335c199c61d99af121a16fc102094e03ea2dccb20197732dc659475d80021e8466b0cb0195d245865389ed9214⟩,
⟨570,0x334610005e022c07e03b,2,0x56e89f2⟩,
⟨1649,0x33460fd07082dc11608003c81c40c205b,41,0x69a243e48945c1854d1876482c338841c0af21e7024485bf1ca4653c91580021e841b7411d162533582b1856281f524485ff4cbb996e32ca6580cae922c329c2aa05b987772b5a59009ed9214⟩,
⟨1948,0x334608b04001e40e0061,32,0x5121f5c3d4086e1b362a4c1788c601876207c75f0ee8244248909100f0c2f225f98c30997732dc6594cb0195d2458653875d800215502dcc9ed9214⟩,
⟨501,0xcd183f41c208b04001e40c205b,26,0x4079501108630ec36899800cce2b1433881f524481ddc5b993db24285e44bfe997732dc6594cb0195d24586538001079c⟩,
⟨501,0x668c1c208b04001e40c205b,14,0x56299ab335a3d9c0fa8e68244865b8cb2996032ba48b0ca7079c⟩,
⟨501,0x334608b04001e40c205b,15,0x30eccc00f4013d05d340fa8b7327b64850cb2996032ba48b0ca70002⟩,
⟨570,0xcd187041fa08b04001e40b603b,39,0x56d4b800d602c303d682fd061a0d263db84c909f504743fe8bc8997732dc35a8ad6122714d227a07268e4703ea6594cb0195d32e66578916194e2c4a59009ed9214327c633cc9c98d0⟩,
⟨1649,0xd21668c1fe0fd06c035014008b04001c40c0054,50,0x46b88b311b8230c692892f197c3b64b67962d1c7a5724b800d60244248805b9985432ee65b875d800231a064f8c67990d31a6516871f1625244e350471795ac2f2229a44f40e4d1c8e6594cb0195d32e66578916194e2c804f6c90a1222⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨1649,0xd21668c1fe0fd06c028011608003881800a8049,45,0x8b311ae22e047009181a4a3b50b25970c2e1019c46a08e2f244248805b98f0c2f226150cbb996e1d760008ad6193931a0516871f162514d227a0723996532c06574cb9995e24586538b201222244e39349ed9214⟩,
⟨636,0x668c1fa08b04001e40e205b,39,0x28785208f6e0ce22b1411d145a04f83bf0912122216e661d4cbb996e24523d086b50e3e244e29a44f40e4732ca6580cae997332bc30ec7a00e4d03ea0008916194e2c4a59009ed9214⟩,
⟨516,0x33460fd04582000f205b,44,0x158a08e846b945a11660fa0418083308d8207c1020ee804f85894910922424404888ca7922b16e65e4471f122714d2391ccb2996032ba65cccaf16400b9630ec7a0122c148027a072681f527b64850ca70002⟩,
⟨501,0x19a304582000f205b,39,0xa243ec02f1103e1e9c5508ee813dc2bb078c0afa13d83d9c1020c3b1e8027a072681f52442489091017912fcc6184c37197732dc6594cb0195d2458653875d800215502dcc9ed9214⟩,
⟨501,0xcd1822c100079,13,0xe4d1e802a6854f01f515502dcc9ed92142458653875d8002⟩,
⟨2,0x668c116078,34,0x3cf0e7005266610168884310b030ec40f96b01d7a3c9c79a9221244848801978b7327b64850786197332bc5e44bf3197732dc6594cb0195d2458653875d8002⟩,
⟨2,0x334608b,9,0x1f51e783d08001196532c06574916194e⟩,
⟨501,0x674419008b04001e40e2068,65,0x8d711662b1413c08e20da20b382208489083848b4c4718d31a82515c7179625101e19684f6085d244e56b04f41651273439347238e5214da15e82df8efc24424890910032f240848143bb92222c80657ccad8f9b1ff4653400112291e845e44bd917fd32ee65b8cb2996032ba30ec54f122c15502dcc9ed9214⟩,
⟨516,0x34de0fd078828011608003c81800b603b,21,0xf6e13ea38bcad609e81e823934723922224523d08bc8997732dc6594cb0195d2ca659009ed9214⟩,
⟨516,0x33a20e9064022c100079,53,0x4f4096c2a4c3418c6004083d9c30906750cc0482c9650ac50af4235c2e188b3083820c0419846c1298253815482f1103e3ba077701f5153c30ec910922424401ddcb20194d00043d085540b7327b64850bc897cc30c265dccb7196532c065749160ebb⟩,
⟨516,0x19d1074822c100079,18,0x729057a1c9a485c7a00ebe2d5808109ed921400043d0878619652f226580cae922c⟩,
⟨570,0x33a20c904582000f2071,42,0x9a4145a22ba6348c4c18bb31784e888d9880f10ba489cad61651273439347238e5214da4ea42bd12171df84888b20195f32b63e6c7fd000215502dcc9ed921424523d08cb2979132c065749160204⟩,
⟨636,0x19d108003a01a00c904c822c0f2060,32,0x22dc38dcc4c190e317845b49d111b3101e11c420e0e1227344888b20194d000448a47a10f0c32ca5e44cb0195d1c8e48b071f09e82b5839349ed9214⟩,
⟨753,0x33a21e008003e01d00d0050022c0c0019,31,0x4d1071a86600cb607c817a84311bce38e41979204244448a4cbb996e32ca6580cae8e471c7c27a09138e4d083817109160b7327b64850ca68002⟩,
⟨753,0xce883c414008b04001e40c0019,45,0xaec1e303d9c76a1625160255f4a2d192331a86430c8702f1244461b81020e3e1e8259387239640244e1770217841c0b8865340010b7313d039349ed92142f7e65dccb7196532be656c7cd8ffa1e846580cae922c⟩,
⟨636,0x33a20c904582000f2060,41,0xf671cb81a1033e82f50cc0505817885dc085e10702e2057a04f827a07a0964e1c9a391c1978b732c804f6c90a195f32b63e6c7fd194d00043d08bdf997732dc0810777023a32ca6580cae922c⟩,
⟨753,0x33a20c904c022c100079,51,0xeb86888c890938669c72e0f411aac3d345460d9c2e9a084c101826609d013d033389e800000b30211043002fc367420e05de0b8815e81978777329a00087a10aa816e64f6c90a17bf30426184cbb996e04083bb811d196532c06574916027c⟩,
⟨1639,0x1a9d08003c41d00e104581840be05b,7,0x33d07b70d111b8c65b8cb29960⟩,
⟨1649,0x69bc2000fd07883a01c20da068032411604e,10,0x7410e853350669c67a197332bc6594cb0195d⟩,
⟨1683,0x19d106c032414009904581fc0bc05c02d8128062011,22,0x30905ff0cb02b548d98ac5101e0ebc236122416e60008cbb996e32ca6580cae922c275259009ed9214⟩,
⟨1948,0x6f5c1b00a004c822c0b80500278134060011,20,0x3fe00001bd809e0cee19601798248065e1ddc5b9994d00045ec8be613a92c804f6c90a04ab⟩,
⟨1683,0x33a210007e83e01e20e8070834019209904581840b6011,33,0x116a3174625cc91158010ea46cc7b7080f0d2611b03ce049c24442dcc914979132ee65b8cb2939a2c804f6c90a0cd532c0199ccae8c890ce2374c72e122c⟩,
⟨1683,0x19d108003f41f00f107403841a00c904c822c0c205b,23,0x6258c46116e235248307c4041c0d264e687fd1222329a0008914979132c0657491613a92c804f6c90a0dd3⟩,
⟨2624,0x8003c41920be05e026412208b,8,0x229a4b288d49205275259009ed9214⟩,
⟨2624,0x67444ce10007883a01a00c905e0264116079,35,0x5d70b4496752afc55f48cc192231c44644c5d18bc274446cc40784710838290091395ac13d04888ca6800224523d0878619652f226580cae922c275259009ed9214⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨1683,0xce884001fa0d0064822c100079,40,0x84613b033b8658083846cc7c48eb61aac2a683498e5c27345d3452016251ff465340010aa816e648a47a117912f9865dccb702041ddc08e8cb2996032ba48b013e13a905e259009ed9214⟩,
⟨2292,0x6b2435019e07e03a01c00c904c822c0f2030,14,0x47a13a22b5827a0909174d24442dcccb29791275259009ed9214⟩,
⟨2624,0x690b3a21c80d406781f80e8068032413208b03c81840b2011,21,0x44b1d6c207c9d20d2a11e80ebc910922424401ddc9110b7327b64850cbb996e32ca6580cae922c⟩,
⟨753,0x67442000d0064822c100079,44,0x245c4b2820e0a4031c062f4c55988f32446494562957d33563b506d18af01b2e377c78c0afa1ece1a4c9121204240a48885b9964027b64850ca6800230dc65dccb702041ddc08e8cb2996032ba48b013e02f1⟩,
⟨753,0x33a2100064822c100079,23,0x368438c871219aa341865f16952d263d046a082f10eee3d08c1e997732dc3bb811d196532c06574916027c⟩,
⟨570,0x19d1064822c100079,20,0xd5e3d9c6d18f6e2ca63674b2a02f104f83bb811d0b732c804f6c90a196e32ca6580cae922c⟩,
⟨636,0x69bc49410107882000f2049,10,0x7238b832c9c59505b996401e846594cb0195d⟩,
⟨753,0x33a20fe04582000f2060,39,0x3a385508e82149a66a0505195f32b63e6c7fd197332bc5e44cb6986132ee65b81020dd3153c2aa05b98f411c8e09f077701f51d5430ec11d196532c065749160f4213d039349ed9214⟩,
⟨753,0x19d104582000f2060,43,0x3a5852a8a4213dc3c607b38e2f05e24e682bd05cb146e56b04f40f411c9a391c911164000042aa05b992291e8465cccaf179130c265dccb7020404f83bb80fa8eaa32ca6580cae8c3b047448b09ed9214⟩,
⟨501,0xce8822c100079,45,0x7171bce3110ab40cf40cce3d04741174d1d1c58944f40a9316f666005c18c6005e209f077701f5153c3aa861d823a04086184c1e997732dc6594cb9996032bc3c30cae922c0eee4888b200f4215502dcc9ed9214⟩,
⟨516,0x3647a6f08003fc1e208b04001e40c2049,39,0x92c17983e00cb012f034e121f27344ea42bd04b52e9a2bfc27a162513d02a4c5bd998018c031d85bf964000042aa05b993db242848a47a101f52f7e5f30c30997732dc3c30cb0195d⟩,
⟨570,0x36a1b23d4e84001fa0f1064822c0c205d,9,0xca82da832f866a8de7240848a09111960⟩,
⟨753,0x1b23d4e83fc1fa0f807883a01c008b04001840b8058,10,0x20e04531b3c3fe83bb994d000460f4cbb996e⟩,
⟨753,0x6c8f4de10007f83f41e20e004582000f2061,34,0x32d054a244a1acc34e0f8e0af4368c2ef02f1244e56b04f4174d1ff448885b980021e8407d4cbb996e32c05ab0b12964027b6485011d0c3b040865cccaf195d⟩,
⟨753,0x3647a6f08003fc1fa0f104582000f2061,54,0x80612274811e023a846c1aac15e80ff84ec09cc0d50000042306f6048833b841c0cc065ecc700f90317a623c6611922324a397043a8cf41e820bc411d0ffa065e1ddc9110b7327b64850ca680021e845ec8be6197732dc6580cae997332bc5ab061d8204⟩,
⟨921,0xd91ea773a010007f83c41d80e8070832411607903081780b201a,38,0x1cb0399129c0ef0912869c0838486c7c4065e31566494abe939a1a5433d07a08ffa0eee48885b9994c329a48a47a117b22fa665dccb70da332c04ea42bd05de000459009ed9214⟩,
⟨516,0x1b23d3784001fe0f104582000f2061,48,0xcbc1528912894e0d3823d090918bd31566494abe8d410e3c0e649d48dc70c7a15e86d185de1da8365c5780af31bbe3c6057d0f6705e25ab061d820432c065743bb922216e659009ed9214000448a47a101f5307a61b8cbb996e⟩,
⟨753,0x1bd7ce808c41c00d804581840b6018,17,0x65e0a944894359869c242462ac5b989e82b5a56b0ba6964027b648502bd0002⟩,
⟨921,0x3647ac908003f01e20e004582000f2061,39,0x290874b0ebb2af455f4c9282f11a821c786e38ed432e6368c2ef0af015e63c0c5070ddf1e205e443bb922224523d080fa983d30c261b8cbb8afa16e63c607b3996e13d05d349ed9214⟩,
⟨753,0xd91e9b82000f1070022c10007d03c81840b6011,36,0x1a8255f438f0c261b8e2040c928ed415e611c41788aec1b8837283bb92221f363fe89148f4203ea3bf0c1e986e15f43c60cc00b7308605efccbb996e13d05d349ed9214⟩,
⟨1683,0x3647ac8d3707c02000f1074038011608003e81e40c205c,41,0x69c0d7c44cc682871e23665a546a088102afa11c476a0f0715e02bcc3bb922232b607d4c1e986e15f43c60ad60c3a0af410c020299601f363fe8cc00b732f7e65dccb709e82e9a4f6c90a0002⟩,
⟨2165,0x10005f022c038018,4,0xcb415282bd0002⟩,
⟨753,0xd91eb234dc23008003c41c008b04001f40f2061,30,0x6d00a932d543aec349992532be656c55418611e3030e8178868610ea10c020299601f363fe8cc00b732f7e65dccb709e8244e5d349ed9214⟩,
⟨753,0x3647a6e08003f01e20e004582000f2061,43,0x111c34e116a242446cc61318bd3156626440802f108e23c1c579868610ea15e82180c3a080a65801cc9980244e27a0ba692221f363fe800112291e8407d477e17bf30dc65dc57d0f6732dc2dcc9ed9214⟩,
⟨1095,0x1b23d3706a03300e80708324116079039018406e011,17,0x116a23664e68408057a08e210c0911164027b6485000112291e845efccbb996e⟩,
⟨1683,0x6f5c38019e0cc04001fe0e105b824011608003c81840b804f,35,0x253813b042405e614fc8ae931a2690515c9cd08750af4177838b86be0d384878adc95ad0eee48885b9964027b648509148f4203ea5ec8be9983d093c1070ca68002⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1095,0x6c8f591a6e0e006a033c19808003fc1d00e1067024011608003c81c80c205c,21,0xc3a088e66004ef06931a0a6580910922424402dcc9ed921432b63e6c7fd197732dc1070ca68002⟩,
⟨2292,0x6c8f593a6ece808c41fe0fc0740384116079039018406e011,29,0x23f0d380bcc90d865e22d44e689d48d2a102015e85070471086048885b9964027b64850ca6800224523d08bdf997732dc6264c5598bd⟩,
⟨1095,0xd9188c42000ff07e03c41d008b04001e40c205c,64,0x89621e840813a20af430e869505de18c02a306830e960d2656bcad689de11e865cc7819791088e65f0c9f193231de6480abe9221244848803bb92221f363fe8b200aa803ea61847a08f421e0e2bcc76a0af01e302be87b38b7327b64850c37197732dc6264c5598bd31a81070cbd988f05e20810ca68002⟩,
⟨1095,0x6c8c46210007f83f01e208b04001e40c205c,32,0x1020112c6130d2a18c02a4c75d8447083865ecc4787771f363fe8ca6800215503bf0c308f1805e208107838af330dc65dc57d0b7327b648507b3996e⟩,
⟨1683,0x69b83801b607f83d81c20b80530280116036,12,0x2b422774a2b95b913bc48849121220244459009ed9214⟩,
⟨1095,0x364610007f83f01e208b04001e40c205c,59,0x534c748840613dc1a4c7c918d331646310c47188a32f61070225881027344ea4613057a1e3c34a863005e715422a4c75d957a2afa6494c8a04471da83c1c5780af324421ddc9110f9b1ff45900ca6800215503bf0c30986e32ee2be85b993db24283c607b3996e1e820bc41020f42⟩,
⟨753,0x1b2308003fc1f80f104582000f2061,46,0xb1914682aea4854c85192329e46284c51881024725058a0e08811d7632f43300a93152e334c3430ddf1b4e379c2238f4105e23c607b3920424445900cad8f9b1ff400085540b7327b648509148f4230c265dccb70204⟩,
⟨1095,0x6c8c2000ff07883a415208b04001e40c201f,40,0x1b84354825e0c5410ea39a8adc8e8e15fe13d04ef0a9308e466006300c262e6629dc54f951a1d76488491212202c80657ccad8f9b1ff42aa05b993db24283bf0bdf97cc30c265dccb70204⟩,
⟨1683,0x10007f83f41e60e105b8280116061,17,0xe642c3e58bcc9c993e31a0633ca2b95b924445894b2013db24285e2cbc6178d⟩,
⟨2292,0x1bd7d37022c10003801b807c03a011,10,0x24386dd086e19dc3bb97fd0d662dcc9ed9214⟩,
⟨2624,0x1b23d3704001fe0fd07983841520a004582000f2061,33,0x658236615e821808f418741014cc009de0d266580bc89221244848807cd8ffa00042aa05b992291e845efccbb996e0d38487ca7916252c804f6c90a01f5⟩,
⟨1095,0x6c8c2000ff07883841520a004582000f2061,37,0x41c11e865ec4ef0660311e515c90d192531a4628cabf9580148048849121220244465340010aa816e665dccb702041e823d08223869c243e53c8b1282f12c804f6c90a01f5⟩,
⟨1095,0x364610007f83c41c20a904582000f2061,16,0xcc00030a0b01bd273a111c5b9964027b6485000101f532ee65b81020e68⟩,
⟨2624,0xdebe9bb3a02660708284116029,19,0x668027302cd0cc01a70000056b0840505890e01bd273a3fe8197964027b6485000117bf⟩,
⟨2645,0x46011607903080a403a019,7,0xb3c13505de065e2dcc9ed9214⟩,
⟨2781,0x37afa6e08003c41780a004c822c100079014807c03a009,30,0x562084b05c01b7429f8b21226a4b4489f841c05ba0bcc9121220240848143bb92222c8065340010aa824523d08bfe86880cee2dcc9ed9214⟩,
⟨3766,0x6c8c2000ff078838411608003c818403a010,44,0x15362210cb01225080c1014cc00b2113bc5168a2b98d3311c65ec20e1221244848809110f9b1ff465345540b73148039a034e121f275215e852a8810088e0810bdf997732dc0008b1282f12c804f6c90a01f5⟩,
⟨2781,0x364610007f83c41c208b04001e40c201d,42,0x4408463152e227869506a40d6c09d836e846c09563ad856e869c243e4ea42bd0a550cee1ddcca6800215502dccbd917bf2fcc5ff4c30962505e259009ed9214148020402238e68040865dccb701f5⟩,
⟨1095,0x1b2308003fc1e20e104582000f2061,43,0xbe875d89de08385600a2b997b1ec6634cc46993d3148628c7c8121a0cc02b745200810088e3d047340ffa24424890910032f24442dccca680021e8407d4bf3197732dc08107b6162505e259009ed9214⟩,
⟨2624,0xd370460116079030812006e019,3,0x101021805ed⟩,
⟨516,0xd9184001fe0f104582000f2061,37,0xda332c03678202841c244a23d0359869c1f1c21d42bd0a403300489cad609e82e9a111cb1282f1040848887cd8ffa2c8065340010f4215502dcc9ed921403ea5efccbb996e⟩,
⟨753,0xdebedf74dc08b04001fc0f206102400dc03a010,30,0x1c50354113c18f44700b11161227d46e306831aac282cbc89960080a23c85258a020eee3e6c7fd0f422f985ff4c3098750cee2dcc9ed9214⟩,
⟨1095,0x3757ac90e006781c20b704582000fe079030816c07c01d,15,0x3960b1294411ece1a70357922524442dcc0fa99772b5a59009ed9214⟩,
⟨1095,0x6c8f593a6e078838416e0a0048822c10007f03c818407c01d,26,0x904057a10200bf834008811d76368c6ab0a9b088e3c40bc8832f00042aa05b993db242865dccb718a63114634cc47197b⟩,
⟨2781,0xd91e9b82000f2078822c10007903080f803a010,66,0x25b04f70c1a369c8ae869c151e46a490788810af42b1058a0a5510963b64408157e1f125aa891112292f7e5f30c3a95ad2c803d04c47989631186490c47197b0dba19dcbfe8aa80eee30e8cb00447084007d4ba689e813bc0bc4cbb996d24404884912041c329a00087b7196e170608107a10b7327b648507cd8ffa⟩,
⟨3672,0x6c8f4dd9d011806a01ec0c905b828012208b03c81c80d2031,12,0x294a45fc4c011ad1020220475d92222b5a59009ed9214⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨1095,0x6c8f4dc100078822c10007903080f803a010,50,0x34e120f244a15e86d005de151e3960bc60f0b15ba30e8cb004470dba1ddccaf995b1f363fe855412292ffa19dc4ef12202442489021001f5311e62e8c46197b2e9a27a01788b831e842dcc7b7020432ee65b8cb693db24281070ca68002⟩,
⟨753,0x3647a6e08003c411608003c818403a010,41,0x5de0ad6243c90796250d38516835d894e1642111cc69988e32f61080ad6974d13bc27a0178841c1ff44884912122024445900ca68002245207d4cb699771edc65b85c182041e842dcc9ed9214⟩,
⟨1095,0x4601160790308074032011,7,0x108827305de15502dcc9ed9214⟩,
⟨2781,0x34dc140080026411608003f81e40c203f,18,0x907869c13bc242435d8a02129c488491212202c802aa05b993db242848a47a101f5⟩,
⟨3672,0x23c11c04581fc0c203e01d807c03a011,8,0x4000e7c000060d013a1b101978777⟩,
⟨753,0x1b23d3704001e208b04001e40c201d,48,0x1622376c318809e0134000010887ad0a1c2648525974d13bc56b0907921c0d38396024386dd15ba15e822382f10cee48849121220065e1ddc0010aa816e64f6c90a12291e8407d4bdf97cc2fa65fccbfe987532ee3db8102196e⟩,
⟨3766,0x6eaf4dc1e008003f81a00bf04f827413209704581e407c011,32,0x90e264836c050e285c292ca3409de26ea3e387fd1221244848803bb922215502dcc9148f422fe65ff4cbb8f6e28384e40b20053f2e9a489c9ed9214⟩,
⟨3904,0x34dd9d011803d81780b7050022c062011,7,0x20404c0046c16e659009ed9214⟩,
⟨3766,0x1b23d3704001e209904582000f2061,51,0x227845e8ac60d503d001dd039d26f61b10a18069c1d6c0f807a0974d0a7e6428c6512270cb26294c5098a010ea4e4056e865c275217b4910922424081ddc5540b7324523d080fa97d32ffa65dc7b7020432dc507033002f1000459009ed9214⟩,
⟨3917,0xce804601e20e807082e015209e04e822c0b0019,24,0x22fe48e8c5d18a131346230c45988a32f6107016602f30a901a70912032f24084888ca68002282c59009ed9214⟩,
⟨753,0xd91e9b82000f104582000f2061,41,0xe64242a4f30a208f4d282c2040ad6974d11023aec4ef09e8150e2a5c52005de0ad63ad833002f11ff448849121220244459000010aa803ea5efcc3099771edc65b85c182041e842dcc9ed9214⟩,
⟨3484,0xd9184001e208b04001e40c2019,36,0xe2e12706e3023a1cb835586ce174d09d027a0211042f083817782e20777329a000855417bf307a65dc7b7196e18762e0c1020f4216e64f6c90a196032ba65cccaf02f1⟩,
⟨3766,0xdeb83601920b6050026411607f02f01700b604a01b00b8058028,18,0x30906580bfe46cc56a87e4158a23384669221244800089d4964027b6485045a1220⟩,
⟨1948,0x1bd7ce804001b00c905e028013208b03f81840b805b027813406c011,24,0xa7e196421212250d383e3875b047808ea11b04a7079c1ff448885b980022fa64ea4b2013db242837186448cc2⟩,
⟨3766,0x3c81e20e807083681b00d0064826412208b,13,0x189622dc62307c4197b23523fe891113a9273459009ed9214⟩,
⟨570,0xd9184001e20e104582000f2061,52,0x17bc3a185fd0aa114961e7020e0eb61d1c3a086610c8919d066a0338823a1cb858947b386af1ba666a49cd0f411cd05900ca68aa8245207d4c0d986132ee3db8cb7196032ba65ccbca195e2d5830ec5c182041e842dcc9ed921405e215e86ce0002⟩,
⟨516,0x6c8c2000f104582000f2061,32,0x244a1a7036388751f1c292c5011625244e56b04f403992e9a08e82bd0d9c32c065741788f6e040865dccb70ffa244459000010aa816e64f6c90a01f5⟩,
⟨570,0x38010006102f017009e03e010007c034011,6,0xbe9183c073e1c781de049e⟩,
⟨753,0x6df02000fe07e83c81e20da067832411604e,15,0x33ccc9016e12ade5d78cd416952d5c4888cb1195f32b63e6c7fd1972⟩,
⟨570,0x1b7c08003f81fa0f1070036811608003c81840bc05c01f007c034011,23,0x60ecc2f8450145230e81788d0504741ddccb1178f32be656c7cd8ffa32c0659410209e82e9a4f6c90a1972⟩,
⟨570,0x4001fa0f1070026411608003f81e40c205b,43,0x60ec390185f18c028a4202823a32e43c08cbb860e244a1a707c716250eee4888b20196203ea5e3c787195f32b63e6c7fd196032ca0810ad60dd30d0621d491385ed1ede28085b989e82e9a4f6c90a0dc6⟩,
⟨921,0x1bd6d9083f01f00f204001fc0ec05e02e016c07c03c,10,0xc37986816222bac6e58f1a1ecc65dccb5196b⟩,
⟨1649,0x2000d805b827c13208b,2,0x907921c⟩,
⟨570,0x2000f1070026411608003f81e40c205b,29,0x3990474292ccb1178f0408657ccad8f9b1ff419dc341922510ea489c2f686b313d02dcc361069c0ce256b0ba693db242848a47a101f5⟩,
⟨1948,0xd4e038011608003c81d00c205b01d007c03a017,28,0x90e101436e8c602ff012dc08e00dd000014c8107832f0eee3e6c7fd0aa832ba56b033b86b313d05d345b993db24281a0c361060e⟩,
⟨1948,0xda76a701c008b04001e40e806102d80e803e01d,27,0x101424386dd14525fecc2e97d12f9e13ec3ce077732c4657ccad8f9b1ff42aa0cae86770d6627a0ba68b7327b64850361060e⟩,
⟨1948,0x6d3b5380e004582000fa079030816c03e01d,14,0x2f78ad115a81e7078c07770d6627a0ba68b7327b64850341860e⟩,
⟨3484,0x1b4ed4e08101c008b04001e40c205e02e00f803a01a,23,0x10141bf0a290e3c0d5036e985b306e5f18bfb877732c4657ccad8f9b1ff42aa04f4174d0cee2dcc9ed9214⟩,
⟨3676,0x6d3b6421c108003fc1fa0fa07882f81780b7,9,0x16302ee05744baf1621327c633cc9c98d0⟩,
⟨3766,0x364410007f83801b40bc050026412c08b04001e40b801a,39,0x1b744b017fb2b925f28b7d04b6268013dc98d189631a86344a2d87772444657ccad8f9b1ff42aa09d496400cee21d491385ed0d661a7033895ac24523d080fa89e82e9a2dcc9ed9214⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨383,0x100078838013208b04001e40c205b,63,0x128c38f0c3a102060e0630009f2f8e12dc20f817f01ba3ad8000020f0a7e6684be68d9c2c4a3d983ce0f6d047465c878119770c1c1b0891286831ba60cbc3bb964032d66588001178f1e1c657ccad8f9b1ff46574cb01965040821d491385ed0d661a7033895ac24523d080fa89e82e9a2dcc9ed9214⟩,
⟨570,0x69b823a0b704582000fc07c03c81680b003e01e00dc034011,16,0x90e17d036e89951b7c5fecc2e98622f945f20be3077715502dcc9ed9214⟩,
⟨1207,0x6c8811608003c81840b403700f8074034015,14,0xbe905f11456352c27604f416e64f6c90a0da232be656c7cd8ffa⟩,
⟨570,0x34dc0b704582000fc07c03c81680b003700f8074034011,25,0x4870bea1b744ca8dbe2ff66174c3197d12f9e5f381cc0200041e000004d023a065e1ddc55406770d662dcc9ed9214⟩,
⟨570,0x36f8100078838011608003f01f00f206102d007c03a011,33,0x81010a8128cc2e8c3a2ff2125c36e8663090e183411d077732c42aa0cae996032ca56b033b86b313d05d345b993db24283688102195f32b63e6c7fd1972⟩,
⟨3484,0x6d382000f107002f013208b04001e40c2010,41,0xd410cd648b8c1d988e30be634c51492d1080a107c20e1204240a4888b201962329a0008cb0196513d021d491385ed0d3819c4ad6174d27b648509148f4203ea36880bf820432be656c7cd8ffa⟩,
⟨3766,0xbc822c10007f03e01d80c205a01f007c03a011,13,0xf5a157c396058897c730c45f34c37985c30b64f6c90a06c4⟩,
⟨570,0x375410007e83c41c009904582000f2061,56,0xa2c60dc60a05260e3639f46a584a31d1c35c04080c3a153021c05138a171d6c1b10525823a1b3865c8781077732c42aa0bc78f0e32ba6580cb28875244e17b4359869c0ce256b09148f4203ea27a0ba68b731b4405fc102195f32b63e6c7fd0f6c2c4a59009ed9214⟩,
⟨570,0x10007e83c41c009904582000f2061,45,0x11a8227e4b446410405083e107051988f430c265dc11d1625244048149111640329a00085540b7332ba6580cb289e80d1021d491385ed0d3819c4ad6174d27b648509148f4203ea36880bf820432be656c7cd8ffa⟩,
⟨3484,0x364426707c0280138099048822c0d2049,12,0x317445b093891a81f08320875d8ffa244048149111229⟩,
⟨3766,0x1b2207e038013208b04001e40e006102d007c03a010,48,0x9b613b05f58d4b115c1b0062108b90e4019ac5d506861e3060ecc2298691ecc1b88c2f985c30c228cc6ce0405083e10703bb996b32c465340010f42155007d4cb019650d101acc4f4174d16e64f6c90a0da232be656c7cd8ffa⟩,
⟨1207,0xd9105e41f808b04001e40c205a01b807c03a011,28,0x96c12dc316848730d25f1c371185c0eee19dc3598f180d0c3d9847a195d32c065945540b7327b64850cb5996232be656c7cd8ffa⟩,
⟨383,0x8003c41c009904582000f2061,52,0x9bc13245fd07a609d839f46a58a8c145c28cc4ca84b732e41a1878c0f021ecc65dc47a0eb6047436880bf869c0ce219dc43a92272b5827a0ba6996b32c42aa05b993db242848a47a101f51df85e3c787195f32b63e6c7fd195d32c0659410205ed⟩,
⟨570,0xdeb6c8839c17807e03c41c208b04001e40c205a02800dc03e01d,35,0x60e426e071717f41af82760e7d1a0a352c546197c145c1a1878c0a3c1ecc1ddccb5996215502dcc9ed921432ca28cc6d119721e0465dcbc78f0e32be656c7cd8ffa⟩,
⟨1341,0xd9105e01fa0f1070826411608003c81d00c205a01b807c03a011,57,0x39d07781af829e97cd1a0a625c26d04ec0d0065f0ac00bfa1a963db473e8a3114962a3054c077732d61accb4c18ef22d646cc61d0a2932e43c08bc78f0e32c42040449997711e82aa05b9995d32c0659491112291e843aec5198da232be656c7cd8ffa273459009ed9214⟩,
⟨570,0x17808003c413208b04001e40c205a01b807c03a011,52,0xa345fc860a09fd0a4c1b0073e8d4b1d663a386b8053d047463bc8b591b3094630e8514881032e4224c781197711e81acc911196215502dcc9148f422f1e3c38cae996032ca4e68b2013db2428299c734017f1d7628cc6d1195f32b63e6c7fd0204⟩,
⟨1341,0x6f5b64417807f02d811608003c81d80d206403081600ae037,23,0x61c458797ef1d3427f473e99721b0628087810f6d32ee2dcc9ed921432d66588bc78f0e32be656c7cd8ffa⟩,
⟨1341,0x5e02000fe07e83c41c208b04001e40ea06102d00dc03a011,31,0x329cb6396cf197a108cbe6053d1b2a352c7598e8e1ae013d090212222c80659433b8b7327b648505338e681d7628cc6d1195f32b63e6c7fd0204⟩,
⟨1341,0x17808003f41e209904582000f206102d00dc03a011,37,0xbfa09c013b03400e7d1a9665c87b68a31149a292c5460a980a7a487cb12996b32c43d085540b732f1e4ea4b2013db242805fc5198da232be656c7cd8ffa04081a7011d01f5⟩,
⟨3766,0x6f5c1f80f204582000e807203801a40cc06102c015403a011,27,0x2bc07b388ae1e046110cb90e721cfa0de85fd034508461380c3717cc0eee6588caf995b1f363fe833b8b7327b6485034004ec⟩,
⟨570,0x17808003c413208b04001e40e806102d00dc03a011,42,0xb16977032843a54c55197224365148a220f021eda65dc75b0d4b1462292c78f0a8c153065accb10aa816e63bf0bc78f0e273405fcb2013db242828cc6d1195f32b63e6c7fd02040d3808e80fa853d⟩,
⟨570,0xbc04001e209904582000f206102d00dc03a011,38,0xa6f0c3a1d0228a465e881032e4108c4498f022f983d9c7b30e8e1e3013d011d053d14664888cb599621e845e3c787195d32c065946d1020432be656c7cd8ffa0cee2dcc9ed9214⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨1341,0xdeb6c8840a12808e04001e20e104581e40ea06102d00dc03a011,36,0x2a3a329c40816c72d9e11bc6ca8cbd1ce4352c7b304231d1c35c078c04f424084888b20196b32c46574cb019650cee2dcc9ed92141e0465dcbc78f0e32be656c7cd8ffa⟩,
⟨3766,0x10007e83c41d00e507083341780b0,3,0x55a0b6396cf⟩,
⟨1135,0x36f9ac810284a023810007e83c41c208b03c81c80c806102d00dc03a011,40,0xf5a18a810e04ee06a80000211837b024419f865e8eb62a3a20402378a431d0239c8197877724446588caf995b1f363fe8554195d32c019dc5b98a671cd05fb4be019722c4a59009ed9214⟩,
⟨530,0x1b2209b04702340b604581e40c205a02680dc03a011,24,0xa1c08485188d4b0c5413b027703540000108c1bd81220cfc0cbc3bb995f32b63e6c7fd0aa80cee2dcc9ed9214⟩,
⟨1135,0x36f9ac810284a023810007e83c41c208b03c81c80c205a02600dc03a011,20,0x31d46484658957a2da85b3cbaf0e9108de4810914122232c4657ccb916c7197a656c7cd8ffa⟩,
⟨4619,0x1b4ed3705002000fc07883841a00a004f822c10007d03d81e40da06502c00f006e011,28,0x17262b6890d848731561b74c928a052af422d0baf08c61d0c3a449100777244465accb1195f32b63e6c7fd0aa816e64f6c90a0ed4⟩,
⟨530,0x4001e209904582000f206102d00dc03a011,60,0xda82afc23a88bc115c482c7ad0baa15e61a1834e0f66096e11bcb638cbd042414f4cb90f022ff85f8cc2298692f8e6188be017ed32ee6180c2f185c30b6618411d077732d665880fa8efc2f1e3c38cae996032ca4e68b200da20408657ccad8f9b1ff419dc5b993db2428299c734017f⟩,
⟨570,0x1f00e605e42000fc078834011608003c818409801d,29,0x175d2ce855e8abe8cab1da82ea83430f1830d23d98cbb985c30c24810914122216e64f6c90a196b32c4657c65e995b1f363fe8cb28204⟩,
⟨1135,0x20503c81c80d2049,3,0x39c86348c6b⟩,
⟨1341,0x22107e83c41c20d0066832011604c,7,0x3290b6796422c804f6c90a1939⟩,
⟨4619,0x36441a80cc03e0140099048822c0d2049,7,0x45a88d40c821d763fe89111229⟩,
⟨4638,0x1a80cc03a01b00b00548280132091,2,0x8b511a8⟩,
⟨570,0x4421f00bc84001e20e1068032011608003c818409801d,9,0x53d047432f4cad8f9b1ff4659410218ea⟩,
⟨530,0x2000f104c822c100079030816806e01d,49,0x116a2a3a204016882f3058e08e8781180b32ee6178c308a3324166490c5d1896311c6230c45931632f61014203041c04240cbc9111962329a00089148f422f1e3c38cae996032ca4e680bf964027b648506d1020432be656c7cd8ffa⟩,
⟨4651,0x1b7c07903c41c20b7054826412208b,11,0x4820a8e996232be656c7cd8ffa273459009ed9214⟩,
⟨5015,0x17908003c41c209104582000f206102d012405201d,25,0x2c704740b44643032f1b444c58c459924311c65ecc05985e111065c8781197730c25e3c787020432be656c7cd8ffa⟩,
⟨1040,0x369da6e0f8072038c1c408003c41d00d806b03501a00c90500264116010,14,0x208166a2cea34608cc119b2afc55f47fd122223521070ca68002⟩,
⟨1040,0x5e42000f104c822c100079030816803a010,49,0x16ae08205c54b83920918744e5c408122b32e43c08cbb986132c448a47a1178f1e1c657ccad8f9b1ff44e68b2013db24282778109195d32c0659410212202442489098b18db31146358c4598e031186490c47197b08386534001017f⟩,
⟨3352,0x23011087c039010007903c41b00d006482c0132091,9,0x17552cea5a248cc119b2afc55f48d496aa⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<103 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x82010001f803e007a00f001d803a007200e001b8036006a00d00198032006200c0017802e005a00b0015802a005200a00138026004a009001180220042008000f801e003a007000d801a0032006000b8016002a0050009801200220040007800e001a0030005800a0012002000300050008000c0008000 else (if page<2 then 0x10001fc03f007d00f801ec03d007900f001dc03b007500e801cc039007100e001bc037006d00d801ac035006900d0019c033006523740190031806200c2018002f805e00ba017002d805a00b2016002b805600aa0150028805300a40140027804e009a0130025804a009201200238046008a01100218042 else 0x18002fc05f00bd017802ec05d00b9017002dc05b00b5016802cc05900b1016002bc05700ad015802ac05500a90150029c05300a50148028c05100a10140027c04f009d0138026c04d00990130025c04b00950128024c04900910120023c047008d0118022c04500890110021c04300850108020c0410081)) else (if page<4 then 0x20003fc07f00fd01f803ec07d00f901f003dc07b00f501e803cc07900f101e003bc07700ed01d803ac07500e901d0039c07300e501c8038c07100e101c0037c06f00dd01b8036c06d00d901b0035c06b00d501a8034c06900d101a0033c06700cd0198032c06500c90190031c06300c50188030c06100c1 else (if page<5 then 0x27e04f809e813c027604e809c8138026e04d809a8134026604c80988130025e04b8096812c025604a80948128024e04980928124024604880908120023e047808e82df0238046c08d01190230045c08b01150228044c08901110220043c087010d0218042c08501090210041c08301050208040c0810101 else 0x30005f80be817c02f605e80bc817802ee05d80ba817402e605c80b8817002de05b80b6816c02d605a80b4816702d005980b2816402c605880b0816002be05780ae815c02b605680ac815802ae05580aa815402a605480a88150029e05380a6814c029605280a48148028e05180a28144028605080a08140))) else (if page<9 then (if page<7 then 0x38006fc0df01bd037806ec0dd01b9037006dc0db01b5036806cc0d901b0036206bc0d701ad035806ac0d501a90350069c0d301a50348068c0d101a10340067c0cf019d0338066c0cd01990330065c0cb01950328064c0c901910320063c0c7018d0318062c0c501890310061c0c301850308060c0c10181 else (if page<8 then 0x40066880ff81fe03fa07f00fd81fa03f207e00fb81f603e866740f981f103e007bc0f701ed03d807ac0f501e903d0079c0f301e503c8078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d103a0073c0e701cd0398072c0e501c90390071c0e301c50388070c0e101c1 else 0x488666012182420482090011f823e047a08f011d8239047008dc11b0235046808cc1190231046008bc117022d045808ac11502290450089c11302250448088c1108220043e087810e821c330a086410c02170418085810a821404260844108020f041c0834105820a041208201038206040a080c1010201)) else (if page<10 then 0x5040a04140027f04fc09f413d827a04f209e013b827604ea09d0139827204e209c0137826e247009b42a4026b04d409b0134826804ce0998cc9826504c8098c131026104c0097c12f025d04b8096c12d025904b0095c12b025504a8094c129025104a0093c127024d0498092c12502490490091c1230245 else (if page<11 then 0x5840b0416002bf057c0af415e02bb05740ae415c02b7056c0ad415a02b305640ac415802af055c0ab415602ab05540aa015482a7054c0a9415202a305440a84150029f053c0a7414e029b05340a6414c0297052c0a5414a029305240a44148028f051c0a34146028b05140a241440287050c0a141420283 else 0x6060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f405e60bc817782ee05da0bb017582ea05d20ba017382e6330e0b9417202e305c40b8417002de05ba0b7016d82da05b20b6016b82d605aa0b5016982d205a20b4016782ce059a0b3016582ca05920b20163998c058c0b1416202c3)))) else (if page<18 then (if page<15 then (if page<13 then 0x6840d041a0033f067c0cf419e033b06740ce419c0337066c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327064c0c94192032306440c84190031f063c0c7418e031b06340c6418c0317062c0c54cbc031406260c481888310061e0c38186030d06160c281848308060e0c181828304 else (if page<14 then 0x7040e041c0037f06fc0df41be037b06f40de41bc037706ec0dd41ba037306e40dc41b8036f06dc0db41b6036b06d40da41b4036706cc0d941b2036306c40d841b0035f06bc0d741ae035b06b40d641ac035706ac0d541aa035306a40d441a8034f069c0d341a6034b06940d241a40347068c0d141a20343 else 0x7840f041e003bf077c0ef41de03bb07740ee41dc03b7076c0ed41da199e07660ec81d883b0075c0eb41d603ab0d900ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc0397072c0e541ca039307240e441c8038f071c0e341c6038b07140e241c40387070c0e141c20383)) else (if page<16 then 0x80210001ff83fe07fa0ff01fd83fa07f20fe01fb83f607ea0fd020803f307e40fc41f803ef07dc0fb41f603eb07d40fa41f403e707cc0f941f203e307c40f841f003df07bc0f741ee03db07b40f641ec03d707ac0f541ea03d307a40f441e803cf079c0f341e603cb07940f241e403c7078c0f141e203c3 else (if page<17 then 0x87a10f021d8e58087412dc47a0439087010dc21b0435086810cc2190431086010bc217042d085810ac21504290850001c2138447084c1094212042308441084210041f083c107420e041b0834106420c0417082c105420a041308241044207840e081a1030205840a081210202038406080a10102018402 else 0x8fc11f423e047b08f411e423c047708ec11d423a0473333865fc238847008dc11b4236046b08d411a4234046708cc1194232046308c41184230045f08bc117422e045b08b4116422c045708ac115422a045308a41144228044f089c1134226044b089411242240446088a111022184420882110021f843e))) else (if page<21 then (if page<19 then 0x97a12f025d84ba097212e025b04b5096812cc25904b1096012bc25704ad095812ac25504a90950129c25304a50948128c25104a10940127c24f049d0938126c24d04990930125c24b04950928124c2490491075e3d00248048f091c1234246048b091412242440487090c1214242048309041204240047f else (if page<20 then 0x9f613e827c84f809ee13d827a84f409e613c827884f009de13b827684ec1f1413ac2750efe09d213a027384e609ca139027184e209c2138026f84de09ba137026d84da09b2136026b84d609aa135026984d209a2134026784ce099a133026584ca0992132026384c6098a131026184c20982130025f84be else 0xa7414e429c05370a6c14d429a05330a6414c4298052f0a5c14b4296052b0a5414a429405270a4c149429205230a441484290051f0a3c147428e051b0a34146428c05170a2c145428a05130a241444288050f0a1c1434286050b0a14142428405070a0c141428205030a04140428004ff09fc13f427e19a1)) else (if page<23 then (if page<22 then 0xaf615e82bc85780aee15d82ba85740ae615c82b885700ade15b82b6856c0ad615a82b485680ace15982b285640ac615882b085600abe15782ae855c0ab615682ac85580aae15582aa85540aa615482a885500a9e15382a6854c0a9621d42a505490a8e15182a285440a8615082a085400a7e14f829e053b else 0xb6e16d82da85b40b6616c82d885b0148016bc2d705ad0b5816ac2d505a90b50169c2d305a50b48168c2d105a10b40167c2cf059d0b38166c2cd05990b30165c2cb05950b28164c2c905910b20163c239058e0b1a16302c5858a0b1216202c385860b0a161052a85830b04160411105800afe15f82be857c) else (if page<24 then 0xbe817cc2f905f10be017bc2f705ed242e66342f605eb0bd417a42f405e70bcc17942f205e30bc417842f005df0bbc17742ee05db0bb417642ec05d70bac17542ea0f4d0ba617482e885d00b9e17382e685cc0b9617282e485c80b8e17182e285c40b8617082e085c00b7e16f82de85bc0b7616e82dc85b8 else 0xc6818cc31906310c6018bc317062d0c5818ac31506290c50189c31306250c48188c31106210c40187c30f061d0c38186c30d06190c30185c30b06150c28184c30906110c20183c307060d0c18182c30506090c10181c30306050c08180c30106010c0017fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f5))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then 0xce819cc33906700cde19b833686620f3819b0335866a0cd2489433406660cca199033186610cc0197c32f065d0cb8196c32d06590cb0195c32b06550ca8194c32906510ca0193c327064d0c98192c32506490c90191c32306450c88190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b0635 else (if page<27 then 0xd621ac035706ad0d561aa835486a80d4e1a9835286a40d461a8835086a00d3e1a7834e869c0d361a6834c86980d2e1a5834a86940d241a44348068f0d1c1a34346068b0d141a24344121933481a1c34306850d081a0c34106810d0019fc33f067d0cf808e833d867a0cf2669833c06770cec19d41091983 else 0xde41bc437806ef0ddc1bb437606eb0dd41ba437406e70dcc1b9437206e30dc41b8437006df0dbc1b7436e06db0db41b6436c06d70dac1b5436a06d30da41b4436806cf0d9c1b3436606cb0d941b2436306c50d881b0c36106c10d801afc35f06bd0d78668c35d86ba0d721ae035b86b60d6a1ad035986b2)) else (if page<29 then 0xe621cc0397872e0e5a1cb0395872a0e521ca039387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a0e321c6038b87160e2a1c5038987120e221c40387870e0e1a1c30385870a0e121c2038387060e0a1c1038187020e021c0037f86fe0dfa3b3437e06fb0df41be437c06f70dec1bd437a06f3 else (if page<30 then 0xee21dc03b7876e0eda1db03b5876a0ed21da03b387660eca1d903b187620ec21d803af875e0eba1d703ad875a0eb21d603ab87560eaa1d503a987520ea21d403a7874e0e9a1d303a5874a0e921d203a387460e8a1d103a187420e821d0039f873e0e7a1cf039d873a0e721ce039b87360e6a1cd03998732 else 0xf621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d187a20f421e803cf879e0f3a1e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2ccbc878a0f121e203c387860f0a1e103c187820f021e003bf877e0efa1df03bd877a0ef21de03bb87760eea1dd03b98772))) else (if page<34 then (if page<32 then 0xfe21fc03f787ee0fda1fb03f587ea0fd21fa03f387e60fca1f903f187e20fc21f803ef87de0fba1f703ed87da0fb21f603eb87d60faa1f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c20f821f003df87be0f7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b2 else (if page<33 then 0x106420c4418082f105c20b4416082b105420a44140827104c2094412082310442084410081f103c207440e081b1034206440c0817102c205440a081310242044408080f101a2030405880a101220204038806100a20104018802100220003ff87fe0ffa1fec3fe07fa0ff21fe03fb87f60fea1fd03f987f2 else 0x10e221c0437886e10da21b0435886810ce2198432886a10c8218c434886210c2218042f885e10ba2170cc0885b10b4216442c085710ac215442a085310a42144428084f109c2134426084b109421244240847108c2114422084310842104420083f107c20f441e083b107420e441c0837106c20d441a0833)) else (if page<36 then (if page<35 then 0x116422c445808af115c22b445608ab115422a445408a7114c229445208a311442284450089f113c227444e089b1134226444c0897112c2254445888a1128224c44908891110221c448888611202214442088311042204447888010fe2238446888c10fc21f443e087b10f421e443c087710ec21c843a0873 else 0x11e423c447808ef11dc23b447608eb11d423a447408e711cc239447208e311c4238447008df11bc237446e08db11b4236446c08d711ac235446a08d311a4234446808cf119c233446608cb1194232446408c7118c231446208c31184230446008bf117c22f445e08bb117422e445c08b7116c22d445a08b3) else (if page<37 then 0x126424b04988930125e24b8496892b125424a4cc88928124e24984918925124824884908920123e247848e891c1236246848c8918122e245848a8914122624484888910121e2438486890c121624284848908120e2418482890412062408480890011fe23f847e88fc11f623e847c88f811ee23d847a88f3 else 0x12e425c44b8096f12dc25b44b6096b12d425a44b4096712cc25944b2096312c425844b0095f12bc25744ae095b12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094b129425244a40947128c25144a20943128425044a0093f127c24f449e093b127424e449c0937126c24d449a0933)))) else (if page<44 then (if page<41 then (if page<39 then 0x136426c44d809af135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44be097b12f425e44bc097712ec25d44ba0973 else (if page<40 then 0x13e427c44f809ef13dc27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7136c26d44da09b3 else 0x145c28b45160a2b145428a45140a27144c2894512197a14462888cc10a211440287c50f1990143a286850c8a1c1430286c50b8a161426284850a8a11142028505078a0e141a28305058a0a330028245040a07140c28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f3)) else (if page<42 then 0x14dc29b45360a6b14d429a45340a6714cc29945320a6314c429845300a5f14bc297452e0a5b14b4296452c0a5703e4295852a0a5314a429445280a4f149429245270a4d1498292c5240a47148c29145220a4314842904cc70a39147e28f851e8a3c147028ec51b8a3a146c28d451a0a33146428c45180a2f else (if page<43 then 0x155a2ab05558aaa15522aa05538aa6154a2a905518aa215422a8054f8a9e0d8e2a6c54d0a9d15382a6454c0a97152c2a545480a8f15282a4c5490a8e15222a345460a8b15142a245440a87150c2a0c5428a8415042a045400a7f14fc29f453d8a7c14f429e453c0a7714ec29d453a0a7314e429c45380a6f else 0x15d62ba8574999f15d00e645738ae615ca2b905718ae215c22b8056f8ade15b82b6c56d0ad915b02b5c56b0ad515a82b4c56919ab15a22b405678ace159a2b305658aca15922b205638ac6158a2b105618ac215822b0055f8abe157a2af055d8aba15722ae055b8ab6156a2ad05598ab215622ac05578aae))) else (if page<47 then (if page<45 then 0x16502c9c5930b2516482c8c5910b2116402c7c58f0b1d16382c6c56e8b1a16322c6058b8b16162a2c509d18b1316242c445880b0f161c2c345860b0b16142c245840b07160c2c145820b03332c2c085808b0015fa2bfc57f0afc15f62be857c8af815ee2bd857a8af415e62bc85788af015de2bb85768aec else (if page<46 then 0x16d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d3c5a70b4d16982d2c5a50b4916902d1c5a30b4516882d0c5a10b4116802cfc59f0b3d16782cec59d0b3916702cdc59b0b3516682ccc5990b3116602cbc5970b2d16582cac5950b29 else 0x174c2e943578ba417442e8c5d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b8832fc2e1c5c30b8517082e0c5c10b8017022dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b69)) else (if page<49 then (if page<48 then 0x17cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ef45de0bbb17742ee45dc0bb7176c2ed45da0bb317642ec45d80baf175c2eb45d60bab17542ea45d40ba7 else 0x184830986128c23184430846100c1f183c307460e0c1b1834306460c0c17182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb17d42fa45f40be7) else (if page<50 then 0x18cc31946320c6318c431846300c5f18bc317462e0c5b18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346260c4b189431246240c47188c31146220c43188431046200c3f187c30f461e0c3b187430e461c0c37186c30d461a0c33186430c46180c2f185c30b46160c2b185430a46140c27 else 0x194432846500c9f193c327464e0c9b1934326464c0c97192c325464a0c93192432446480c8f191c32346460c8b191432246440c87190c09f063b8c851908482c6ce0c83190432046400c7618fe31d463a046f18e631c863f0c7d18e231c06378c7c18f631e863c8c6e18da31b063c0c6b18d431a46340c67)))))) else (if page<77 then (if page<64 then (if page<57 then (if page<54 then (if page<52 then 0x19c2338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd219a233406678cce199a33306658cca199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb2196232c06578cae195a32b06558caa195232a06538ca60a7a32946520ca3 else (if page<53 then 0x1a42348068f8d1e1a3a347068d8d1a1a32345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf519e80bc46798cf219e233c06778cee19da33b06758cea19d233a06738ce619ca33906718ce2 else 0x1ac066946af8d5e1aba35706ad8d5a1ab235606ab8d561aaa35506a98d521aa235406a78d4e1a9a35306a58d4a1a9235206a38d461a8a35106a18d421a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b06958d2a1a5234a06938d261a4a34906918d22)) else (if page<55 then 0x1b4236806cf8d9e1b3a366c6cd0d991b30365c6cb0d951b28364c6c90d911b20363c6c70d891b1a36306c58d8a1b10361c6c30d851b08360c6c10d811b0035fc6bf0d7d1af835ec6bd0d791af035d06bb8d761aea35cc6b90d711ae035bc6b70d6d1ad835ac6b50d691ad0359c6b30d651ac8358c6b10d61 else (if page<56 then 0x1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd11ba0373c6e7197d1b9a37306e58dca1b923720cd60dc70cce37186e28dc41b8666546e10dc11b8036fc6df0dbd101c36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da61b4a36906d18da2 else 0x1c38386c70d0e191c30385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be637d06f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd))) else (if page<60 then (if page<58 then 0xd261ab0cca0e571c9c395872a820402fe39507298e521ca239407278e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e351c6838cc7190e311c6038bc7170e2d1c5838ac7150e291c50389c7130e251c48388c7110e211c40387c70f0e1d else (if page<59 then 0x1d303a5c74b0e951d283a4c7490e911d203a3c74719861d1a3a307458e8a1d123a207438e861d0a3a107418e821d023a0073f8e7e1cfa39c07378e7c1cdc39b473d8e7a1cf239b073c0e6b1cd439dc73b0e751ce839cc7390e711cd239a07338e661cca39907318e621cc2398072f8e5e1cba396c72d0e59 else 0x1dcc3b947720ee31dc43b847600ebf1dc03b7c75f0ede1dba3b7075e8edb1db43b6476c0ed71dac3b5476a0ed31da43b447680ecf1d9c3af075d8eba1d723ae07558eaa1d6e3ad475a0eb31d523ac87588eb01d5e3aa07538eae1d5a3ab07530ea51d483a8c7510ea11d403a7c74f0e9d1d383a6c74d0e99)) else (if page<62 then (if page<61 then 0x1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c047800eff1d923bf477e0efb1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3b207768eec1dd63b1c7630ec51dd43ba47620ec31dd03b087608ee7 else 0x1eb83d6c7ad0f591eb03d5c7ab0f551ea83d4c7a90f511ea03d3c7a70f4c1e963d287a48f481e8e3d187a28f441e863d087a08f3f1e7c3cf479e0f3b03ea3ce879c8f381e6e3cd879a8f341d983ccc7990f311e603cbc7970f2d1e583cac7950f291e503c9c7930f251d963b287920f231e443c847900f1f) else (if page<63 then 0x1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f921f223e407c78f8e1f1a3e307c58f891f103e1c7c30f851f083e0c7c10f811f003dfc7bf0f7d1ef83dec7bd0f791ef03ddc7bb0f751ee83dcc7b90f711ee03dbc7b70f6d1ed83dac7b50f691ed03d9c7b30f651ec83d8c7b10f611ec03d7c7af0f5d else 0x1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd21fa23f407e78fce1f9a3f307e58fca1f923f207e38fc61f8a3f107e18fc21f823f007df8fbe1f7a3ef07dd8fba1f723ee07db8fb61f6a3ed07d98fb21f623ec07d78fae1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e)))) else (if page<70 then (if page<67 then (if page<65 then 0x203a407080d901a2032406080b9016202a4050809901220224040807900e201a4030805900a201240208039006200a40108019002200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde else (if page<66 then 0x20ba417082d905a20b2416082b905620aa4150829905220a24140827904e209a4130825904a209241208239046208a411082190422082410081f903e207a40f081d903a207240e081b9036206a40d08199032206240c0817902e205a40b0815902a205240a08139026204a409081190222042408080f901e else 0x213a427084d909a2132426084b9096212a4250849909221224240847908e211a4230845908a211242208439086210a421084190822102420083f907e20fa41f083d907a20f241e083b907620ea41d0839907220e241c0837906e20da41b0835906a20d241a0833906620ca4190831906220c2418082f905e)) else (if page<68 then 0x21ba437086d90da21b2436086b90d621aa435086990d221a2434086790ce219a433086590ca2192432086390c6218a431086190c22182430085f90be217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae215a42b085590aa215242a085390a6214a429085190a22142428084f909e else (if page<69 then 0x223a447088d911a2232446088b9116222a4450889911222224440887910e221a4430885910a221244208839106220a441088191022202440087f90fe21fa43f087d90fa21f243e087b90f621ea43d087990f221e243c087790ee21da43b087590ea21d243a087390e621ca439087190e221c2438086f90de else 0x22bc45748ae115b22b445648ac115722ac45548aa115322a445448a8114f229c45348a6114b229445248a41147228c45148a21143228445048a0113f227c44f489e113b227444e489c1137226c44d489a1133226244c0897912e225a44b0895912a225244a08939126224a449089191222242448088f911e))) else (if page<73 then (if page<71 then 0x233c46748ce119b233446648cc1197232c46548ca1193232446448c8118f231c46348c6118b231446248c41187230c46148c21183230446048c0117f22fc45f48be117b22f445e48bc117722ec45d48ba117322e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f else (if page<72 then 0x23be47788ee91dc23b647688ec91d823ae47588ea91d423a647488e891d0239e47388e691cc239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc237646e48dc11b7236c46d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3234446848d0119f else 0x243056ec90b12152428484c909067124224840907999b241c4834cbd998b24186620905198a241248ac9041207240c665c902920424064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e0)) else (if page<75 then (if page<74 then 0x24aa4950929925224a24940927924e249a4930925924a249249209239246248a491092192422482490091f923e247a48f091d923a247248dc91b1235246848cc9191231246048bc917122d24580008915021b332444c891499a832f848a091392262448488c91112212440662490f921d24380bc090d921a else 0x252a4a50949929225224a40947928e251a4a30945928a25124a209439286250a4a10941928225024a0093f927e24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e24da49b0935926a24d249a0933926624ca4990931926224c2498092f925e24ba497092d925a24b2496092b9256) else (if page<76 then 0x25a64b4896892d01a304b3c96712cd25984b2c96512c9243c4b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae255a4ab095592aa25524aa095392a6254a4a9095192a225424a8094f929e253a4a7094d929a25324a6094b9296 else 0x26264c489889310261e4c38986930c26164c289849308260e4c18982930426064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d4))))) else (if page<90 then (if page<83 then (if page<80 then (if page<78 then 0x26a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b26544ca4ccd1328264e4c98992932426464c889909320263e4c7898e931c26364c6898c9318262e4c5898a9314 else (if page<79 then 0x27244e449c8138f271c4e349c6138b27144e249c41387270c4e149c2138327044e049c0137f26fc4df49be137b26f44de49bc137726ec4dd49ba137326e44dc49b8136f26dc4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa1353 else 0x27a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c527884f0c9e113c127804efc9df13bd27784eec9dd13b927704edc9db13b527684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527484e889d093a0273e4e789ce939c27364e689cc9398272c4e549ca1393)) else (if page<81 then 0x2828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d5 else (if page<82 then 0x28aa5150a29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b1415 else 0x292a5250a49949229225240a47948e291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b9456))) else (if page<86 then (if page<84 then 0x29aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496 else (if page<85 then 0x2a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca75021a29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d6 else 0x2aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b1515)) else (if page<88 then (if page<87 then 0x2b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab40eb63332559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab1555 else 0x2ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add15b92b7056dcadb15b528a656d0ad98e5c2b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca1593) else (if page<89 then 0x2c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578ccc795e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d2 else 0x2ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb091611)))) else (if page<96 then (if page<93 then (if page<91 then 0x2d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb291651 else (if page<92 then 0x2da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb491691 else 0x2e205c3cb87170d2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d1)) else (if page<94 then 0x2ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb891711 else (if page<95 then 0x2f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba91751 else 0x2fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc91791))) else (if page<99 then (if page<97 then 0x3020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d1 else (if page<98 then 0x30a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc091811 else 0x3120623cc47188d3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d30f861ecc3d187930f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc291851)) else (if page<101 then (if page<100 then 0x31a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc491891 else 0x3220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d1) else (if page<102 then 0x32a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc891911 else 0x65dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca91951))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 39, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6567) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6520, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank55834) j)) : ∀ i<6567, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
