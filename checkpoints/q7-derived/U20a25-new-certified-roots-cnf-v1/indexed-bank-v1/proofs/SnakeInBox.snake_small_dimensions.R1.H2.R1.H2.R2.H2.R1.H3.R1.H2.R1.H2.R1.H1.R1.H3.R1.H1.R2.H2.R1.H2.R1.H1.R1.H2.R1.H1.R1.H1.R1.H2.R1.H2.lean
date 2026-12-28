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
    let pair : Nat × Nat := if page<103 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x70a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d0315070201c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c190403019d2f32a90b0c044421140c0a022f8501eb04400c307f090107201f0c031c0f140d0f050303c520020518031d0704042a03061201020c07031b02a201d920010f040b0909025b33a10401a4040c030306090203b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d060330f948496f09010211080301b55b34ed1112130b0d080302bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050131ba1f200908703c070104b43284380c022806016e0c020424050103a938040321050130a303b357201d050133d001801a030102e9019e328f180809372024190a010c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d11b010209040c080101c0201c030905011001d70a0e10080706080101c02010080705060137a401025b200183051305020402040300,539) else (if page<2 then (0x202002021801023001031010020208010233e5091728030185060331c6041721070f79070333e50642030e7706033c01031c01030c01032f8502b301e11e080408070103db2fb103a3105420180702110e050c140b0d070230a40482120e150806021b02bb1601b119100f070330fa01b60c36070901060809030a09080305039b3a080715030507080106010102a101a9480107100313080233fb01b6014107100f05080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e070301872f34bb0264071110080501cf140d0305018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e003071b028301ce1210010707080301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf051c010e11300b0236d7032404282506023484671040392f060304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f1805032eea1b02bb166a4020101803050b00,489) else (0x36e605300f1c050233fb300801c7040301af0848030301e333c620205009112e080301cf210b0420050334a601b730030401c0271803035b019d329b7c11050332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040401c03008030401c1300707040336f22d0b04180502018732ff38019f09110e082109032f8502bb01c1030636ff0108061910060333b62f091728034620080502bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f1111080301af11200110050301c1061910010e0602019f1c44030333af01fc0d375b200604019f300c24040334e8251f030303c51b020437241b0a0e0c060301c0201c03040301e11c02041c0e1b010205033a03d61a02010c060201fc030309040204b52ebc1c03a90188050301c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301b632f5306e3a0504019f2138030401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803378a010603c0010603bc042510040331863b040801991c0c030c090101c020100304019f2127090f05030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023808050300,519))) else (if page<4 then (0x1b55b01f72f8502eb0188210704019f22020501b70a200304018e1130030533b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18040436e3380505120106070204872f8503ea0c38050336f60c142404032d3488716c020a070c04090237820c2c0202050236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a04075b33ae1b027c0f10230204010902180e020f038507211c050509150902623707071a1a02040121020f0c010201f72f8502b320600187070233e31a1050040230871b028301804e12100146090233fe090e030501a70a0707020f060334b30198020535b219010e040301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a01818030433ef0f190f083006025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0a100f11270a023192743b18040432c51b03cd0214100807191f0a0236da0c441c0c050600,584) else (if page<5 then (0x3860d01021906071108070a0231a93001873a080624070101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e13080236da28020636fa081904060e1f07012d01f931866f1c042c251c0902318a018008391f1806024330df7a064021060331850185241802021c0401170a02019d5b30e672020c2f180f0a100b02318a018040200f05035c02fd31d9780f19170a0e0903328a0e180e0c171107091b0a01318a01801f2216221a070136de180c0c2c050236e313090314050301bb140204601f03060b0c240702000636eb3c03100402038c0441060e07060236da250335040301c708111c03180601039538040612030315080132fe7c04600748060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d05022008781f040301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e12030333c6112f0a0707031e08100f081b0204011e110236d70711112e05032d33fb01b7030533fb42025a19050533f9300186013018060301c00120030410570a4f270a0e07032d35ae45030401c038020436a05f210707050301c039020401f1070106040301b22317030401c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e19210714050b00,553) else (0x31865b20083d1b0602318a0180083817050232b20608380801020c080201f92f8502b301804f050331bc02ec202049012807032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e940412806022fac028c183f18110e321808330b0131b87a060859050201f92f8503b3372a05023293441b1204025a31952020210f30070331b87a0640170a060204872f8602e940040431b83720206901320701038c0c090329050436f2010603a410020510038c1c09031904062d090101f730cf018010313706022f853f02fc03053192740c2f04040c0c041804032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b04190902319360206711050231f320700804024331d9021c1f061a0a072b0a0101805b150c030917070236da301d0328050103ad30ce3017100801a0070230a502f160123e050232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c20060234f10807051b05021f01402830050332f003a64107142406032f8502b30180030531b87a064017050331b80180400116050301b7280818040234970807110f050201c11e02042e33e77c041705042d33f901af0508150e070401ef010701bd2001b61a0807120e080230a402f1017930050302a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030432fd28580827050433df01f8020501c01f0811040302850804032d080724050900,582)))) else (if page<9 then (if page<7 then (0x30b630024e304f0504081002120c030201de020e020d0504080210260201c601090608030d0f0b1024020206110004872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c1304032ef1029544201807030c0d1c0a0235a9083851040335d5404504080f5c070102b343020402db1b3d41040201b632fc20401822060232df02db16422819060202f63d380952050101b42d5a2f338c08403d06510a0102ba33bd1453245006012e2d30fc03b33806064f080133a31812025a18040849090132f3041d137b050236da15020433af01fc0c181b4d0c070436e303090318050236e313090308050207080309150306022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012806022d34b2042054111f070236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f10150338060333a34f0c10180502028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de010503941d07030336e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c010304040202349511020240050136e3080403040333d9770d060121060203a4180403113f06012ebb02a7287c0408100f303c050b00,569) else (if page<8 then (0xe0208030130ff01f00f090731430c5301060b0130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802030133fb42027c30080721080201e0030d01020c09070202ff1f2c03012106040387010702ff40201008060107080002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e04061001d01707010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101c02010080703060101b1020e020d053c07020291022e0208050501e102060205051c02060900,492) else (0x6001900f091f1a0f0f080230e60180053b031d11070301c0011f030532dc01c0160a10010e070201853b2112040301b730850482290408070c080302e901f831eb3b1918060402eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a060201e0308702a601a313130642070c0903090d010a290609060516070201c020100f0306060101ac29040803041d070230e60180402010050303d730dd2702601e11340d140a02019f28082104042d31fd018e11411e010925410a055b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080330e601c020110e050301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f06030501348707070a073f060234b37e3a0107071f070201c0011f18040401c02117070403018e3217220404018e32201801060f020809001e01030e0103060240030102a301c11e19072206012001023010020201da01ff09011e190907023e01030e0103060220030101bd12110717011807015b33e76001271d040e090102160c0102b201c30c111f05021001e107070907120701300102100102380103180802021e0103060210030101c30c111e01090f070101c02018030401e10e0907050d060101c0200717010e06020180311106080a06013801021801020801023e01031e0208070400,506))) else (if page<10 then (0x35ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f10182b16090133b82f1041055b060301b531de01f0070e1925041207130b0230e60180053b2310060231e628180f14040903080230e60180053b200504328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a70a0e0a073007022ee91d02b2776226060204872f8503cb3f1117060234a6019d1a3a0404019f1111200e10060233d0180801a118050332f004aa0d0709070602018d3339030302b301c020180106060201c01724030301e001170102041107012d32eb018e2f3b077f0807050d0f0c01338d03944f1e120e13070201b22c040e050e060201c0201807040301e0180304030e060131bc03ee112c040f06045a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a10080e0220190b04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060131d903ca07210f38060201d7190f030233060230e002cb20510f0729070201853c021d1f050230a102bb01c00f210503019d5a2eac02bb01c0160a1008030199040b21041d0f0f09080a00,618) else (if page<11 then (0x1e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d70711020c020807122f0a0131c3113f78040233ef0f020635a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b0602029033cb7c07210f110f0802039b043e030334b365193b040301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c0030533ef071130040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c0300807031e060132934030080c05022d33a95001a807210f20080333ae297738040433ae29018827040401b70a2618040335ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a70e23030501af30081104044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027110405180703020c0807070333d47a4a030401b93709030401e70a080605050201c0300f030401c038020501f0080703021c060130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb018040201018080800,513) else (0x1c0012e030432f004b7020536ef380709040301c0330507040235af722909040536fb041724040f06012f8602b277094044060201c12e0907050a060133ef0f190f191f060201c0270a030401b70930010e050334a601af1127110718070201f00807030213060235901d04387f0702180f090236fb1b0a1a0408070701060903020418060a08000180010103ad02040847050210100202180103080840030120023e030138082003012d31f11302b4110f121806080a5e0c03400103041c0240203e060308021e030101cb2fa1018801b63a010701970802329a170f06720502103002022020020220100202380810030140020e030136cc4d031c02070d07010838020262010320180202300103101002023001031008080301400103200206030120100f077d050220040202020204030131b108473f0402201f0202300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e020807080233da01bd230707020b0441090133fe10090f040301e010020501e30d0807033e060133fe19020501e0100807053c080700,429))))) else (if page<18 then (if page<15 then (if page<13 then (0x34e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090135f6018023021d02070206090201c020100f03020c070036c6010134e3010133b0010132bd010104a60101049201010180010136b867020130010124010122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020032dc50301f283f060103860d0102023330070131f3120e7826050103c80104032119040f24060103df010403da010403d7010403d2010403cf010403cb01040c02225004040385012120040c06030403050222050134a601b7280818050201c11e020f0f050201b728080a0e050203c407090804020187339f3801a70811060336ef1008071108060333a7019102042d33f901df0305339f3801a7030535b129020501c01f020536ef1008071207071f080101af121e120e050330bd02b81e01402841070401af30081107051a070101e0130507052b060233ef0f1908071917070230a403e33807100f0a0700,454) else (if page<14 then (0x4020e0301400808030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e070133d1600b120b0502027e6010020d0603018060100c03050302bd60120306028e01801f020a020109080232d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b02403641009020405170a0236e60c241421050103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad010603a8010603a5010603a00106039d01060398300c0309050202fd31d3018104081a1d110203180b01542b030608030904140901348401bb0b152411060101c0201c03030e060130e11c02d2019f031a1c03040d0a0133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020433ad01bb25030501c020020501cf1c02181c050401eb02180414040309080c0a00,467) else (0x2008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a010180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c070131ad01f00f0504073152180902018060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010907022f864503c7041a010306080201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320020e0d0400,459))) else (if page<16 then (0x1c0300f03021c060132f43865540707190701019e2f85038a100189050202be32f3180741710602180a5e030233bd09681804023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070130a20390030710046e060a0e0a01790f580e0b0718073d0d0a0131e1010431c320200185040231ad0c7403020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041156f050301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a0108010201bd4101180401201010030140010320010302040c0301329c06084137090f0700,421) else (if page<17 then (0x36eb3c0309070502400103200402020201910c1e23031c07035b358b6654040433a97d710b07180723080402e933e30b480118060332d001db1012040333b82f10083e5b110703379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d01831728060204b531a51c0452540603018d12182a0403018d33170a1e05022f8502bb019f241d17060202e932d6018d0b490505018e1b0c2607070710080233af010340010320080202019f300206120e0a18040302060202018d12184404030401030201914d030a12020408090101bd12111f0905060101bb14111f090502018d33201f050311070030a302da40080199050131ef400191030132af010331d94002032eef038a20080189050131e601025b31b9018003012f851a0380081f050231d3250b151b040f7a080131ad3f017904012f8501bb01af141d280602318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb0196193128017709012eef03aa08137605012eef02ea404604022eef03aa083e4b050101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a040233a53e5403022f33e2020433d60d431127050132ae01801f08194808200801038a10086f0c021c100800,523) else (0x32fa010432a967070920050101f00f05051e050330ae38018005231008071909024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090233a73d3b27040233fe1020180402359812073b040334d438651a3a0e060234e90103400103100103019d339702043381010432910186020408783e09080502368f3d2338040301b623182004032eea02bf019d0b410f0707020206020201c0300b030304041803010f0919110f050336f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a201042eac03b337400402103002022f850104432eac048a030330b801c00197030320200202200103101010030132bd61020c09085a061f0504380c0232bb7010124e1f090137090233946d13601f03150703018060071805132907025b5b02a52ebb02e640290e29081b06180d026e2f8502bb6858050402a13220071701153a20100a0233fe21020536ef180f18040302e9019d5b3285091816110803309f01a90f300a0e060330b61801a83f0a0806090f090132dc01af180f0a11060240010320020e030132d05c643e0d050132de01851a280f1d060201c00f020601c10e30030533ae29018f2003061b070230df03d10408070c0c110800,488)))) else (if page<21 then (if page<19 then (0x33a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080301e00b0218041405070333af01fc020a14247e031b0102090c0136e33903140907060101c0201c0303060601018d2a1830040213038c0502160204122b0902328f201030061d02051e090231a769772010050201e32d34c7071148060360019b042216210707024028170505180605080101be1d021c010207070201c02018070302140700368f01010180010104892fd901c91f0c05070f1a19274f0c011b02d1018903031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06035a34a20f28201e2a07031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132c51b02ce7c10201030080132ac245b2008194926080133c401032e338006127705027132c60203019e2fa002ba3a0517155a080233cd010333ae4f02033398010432911802040612370303019d2f8603ad022b40060233986702033010020233ae06126e040333e351020333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390070920110600,476) else (if page<20 then (0x1c0201e010504060132f901b221030334e8072218070502018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e010110010138010234be2a2a18020806010402060301308601e01c15040332f61107093803127208023288127103023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0132ef01020c212010160412140803410e0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c042407011d01893209040336e4010534d4010503a10105039137020432fc7d033404045e019101f807050c2c070407061b1c040401c30402180414060236e33903011305020395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a090510080132ac245c5f081a070107100c0b01038c0441060e07060250741c1f030e20100f0a27241c0d0336fc1d0309120309140800,443) else (0x24002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070235901b7e07071a1a07080301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280a050108080232f11b03d21230070713080101804038030401804137030401a907030e2a07060301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f0109070101bd061d1e010207160800,438))) else (if page<23 then (if page<22 then (0x2eef02ea202001890501328a01022d31df02022eef02f043030230a3038a02022505022eef03902303022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a201004022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a307700502019d329118106705022eac03a31027040303a310081f40050210081f3010050233c511081f310f1907012f85028b43250b370e083f0306080c0230fa5f202021050530b765202003183f0a07180a01018a31d502d2380199050230a303a317086110060131e120018503023288010431db047c030201f7319f38060e70060242330203160103308601fc156f04022eac02eb48572005060231df40037a0403401073030301c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f06002012001020840170300,515) else (0x33ae06126f0402400102082002012f8602b201c10e111f0601348818103060050334ab08701f2a050201ff050d1e0403318a018d2a1812050232d6018d12181911060201a0070a07200503318a018d330f080a060202be32ce2e10511f32070301f631b2018d020826230703048732b2060805301d070802021e020134a2202001801018060102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f3104025001a807121e20060201872d31bc03a6483818070210010235bc03072a040330fe03d241080403580706540707060232c401e70a08061006010830481f07120f070132ef01032eef03905a030331d9023b400402083802022f850104432eac048a03032eef03bb4f030320200202201808030101e00f1003021329070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f111008022f8602a3101c018b1d2b09070901018d2a182a04026001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f2305050133b101b704261a05020180403f11130502018d1218380c05024001032004020201c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d011907002f850104432eac038a200189180600,512)) else (if page<24 then (0x38b3c03091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e031b03031a080033ac01a702010180010132f70865030232f61107093808070672090130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070130a502d2083f50050201fb0411074805010232cf01f807110e06025a33d77908100741070134af1301870302028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e030333e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050131b8270907290f0b0112333f0b0120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040234c2087803030851271f040232f70187161a0402590e20030302ea33bc1f310718060234b377221628050132be0e03773927060132c40180402707050232ac01b0103f0302022108013291186f20190500,465) else (0x1ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e30050230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c0303200c020e02011b070004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603921c02011130060134d4350321040136dd0105039f0105039a01050396010503920105038f3c0309181a0600,404)))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then (0x31ce01bd0a4651121107011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f1468040230e203ee110742050201b233bc550b030418063c09020180601f060b050333c20180550b1f0908310802338f60300304338f60260a072a060236cc2a061d1f05026003031903061a031c0902038d0242030436d8023f030418060236d7251d0e040334c2550b1f09080f030608110b022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090131a2421e070e050231ca201807030b6f070131ca2018070e036c070101e01c03030638060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c291b0c00,480) else (if page<27 then (0x35ad01840c171907060201ff021606260418070136da22020501091b1d03091307013192740c052a110719080232f10e224e30120e070232ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d0401328c084f0303202002030132bd6f20044d1f093808020180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040101c03f020501fe0105040810060134b1100f0301039023084f20031e07000180010132f204110703063801142a0a0234be0e110b4405012d33ad01fc0c03444c07031c0440030103f0010220010304023e030134d66b0407390501200103040838030120010304100202020e020208083003013177790f1011083d0b0718152f0d0133ef0140441127060133a12b40121a240602038c0b0606052024070133e8024020023c032108014001020420020133cd7c010b08301f070136d703221d031e06010f580e0b071807231a0901028b01c7182011131d0700,506) else (0x30ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f3009050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030601c31c20030605030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050334eb420201bb04042d34e93f08380180060402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c5738200a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070201c10e3005050e090701308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ab0f091801442a02112f0a013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d23070201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a062307181f0b00,509))) else (if page<29 then (0x40021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c0202080810030113381070040233840847090847190721090032e002da10176940060102860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070132e6018f0838111f09013709010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f09010707020180601f0309053007010180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101b543319742021c3007032d33e960220e0706020180601f0a080629070132d903fe0f030d06030909260a01018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c070130c0743b141d07180a4c090235f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f0602432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e040433b301ff21213610300505170a0135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230a102bb01802f18050330e60180063d0419060235af3c4738040301ef3801c0071110171110200a00,581) else (if page<30 then (0x2eef02f043030333ae2802032eef0390230303028f31c1180b2d113707022f850104712dfe03bb03032eef03900204052b0203328a01042eef03b3020430a402f043030428082f030231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11e321111273f0a010180023e03010180010320043c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040231ef200a1b0312060304080f200a1b03080a090332b80908460402404002022f850104432eac03ea030330a3039a08480403020437030332880105020c0204328c082f0303202020030102b1261909080503019d309101c046030770070234e70b0769040233862d0b0721481f07010180021e210400,395) else (0x3970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d0807032607000180010150010108010204400201202002011801011401010e010132936e0c090401400102380802013c01023808020204042503002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060202cd3e050330050401b70a260a0e050201af12020501b70a300707050235aa1237010605060101c0300807030224070001c03f0307040302ca4302043f03010607018f06010180010101f83197053d027b060101f82fdd01ba261c02017a080102d0182a067805012ef01902b12821071709080232b801037131b102032eef02f04303032eef039023086f050102f310020d0207086d08016a0101018b01c0182718050427041418096706014302a50915202202090d660a0132b80103432eac03b33740210600,443)))) else (if page<34 then (if page<32 then (0x370920510612060131de019e610654050207051c170a1e080a500f0a0130c702b30130070184060233ad0704057b050233b80104329b0e7203023384101a25630e060131fe01c828010e090315160a080b0132cf30100183040233977902026f32aa20590605012f31e030100185050232d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f05027032a0043b0408074904140a0230100202300e0202380802023801030801f702051a082707030806020301030c212001270600432ce70180030136e1050a180623060136e1010603a20106039e0106039b0806012120260700,399) else (if page<33 then (0x33d9018a2e0b040240010310040429040035b1102001a104012f8a02b80335030403018f080130a102da400302018731fa020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080132ec3f0604170f02670801339001c00f210f0366070133c6010332a91d63030130bc018801b147040431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a096009013288380401050203190c015f0b0133c6225e030101e15b7131f01008081031070809400d01329010043d093f060101f008020506020703023c06015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f02050609020501f80703021c20060132fa310a1307045819080132fd4071030232911868030201b433c30c045905022e70329f205118060131fa1076030232a302046d040232ec3f050507100103025f130b0133b209710612280600,502) else (0x33ef071107073106012d31d701d201f90621060234af020c6407070218080235a307070c0e2f060135a30721012e050135e301032d35b8020301e334de020334860103358c010433d70187020310010335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee0830040233d41f180303308803ee08102005022d33a901f807051c060335aa080910171806014001020810020101b632f134480721060333cb04086a061018200f090130ce018f100216093107022d33a901f80721050301f807120f040334d231780e0e0c21070201f80106210f12060234a57e0721040435a307071a170a060202010234af027007091820010e090101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e7070841050230a402a301af301905022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206290400,460))) else (if page<36 then (if page<35 then (0x45328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b0401349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e3584080187040233a7010302be32f408285f050235b2721d030235d3010334d001035c018734ce030333f6010334b301045d34b1020433d701040377020301b633a54f10040234b3010433cf087e030335aa070903022d35b0020334d8010333fe010331d90187020334dd0182020308010335b1010434a901860108040201e334ce09030333a102913056020740070110010308023e030110010308043c030132ac0180471838050132ee103060040332bb0718030332c208100731290600,404) else (0x1b50c1e2505050234a77c07080918180107300a00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00f020401fe01091820050132be02087d040232c2142b0c0401338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d50478081205142008011b01d12c047c5010010f040a0109190e01400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a501802c0400,389)) else (if page<37 then (0x2d33f82b027c0f060432f37c010e04042d33b101f1020c05040192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f050517050235af7c020631a101fc03091320410f0903150b0232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0232ee080188030535ad7e0f030535ad0185080918011f070135af7c0f030535ab027c020d050535a3010d010918060301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d07012ef102a138080f21070f29180a0231ff01f00f031e050333b301f00e01051c060331ff01f30c030618060304e131e60523100807070201e332d701f00f0a1806070201f00f0c18041906011b01db762b4f0f030621090231ff01f00f0918030617080132a2100246040201811e213f040234a5021b682117060201ff030607110f060202e833f60810180811070132f10e224e220e120e080101f730e1019f0838110f092e090231c211102f221602020716160a0c012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f05040180430c300404048931e1045c040534a50c6f2020030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad023c7f04034330b701a2021c050431907f20081905042f9f01f1651d071e080a080530b85868170a1e1101073f0a03018041023c04030e0901090e0f0a07300900,605) else (0x31fa17101018050233c6221540040110023e03011004020202023c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac35050517481710080118181f310f0501018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050101800103400808030134a220204838050301f9328f0302050e031509281f0a06310e0031f3120e780401339f1d1040110f09070201f00f03020438060132ac0180471831050132e102d10711090404301f1011300c015b33b301f00708050433b301f00906031e060201f00f03021c20300700,449))))) else (if page<44 then (if page<41 then (if page<39 then (0x19d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d01818080a0e1f490b0901338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb018d02200e3b07080201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a302f04b030330a303902b1f04023592051a0302019d018831b0101840310700,503) else (if page<40 then (0x404020130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c060020634881810030534a20f013069200137080004b1010133b601023388010232cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060231b601f80303120d060232f94307090763060101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f51506010f060231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f060102b2232005110603070a560a016b01f50a0e03010f0c54090102e707070703100603101a070707030d070408102b07110607030e520a0101c0380601052b0602018701a60f08200a07070a180a0201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f070710050302b803152a040501cb38071704043c01071e21070704053f070304090712070201b7182603057a01b71b230a050401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080a51360b00,526) else (0x1f803042101200601368036110b1f0501039803041f0404039807051a02041d07012f8a02b81103356706022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f12060132f95506570402338c42061f38050271308901a2020c100f30080232f3018308102005023396401918081f06022d33a50601f9060813070301ff0e0a091d050201ff0e0a0c040333ef01021f02011a070231b8220e270307050207222f0b0301b4339501401928060334a20f31482105032d33a901ff080404019907070119050334ba4029101805035c2d33a901807818060434a24048030535a3010633ab01072d33a901f807110504019907070a040433ab01ff020633d801857a080910060334a57e07130e050333cd01831809040301e332cf018078180e0217080234a50185180a1605023485018006731e0c14070232f102047837050335aa1818030333e76007190611060335a307020535a406210f040301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d0702420180360710020f1a080201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a30201960265020c080335901b027c0e050435a4020b0136050235aa4048030436d70106030436d703041e2005025c33c6211f51171e04370900,544))) else (if page<42 then (0x32a4200180410f0f050c08010230fd02cc060857193f080201b632cf018601084048070415090b015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a070180090140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c2705050710690b013801c705132005050717620a0140010308200202041c0202101060030131d30204105d0502348d402056040233a538020332fc5110030332fc5a070654050130be02b83d04010e02130b520a01029f06012e1207071b07090202a6202029060150070134b30f0840040334b3171030194906012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030132f102047818050235ad020183030335aa103048040335ad018104113105010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b040433a73d0b072105022d35a4060819050201b530bd1302ab0940291018090208105a06200806025b33cf0f2020292607035b32cf01f807110e02210801080103022002021010020201f80711070a20370700,508) else (if page<43 then (0x21e20030101ff0c1014140501329b0e67030202f033105704024040020238080201018002060301040101019d31de7a3f013906002c01b531f501970840190741090131bf0450280a3e060131f501882848071031070101f80703020c050231d9780d030301f807060b30050133a748071f040233ef07031504035a34c9020633ef0106018732cf01f80711050434c907050c070722070134a20e032f4821060201f80703021c050201f807061b040235a3010608040335a307030519050202b1180188030435a30106110403339e3111710e050301f80705030401ff03020c0403018831bd1b02ce2c08381808090a0333ab01f8070a0710060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a307080b0e050201ff030e030d050235a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07110e02200a0131b80180080633050201e332cf01807b04081a070235aa20204811050301f807050c040335802d0183030501fb04080911050234a24048030401f9020421040318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f807300502019907100303019907070920050233ef071f030301e332cf7a027c07110e110902019d07031e040301ff03110d0f05022e3484018008701018010e11380b00,511) else (0x1fc01020918011f070101fc031113041906012eef028b018523183f060201ff110b05071405070136d70102070219060301b534a504067201091802011d023c0d00348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea401056050131b001d9070907030c0a4c09017c040202020240030135d52020460b35060101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206014c0311110b01020909090101fe011110031a0607016a02140504013c01023e0204030101fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b030801023b0200338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050132ca02022013050101b4019e31d00818395f080709013381067a030232fb40710302019d309101c0490710055b080231e03709180851063a080001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020390400,506)))) else (if page<47 then (if page<45 then (0x33c93f1113043906020110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c0202080830030132ae40670e0b010618220901041c20030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050131a10c01f70809071103422a230b0135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060132e15201f70811102f48080335aa08384b15050301fe0109080d061d070106080a09061a060101fe0111150219060101ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c11070134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005015b31d902c9018803390601380101020e30030132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0303011d050201fc03030618050201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc030908111f3c0700,512) else (if page<46 then (0x2fac02b31020090503020b0109180f0306080301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f410704650701030108151b071a070201c03f03020405030c0c091b07050401fd0f3005020218070201c03f030e04032d3001c00f050427070502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040230f301f92620040501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae1810085005015d01c0011a24070a0b1b09025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c3f28080a0a021f031d0a071111070802019d31d1180e200a07091809031f05020a0f070a110e0901470c01061220112a460601019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012ed44302b348282021070133d0110d0317071a02033b20400c00,600) else (0x33a1306704051b060101ff0c0c0a040234c901020418061a07012e33fb081006591116080234d00105018732cf01ff11070719070130850386202048050234cc0c0c0c040235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a0710070201990711020e050234a77c07070e0c17070101fb0411030301ff05030911050201a011070a040234b3010501e332cf01860277210116080103880c11030d050201a0070a07070613070135af018912030335af0197020401ff180414040201ff0903150f050234e04b027c071e0e0c08012d32ab335301ff0513095710250b0c0134a506780718050333d85101930418050233ef070204019e32a929061f050333d101970204018732cf01ff1107071107022f8502b301800e32050334a506780e040434a70183071a040301ff0503190f050203d930d90180030531a831080199040301f90611110e08060134b21001800303104828101807060133ef0711101106410700048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a03014302a403043811060204111017030e70400800,514))) else (if page<49 then (if page<48 then (0x40404030101d127020301e010080403050120010310010308020245040007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a937290707092749080101b534a504770402028f33c90e030301e333cf086f040235b205135f040203060a09372840070133d90f0810493f06015b34b60864023e060103105f04040202023c030102060202040438030135d806185f0937060131d240330233050135ab027b030334a50477030333d018061a0a36060335b2050c101d031d0713100a02020e0202040c0202080802022d33e0450183030506022d35aa0302033006012f33ff018a7503010d2b080135d80677200402021e0202041c0202081802021010020201ff03020c0720060134b2101769040201b630a102db180f3039070201b630a102db2750191f070101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613051b410700,441) else (0x5c34af0a403905023384403703034031060228050101f008020506020703021c06013393014039090f060133964045030201e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800103200103100404030110100202100e0202180103080802022d328402a708064257070318010308010302060247040033b507090f19100f0a16030d06150d01018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010f0c0411040131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006021d11050210100202100c020218010308080202180103080404450400,371)) else (if page<50 then (0x30fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce020433e7671f030335bf010434e801045b34e60204348e010433cf0197070110050101f801061111050201f80712060a050220010308020e03013680361c0d040120010308040c03011b02cc02018c04031b02d1018903031b03cc020c200502081802021b02d1019903031b03cc021c0403101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a480800,400) else (0x2c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d1030218038666030230b71b02ea105705022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b04000180010130a502c910710730060101e333d7020303d931e101870302019d31d9503f040232fa1001a05807050531bb02ef58040308062208025b01b333c6030434aa50221d040235d301032d35a8020333f6010331e17710030233cf06027e040335aa0104038c010433d50277030432fd284f0709050235db01032d35b0020333fe010333cf010432f50187020334dd0182020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820060110010308021e030110010308041c030134a220018018490500,430))))))) else (if page<77 then (if page<64 then (if page<57 then (if page<54 then (if page<52 then (0x40878030120010310010304400202083840030101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070120010304020e03015b34e60407090501200103040808030131d501e0100f410116200802600103041c020210100202700103100c04030170010915031d050517200f090315030f01018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201f1030c15080403050c300a022d34a30f05100f03011909035b33c7030c090c0606030c1124400d0131a75501f0030908060302a40c101104055501f00309040502c5080403053d060233cb110b44123f4c0700,483) else (if page<53 then (0xe020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b093503400801339d010e090756060234fc02010b01170b070402ab040a1401063e070202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e03012001031008784d0400,415) else (0x33f3020180030131cd0201fc0104180b4b3709010187328101e007090b0441340901038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a3103e060701359c01022d34f102022f33d4019d0302349901850202349e01042f33f1027e04022f319702b10e02070702070f43300c02329401e01f0908032d013f0a0a0235c601035b34ed020303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030333cd025b0303020457030331d501e0100f41170603100103038666091010050104a001020180010320020e0301018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101001804f0400,393))) else (if page<55 then (0x33f6010433d47a1807015906002d2ec501800301038131aa184f0633060132e102c9107821050101f807030e10050101ff03050907090601442eab01eb01d0100f10030609012f2ec1047c040232f3710b071d0458070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722070106022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135cd69020235c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f30180540400,393) else (if page<56 then (0x1c03eb0202018001032001032eea03e7051902025d070035af7c06030301fc03030e105c06002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e050131d940103604012eef1a02e120100f09012c09017c04020202022003011801013282042502861a17490815090135af7c0f0c0a050130ff02c9206107180607011c0102339d0f0907562a06031e020403011e01021c0402020202020132f10511071829010708050b1f0302015b1000349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050130c101c8280708062a070232932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce180701590600,412) else (0x33ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f0702080907064002083108011f03020c121e0109082e0a0101a91f060b33112c07010e1118111f0806070202b150070a030c052b080132ef0102150e0208072009162a0c011f0302043807030e2809010711070c050711181909021f050c03071f0908010e0a1818080231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f0803011e0a0737080a0702011e05020b150a10050a0901270d0134c20103135a26030118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0130fc02d31868040233950161030201e333ed01035e050235c109373118050134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060135ca67070108090601045a20030335ca6e0c020460060001800101040418030108081003016020025f040001fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e1003016020020234cc010301f931e1280305090b0703041c045d0400,522)))) else (if page<60 then (if page<58 then (0x1020a122a1715070202af050c0205410114080202b30104070a0707112901070d2a0d0101b534a50477040208650a20040102021c030135ab027b08040234a30f6603040f11470e0b070602020602020404180301280102020e0202040c02020808106104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e001270404300702018601ff06030f29060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080201020b1109080f0a0710400b0131e901e028030602b00e1109040430070302b00e011009040b29013f0a010201fd050705020529023e0a0102ad0c130903080c24080231e901e01f0908012f070302b00e011009020d070401e01f090b042903070231e901e0280831023d070101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed014039600600,514) else (if page<59 then (0x1e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407660a000180010101e333de40311305010801020410020130b702ea03114f0806170f09010e01012d31ab01f00f0a0631331009020801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d02025b34bf020334bd01042f34bb027e04022f34b0082063050233ce1f014033050231d90180020334ba403112040235b1010303a6010303a20103039f0103039b010303970103039301030c02720c04025d34b10c740a026407000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301043c020208380202103040610400,358) else (0x1e333de401920050134a9087803025b34ba71030235a920020432eb0e122049050235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040233ce104037040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d040033d108018703010180010101e32b33a408285f0601019d31d93003032e01e033ac28203f060133d70277030233a7010332fa2b4f10040108020e03010804020202020c030101e333cf0187030233cf050182030232fa2b57030201e32b33d44f04030808020234ab0186020335aa010403940701080401100402020202046904006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102080802020602020131a101fc01021804021e410f0901670d00,409))) else (if page<62 then (if page<61 then (0x18001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f1026104010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f6204028040135ad01042d35ab027b10050102020c030135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d502018004015b34aa020301e333ce107904013591010335b110020334b109400302359301045d34b8202039050135ba6020700400,365) else (0x384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050103852d133f040102ff330d103505011b02da20401705011b01b201bf110f0a100f0a0d7a0b000180010134a308071010461207011c03c9020232e1038b3e030232e1018a01c00f580810070234ab6d020333eb01c060150a08060132c60b07030102020479040035b00102358701022d358502022f3583020234ab0102018934a9020203ac31d90180030101b633cf067a040101e333e60701035e060130fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090134a60a031817090c34080135bf01032d34ba0203018934af0940040235c1010431e82020030231d101f80e1802200f31080133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00,487)) else (if page<63 then (0x2cb0f09180f09180f03060a020b0c2f0703041d040101870a0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d0226040101c0300807040201c038060121050102cb26190908101a070102b41c4417040101c1071110380706023f050507110613070101c0201807040201c0201e030301c038060111050102d811090f2018060202e8191003031c010702d81a0f110805052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e010905011902f702080703060201050804060d0131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e01008070301860600018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e030235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a00,488) else (0x31a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f019907110406019907070a100f11300802010e0a0f08071907035b34a1030903150c07050a0a280c027501af020f31050401c0032e03045001af110709170a0e08030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a06042d32fb020732a101c00206018801b60207019f0a30030502890107019d30a902087901c02e020807060301f10703042105020804030d090204251c09020a350505070709011709020f0402b70a040305072c150a022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c00137030401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108022eea1b516a018f10303008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f090810060401c00f120f0f050301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f38070504180805090902580801d8080305080304082c0d0c030f05050f08071b08080806080c0212200601060b060302b61e122108060101870800,541))))) else (if page<70 then (if page<67 then (if page<65 then (0x2ca49020501d70a1a04040302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a0906330503038902081a040305070201ac1029081705030a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af181910040422070818090f060332fa29080a0e10080703200b0507030503070801019f1031030501c020020501af18191004041c140c0309040f070302d90830070805030c140c100309030505090104010102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060331a701e007090b04410101870900,443) else (if page<66 then (0x29e18290e011e0602081c0c030430bf02b1090e19020420080332a101c02718040301b709310e040301c0013703042f8502d911181905045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030401913f0a03050707310307050504060e030407090f1907090f070201c31a020501bd0a160a180503019f1038030401af1120070a050301c0200717010e0602028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0201b70a3e030302d1121e030402b7071107110504510291100f300503018d0401cb0424050331d0281703071e060301af121f03041802170304281703070717060302ac2237030402d9082010040402e120070305308a01c02804030907070302ca20410304100f39030402ca46030711050412200706040308019f10202404080a01870900,486) else (0x1a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e050401c2272103052101fd020903130220051701060c0201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a070703029d08081512020902010301210c0201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f030f080107070a1f121e0603210707050b05030185019f07183a0504019f2237030401b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d191f090202aa0e3a081e0a01870700,466))) else (if page<68 then (0x1ac01be020f2f050301c0031d031b050301c00f11070404241f010417011807010c10030503042c070232f002070509110703130a13160c0101c020020501d7091e010513060101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602019f180c142805021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e05032d32fb020632a101c038030402c9070829040432a101df19030401c031020502d9210205073012030501cd01db02060e10019f3b070707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c0010633c907210f0405100801061205041e01a20137040502b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd3102050f3003070e050402b30141030502c901061001b038030501e901061001c0280709071201870800,450) else (if page<69 then (0x1cf10190601052b070102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060201b531d101ff1818050401f709190f0818060232ae01c3020631f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07025001a807210f05044f01b0220e12050301b728080a040302b1070831040402b8081021090e060231a402a50106050c38070301a80705020a020e28080302bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c110304030c0c092004080703070402a5030701c107073b04042d32f901df03050a0e02080712060401c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e0103060220030102ba0503071e230602080d100f2005030117020807081807032d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b73304020906031f0c0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c050302af2d11010907060201ac019f1f112f011801870800,485) else (0x2e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f0702308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a010401ab020208291b0703019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020409014918060e03050101a7013711031c060202c9102f09070f0602318e0d1a0a0e0a0e0703018d0401bc04120a04100b070a0201980401a403101904060207090f03040201881000018419d40201018419d3020101e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d06012d34a10714041404113109010711070a0818060202a40b071e12050202aa110601210f3001870800,525)))) else (if page<73 then (if page<71 then (0x401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503018801aa070f1226060302920f0807190503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f291207072106012d32d901e007090b0422080201a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a08060906020830030213050402b13f030e0703060702182703020c07050418090101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908032f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6290605019801a60a0e020807111809033602c9020601bf1001b0102f050402b401071001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c9102f030501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d01880900,546) else (if page<72 then (0x1cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102b20241050902121008010711200a0e050302c9100f190710060202bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c9270304080403210318060301e130be02e80f020f06037901e702080e180602029107090f191006030e2908030213090f080202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b000201f72f8502d32f0502080840030108023e030108043c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c0301083802022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705014001032004020202020401890400328101d10f100405040309040305070702328101e01009020441070102b20b100f033e01880700,451) else (0x1bb05201f040233d0110706033806030191421e0303241e06180312060110010131c10840030201be4102032821020401dd0a1803030a3807110705032821170106050242061803040e060102bc230817070d060101e01f090b0401019f1050030232f611071829050301c719100f040235039103030334c12a0711020c060207050309074806035b59338d0711300603358a01102a0e1006030109072a040607071a210e090708080201cf0828080706060131bc02e707111010280709050a0104010102018b020031a502a50e02023330070102a6070315021902082d090102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c02220401318e01f90e020807200702030c18090318060201e130f602b0080711060202b1070831090e060202bb37020402e3070908040202be1e020407240c030402bd01070289100807040401fc031503090f041908030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c0806032d31f202b8030e2a0707071f0a0102e30e03021d050107062a030502c91f1907031c018a0700,486))) else (if page<75 then (if page<74 then (0x30100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e0110b0309060201e0100c03030638070102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301bb0c020501c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b020401bb0c1424040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401db21020501e01c03030608060101c020010f010e05070101c020100f040301cf1810080302018c0700019d32c602013298010101fc020170040101fb01040d61050101fc03020301fe01214f04011f4e020102010c09030b0a45080101cf0e101244050140010103a8340201020715061d3306013001010401fb040a0a0c242c080126010124010122010131d1080401ec070809102f1e0a01011e250419050201bd032718040202010202ea0411480403019f1e4101140501019f1c4412018b0500,428) else (0x319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e202204030183019f0d1e1321060401c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c04018d0400,414)) else (if page<76 then (0x1e007110f0a10060332fb1106110f1109050a090101c00f300302230602101802020f312801c80e0119080719170b0230bc02be12030732fa0a0806020f2007032f8502f3270810050201fb04030d040240010320010301c020190804021001b01028070907070202060202019f3030030304010301ae0201db120f0104070202ed060a0303050202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e03130702328302ec12020705060101bb14111f0903019107003698010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050102a70c103003020c030d090101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe01091b040240010320010302040c030120080202040408030102e23e020220200202201e02018f0400,458) else (0x20010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c030101ff090310251b060132c503020c102f06022fd81b4f01fd020903090c20130b02400103019d31f62a0303100103019d32970908040233c90718180404018901b532fa11090f19070331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f85038a0203202002022001031010020202a40f05042c0f09031009012f8502e3100305071910080201c03f0505080f0f070140010320020e0301030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c0190719060a01910700,405)))))) else (if page<90 then (if page<83 then (if page<80 then (if page<78 then (0xf02ab041404060b032d090207111335040301b70c1d180403100f19030607070a10200107070306070b0202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a10084001910700,397) else (if page<79 then (0x18b0201c03d07040602110902400103200404030131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d05050e08090201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308101003012020020233b501032018080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a0106110a060111052b08010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b7031807112d0301960800,451) else (0x2b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f80703021348060131d101f807050c050301a907070a0e4106011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030102b003040729050220010308010333ef010401b53393020402af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232812001c7110719060332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020202a8021e1d0a0e03080801400103200206030134a6041844040201bb061f011e0401990700,400))) else (if page<81 then (0x60019c0328280d060201bb06200304018101c11d03160503070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050101e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130019a0700,414) else (if page<82 then (0x18b01c31c2011050304070928030e070901a009001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02030102cf031d031b01019f070001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c06010303220311050202b41c0308092706014001020420020101f90309020c0c04290802100102030c0918031d0310080102c3101904060e060202a4301d0309070601202004030160019c03211d041b03019d0900,412) else (0x2c1010402bd010402b8380403040140010308020201a5040002ad030c030402ad080403180425070102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090101c0012f0107070602010e09181908060301c03107010605060101b709271804037501af073a040501c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f03020408300701018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e200505071007014e01fd3f05130901a00700,458)))) else (if page<86 then (if page<84 then (0x1f0080703023c060101f0080721040201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e040434a30e01050616180807090201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102bc09040330050120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102bf010302b445020202c03d020302cd010402c838040301a50500,370) else (if page<85 then (0x8043c030101e5020809073006012d32ab01f8010605032d32ab01f803042106020191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331f302b0070718050331d101f807110e022f070131d101f80721012e060102b007071107042d07012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb0708171120080102a80c0c030302bc080403211b060101ff06023018050133b301024001020810020102b007070a070702200f090101990721030302b0010632ab01f807071a21060202b106050231050302b70819030402b7071109170a0602020e020131a402ac08090709170b0d0901291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007090805015001a8070a083706022e308d02c91f04032e32cc1804020b06030f0c180419050201f81206091711060231c401b60a1f120707070101f00f03020736060240010310020603014001031004020201c0013007030401a90700,445) else (0x1f00f020401fe01091820050133ab0103019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110043c01a90400,399))) else (if page<88 then (if page<87 then (0x2060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e080206080a0f0820060101f00f03061b0502030309090c0c03070232b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c09070c0805030c091305030c1107010303090309150603030c0903090c140702030c09030414110c080131cc01fd0708091008180801b00a000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e01212001ae0600,449) else (0x80103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b107210f12060101fb04030e27050201ff05011b1d05020204110d0403020418061a050232ab01ff070a07050401ff11010609050301e404180504170a0701083802023e0208030101fe0105011b05030501050c070320070201fe01061c021d060201fe01051c0719060201f901050107110d16080201fe0105012a1107070101c40408090c2006022d32e001c1010203093302050a014001030204020232a701fd02060635010408014c0401fb030b0a2d030801400102080201b7030003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c030110083801b10400,438)) else (if page<89 then (0x2024003010401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a07100602042501f8030601e1010601c1010601a90702055b31cf01f80106110e070330bf02b007110405019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021811060202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b110701328801c206030513200601b8090006024003012501f9060502013a01b70800,499) else (0x41c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101ff04081014050201ff0c1c080c050101ff081c0c0801c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e0709050201ff040d0b0520060101fc030c0c0a1f060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f85039001bb0300,468))))) else (if page<96 then (if page<93 then (if page<91 then (0x1f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301100404030110100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e2001c10400,330) else (if page<92 then (0x101002021c0410030101fc030309150f060120010304020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b70718030333e8070110040120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c90400,327) else (0x1f806010e13050101f8060111100501040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff0309101401cd0600,330))) else (if page<94 then (0x20e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f301d60300,368) else (if page<95 then (0x18901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c03010206020204041801e10400,299) else (0x1f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d601f30200,288)))) else (if page<99 then (if page<97 then (0x1be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6029f0200,280) else (if page<98 then (0x19b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c102cb0200,280) else (0x1860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a40101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a002f10200,280))) else (if page<101 then (if page<100 then (0x5f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e0101018903970200,252) else (0x3701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016303c10200,218)) else (if page<102 then (0x1533bb02001533a502002d33a302002b32f702002d32c902002b2ff10200152df702001804e702003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c03e90200,230) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701015901012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014333bb0200,176)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6567 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6567, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1009,0x2000f104c822c100079030816803a010,57,0x14812ca83e447c50f231b5235a479c99a11b742a205510bba193c314c97d83f132a66408c8798e9318a62f8c5e98bb31744d089188419249265f092b0aba171449447b317be1e5e4f1873b966f280c48ec6e0198e33143ef480e09eb0d026630cc799941cf0491c924124b⟩,
⟨6567,0x6eaf5901ce0788384116061024807c03a011,35,0x1b34692039b249e07fc7c880000c3010f004e095b115609d013b023b30045fecbf099a60f0a2e28b379406247666287de901c32f84958cc6198f095c0b30196049a⟩,
⟨6568,0x6df759010007903c41a008b03901840b404901c007c03a011,40,0xd94349053e86cd0d9e0e6c0ff8000103a186004e046d12b622ac13a027604766240c0117fb2fc266987918785171459bca03123b331c66287de901c32f84958cc6198f095c0b30196049a⟩,
⟨6569,0x1b4ed91022c0f206102d0140092008,23,0x30107518d69043a087000002c305800150c1d188d177432641960b8a280c48eccc88dc0331c66287de901c⟩,
⟨6568,0x8003c41c208b04001e40c205a024807c03a011,30,0x39286cd0d1a349066d986c2e125bd8cd319a81e466684cd4849a05980cb03c28aba1714501891d99942f7c3cbc6e00e78331c66287de901c⟩,
⟨6570,0x1babd6404001e20d004581c80c2048018807c03a011,28,0x1a481b28366839b03fe30f8000081d0c300270236895b09100cb03c28b8a2cde501891d998a1f7a407078e998c331e5fecc0119a6⟩,
⟨6571,0x4702200e1045818406002d00f8074022008,14,0x1f2013a352c13a032c0f0a65f092b06841714501891d84ae⟩,
⟨6572,0xdd584001e209904582000f2061024007c03a011,48,0x6660ee42508d24249e64788c60c3e103a0b6c17799ab06ee22ac35a090a0dd41ae0cd5182c2ff65f84cd3078524922ae89288f661ebe3c74797998e331466309e3166f0d082e28a03123b2d8e314ccc799941cf03ef480e0e77⟩,
⟨6573,0x1b4ed3704001e40f107403601a00c905b822c022009,21,0x178d2d705a90ad595aa23726544c8891b231d263ac8d5881d05b60bbc9249991331c66287de901c⟩,
⟨6574,0xda704001e40f107403601a00c905b82a413208b,19,0x5e34b5c16a42b5656a88dc9951322246c8c7498eb235647509249991331c66287de901c⟩,
⟨1009,0x100078826411608003c81840b401d,42,0xc0a188f05e82ee844d846d103a66b8b6e99a11e4666b0b638c5333500fc4356123813d61a04924124b248e0cb05c51406247666449288f661ebe5ef8797998e33143ef480e198c331e665073c0e77⟩,
⟨1665,0x369c0f5076822c10007902c00c0052008,18,0x1481812110a1eb0c468ea710d05e6079e9991331c66287de901c15742e28a03123b⟩,
⟨5030,0x22c05f82e8166097,2,0x9d315c9⟩,
⟨6568,0x100078832413208b04001e40c205a,65,0x16992e065a8837816871e465ae0cd097830d025e609a7846d29882074ad595aa23a85b64b63878524922ae85c517be1e5e6630cc799941b8039e0cc7198a1f7a40701ee944726d619ac59c18cf31a26424c8919540cd20bbc33193a631a615303321256278c39dc9288f6627a859bca03123b0a9c0fc42fc124b⟩,
⟨6575,0x34dc14009b02fc14e0970458200070011,17,0x4880dd4267c4d3850b13d64e8c3f392482496491c3c28b8a280c48ec59c0543⟩,
⟨6576,0x1ac8ce8073838011e08003fc1e20e105c028011606101f007002c011,11,0x3490210924f0ca44924b379406247666287de901c⟩,
⟨6577,0xdbeeb1c4cc13607f03e01e403e01d80e006e016,4,0xa2629704cf8a78⟩,
⟨6578,0x1b7dd9109981fc0bf05e028012e08b03c8160062011,28,0x12ba4ea04f599b10910492092592472cde3d9855d0b8a280c48eccc6198f33282ce02a19822334c3c8cbdf0f2f331c66287de901c⟩,
⟨1009,0x8003c413208b04001e40c205a,88,0x2e123490a4903ba2ec2494c18d164e1d2c232856c145919041ba811986f0124466c8cd80eca29ae5370a5519af30586088c0117e1334c3c8ccd099a92a8612687cc8c5333506408c7498aa05de150ccb61966327a648c25718d331a22ce0a2386630cc819a41ee854c0a9c19ac1f88dc006581e14924997c24ac2ae85c512511ecc3d7cbdf0f2f331c66287de901c3318663ccca0e780bf04f5074713c61cee59bca03123b⟩,
⟨6568,0x6eaf6459d00fe04001f40f1070836813a09904b822c0c203e01c00c0022008,32,0xd584aac9d5823e093e5ca466d94532e001bc0912878517146638cc50fbd203865f092b199431aa4b509e31247288e59bca03136b095c48ecbf099a6⟩,
⟨6569,0x36fbb22ce804001e20e106d026411607903080f8038011,47,0x314c8ea0c79103a66c823699a824a666c0c0119a61e462ae85c517be1e5e6638cc50fbd20386630cc799941d1c1538a23866b32466598cb606690a861990177866324a23d989ea190231a615302fc1256278c59bca03123b⟩,
⟨6579,0x6eaf69c0fe04581e40d0058,12,0x175a62407c899a61714501891d9991331c66287de901c⟩,
⟨6580,0x6d3b64417805e028011608003c81a00b0031,20,0x12ba3cfc4f58dba144249209259247171459bca03123b33226638cc50fbd20386630cc79994⟩,
⟨6581,0xda76c8846021d07f03c417e0bc050026412e08b04482000f206102d80f8062011,48,0x183c237c79f8eee16422c98cd782c315c02ba06f3182b307461e4c0e189e1f20623cc46988a312066d064c849a18f2314caa191d4103a11b423c84883334664455d0b8a280c48ec78e97be331c66287de901c3318663ccca02ef⟩,
⟨6582,0x1b4e04581fc0f206102c0124060011,18,0x23e17de307462345d68c9909342e28a03123b33226638cc50fbd203865f092b04ae⟩,
⟨1665,0xda769b846022c11284001e40f107083241780b204c825011608904001e40b0030,15,0x4d3c34094c4103a56a88ea16d92d8e49249ea166f280c48eccaa02ef⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1665,0x6d3846022c11284001fc0f105e02c813209404582241000790308160060011,22,0x7c80922336c326424d0c530d026668cc8997c24ac5ef8cc7198a1f7a4070cc6198f332839e073b84ae⟩,
⟨1665,0x4001fc0f104c822c10007903080f8038011,81,0x168718305ae03d20ea72f061ec8c0a17980df81ba817a134f08ce226ca620ee9103a56a8ace91d42db25b1c6298d4818f21a04cd419b524a60cb03c2924933222ae85c517be331c66287de901c3318663ccca0e8e25a8491ca23936b0cd612b8c68991232a86598cb6066905de198c9d318d30a98199092b13c624a23d989ea166f280c48ec2a705f824966684cd48df607e239dc73c0f5f⟩,
⟨1665,0x2000f104c822c10007903080f8038011,59,0x20748ea046d18a608cc51d17de31180ee425097ff2ffc34904f599b0249e57a03290681334266a4c8102ef0a86648cc6986630cc819a42a6054e2490492c923878524922e28cc8998e33143ef480e125624a23d987af998c331e665073c05f827a84f1873b966f280c48ec6fb03f1⟩,
⟨2338,0xd64073833c0ff07903c41d00e1068026411608804001e40c205b01f00ec03a011,37,0x15ad1f126318571917e313013ecbfe839407360ee436886721a481ab092792410f0a4924ccd1991331c66287de901c24a23d987af93d4278c59bc3420b8a280c48ec349061d⟩,
⟨5030,0xdd4847c1fc05b01f00ec06401a,5,0xae80c003e40bfe9802⟩,
⟨6143,0x8003f81e40bc05b01f00ec06e01a,6,0xc4f8b260c002968574099f⟩,
⟨6568,0x1ac808003f81f40f107403841a008b04001f80b805b01f00ec03a011,22,0xb7f15a119b60de07c183510d045fec7c8078524926668cc8998e33143ef480e06841714501891d861d⟩,
⟨2338,0xda704001e20c904c822c10007903080f8062011,44,0x2ffe3798cd41253124427accb0991e31aa66b88c611d4103a187423684882490492c9239249171449447b317be3318663ccca0e78278c59bca03123b1bec1a4834083f12d8e39dcb6e1991331c66287de901c⟩,
⟨6143,0x1bd6d6405f023810007883a01c20d004582000fe05c02d8074034011,27,0x6464ca80ccf2b545bf8b818f8919b62bfc1bc04f806a212e4912124e0f0a4924ccd1991331c66287de901c0d082e28a03123b⟩,
⟨6143,0xdeb05f82f811c08003c41d00d004c822c10007f03c818407c011,27,0x27ac52d1235164c1ab032406192ffe3798924124b248e49447b30f5f3318663ccca0e78278c39dcb37940624761a4834083f1⟩,
⟨6568,0xdeb67402f810007f838417008b03c816c03a01b,16,0x2ca849147c486ac0c7e18645c5166f280c48ecccd1991331c66287de901c⟩,
⟨6569,0x37adb7cda76b202f810007f83c41c20cd06482e014009f04582000e805c,25,0xeb217863a9cbc70f8929746548b2a14cf2cae6360c6b1245248249245c5166f280c48ecccd1991331c66287de901c⟩,
⟨2338,0x6d382000f1064826411608003c818407c011,53,0x1ff07361b4435619a919b60de027c0351097266a07c817ff0000027479198982fec5ff0c4f19a6304e6098c1606ea12445b7019607853334664455d0f5f33285ef87978e78331c66287de901c27a84f18b3786841714501891d86920d020fc4b638e77⟩,
⟨2338,0x2000f104c822c100079030812007c011,48,0x248a59507c88f8a14042b8c4f58488246a1ba8356189d305866b0cd30f233342248862992482496491c3c28aba24a23d987af97be1e5e6638cc50fbd20386630cc799941cf04f509e30e772cde1a105c5140624761a4834083f1⟩,
⟨6143,0xdebe9b8116080030816c0b005001f0074022008,21,0x4f2097218143230de811561c9411d827630d85fecbf0878532f8495825706841714501891d8692⟩,
⟨6581,0x8003c81a00c205c02d81600a003e01d80e0040015,8,0xe4a2654c35188c311c2a8827c04f2⟩,
⟨6580,0x6f5b64411d050022c10007902c0140092011,27,0x66d0b2a047c175e5f78c1c988c2ff05fdc5c5166f280c48eccbe1256095c3264cd08f23334c5ef87979991331c66287de901c⟩,
⟨6583,0x37ac10007f838417008b04001e40c205b02c014003a01b,8,0x30d4626c39299a80c8c1e147af8692⟩,
⟨6581,0x69b823808b04001e40d006102d81600a003e00e8068022008,17,0x17de047662344558aa206ee66d427c035109721e1455d06841714501891d8692⟩,
⟨1665,0x100078826411608003c818407c011,37,0x19b61f201220cdb861d336a66d064c99a11e466698bff849a059831e4491068106586668cc897be1e5e6638cc50fbd20386630cc799941cf04f509e30e772cde501891d83f1⟩,
⟨1148,0xdeb6c882000e105c028011608003c81840b604901e00c003a011,34,0x23e17de3074623455104f8097266dc7c819b61932668479199b4334c1e14ccd199132f8495855d0b8a280c48ecbdf0f2f331c66287de901c095c1a4863c849a⟩,
⟨1148,0xd9104001c209904582000f206102d812407e011,36,0x13d6284891a88c10d5809d835d97e108f8126816612482496491c196197c24ac49447b30f5f3318663ccca04ae12b62c305c5054e0bf048d059c13d4278c59bca03123b⟩,
⟨2338,0x1bd7d3704001920a004c822c10007902e014007e011,37,0x12380d5827ac35a0a12115623041bb81fd0000242804e982c2ff65f8480e12482496491c196078532f8495855d12511ecc3d7c257095b161859bc5c514062476153859c05f8⟩,
⟨6143,0x369da6ece804402000f207883a01b00d006482dc13208b02800c003a011,7,0x9d035619ad247065f092b04ae⟩,
⟨6580,0x1bd6da769bb3a011008003c81e20e80708360192099045814007e011,39,0x45f8c6282ef26ea635c13b1245248223043560f9014241b0450789eb2ffe4920925924733346644cc7198a1f7a4070cbe125627a84f18257095b2cde2e28a03123b0a9c2ce02fc16c7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨2314,0x100078826411608003c81840a0011,59,0x1ab0cd486b419b622ac1bc037709f00d4425c99a81f202cc4485182a31305fd8bef97dc33685b74cd08f23334c24883c2999a33222ae89288f661ebe5ef8797998e331466309ea13c612b62c30b378b8a280c48ec349054e167017e0629847c0d020fc473b998f332839e07de901c⟩,
⟨6568,0x6f5b69c100078826411608003c8184052011,40,0x2e1e342c7c80baf16626234c14181230220bd044d99a606586668cc6095b2cde2e28a03123b1a90336c24f8d2409422428b6e1991331c6628629847c0d020fc473b998f332839e07de901c⟩,
⟨6568,0x369c100078826411608003c8184052011,18,0x7518887110a0bd0c0a99a806586644cc7198a1f7a40704ad86812cde2e28a03123b⟩,
⟨6568,0x1b4e08003c413208b04001e40c2011,37,0x17101a225e348c6150823a82074cd416dc249266449288f662f7c6638cc613c62cde501891d96c718a611f034083f1331e39dc66d849f1a481284485198a1f7a4070cca0e78⟩,
⟨1148,0x8003c413208b04001e40c2011,44,0x2db2636868b12ac1f2251d459886ac305866b0cd30f23334266a069204a112145b1c629847c0a9c2ce03409225249c49247af97be1e5e6638cc50fbd20386630cc799941cf017e09e30e772cde501891d83f1⟩,
⟨1665,0x36fbb220cf04001c209904582000f2068030816c0b001d,35,0x29704f59241246a1ab025f04f8154436e8c4817fb334c3c8c924124b248e2ae89288f661ebe5ef8797998e33143ef480e198c331e66509e3166f0d082e28a03123b⟩,
⟨2314,0x1bd7da769b820009904582000f2068030816c09201d,26,0x35604be247013e04f58aa214746240bfd92482496491ccc8998e33143ef480e0aba24a23d987af86841714501891d8c79⟩,
⟨2865,0x8003c413e09904582000f2061,58,0x3928c5b30d41a28c470de614703e404f59241246a492092592470f0a6668cc8925126841a48c5d1953317a2428cd0868118f26354c5c8c9e31d26314c5d92311ecc314c915841932f837d8cc7198a1f7a40701ee847c24ac17e09e30e772cde501891d83f13318663ccca0e78⟩,
⟨1674,0xbc84001e209904582000f2061,40,0xe4a316cc35068a311c1e149a1069207ba17e09e3166f280c48ecc5d1953317a48c463c8c532456106423e197c24ac663073b8df6331c6628cc799941cf03ef480e06d10d582cc47af83f1⟩,
⟨1009,0x4001e209904582000f2061,52,0x290259507c809eb175e2eb451d068a121466843408c9e18f26408c7498c531aa314cc5e98bb317248ac91883dd083211f06fb03f1278c39dc2fc12482496491c9248b8a2cde501891d999a33226638cc50fbd203865f092b0f663318663ccca0e78⟩,
⟨1148,0x100078838411608003c818409201d,47,0x4914aed0f902ca81ab04f585d6175e12f82db0ba115106238bfb0ba9150c5fb0bf497ee04ce13a034212482496491cb37999a33222ae85c5140624763d7c797998e33143ef42f382ce0ade0fc480e198c331e665073c032c⟩,
⟨1665,0x37ac17808003c41c208b04001e40c2049,39,0x48f0aed15e828b227ac7c80baf14742eb464c99a11e466698924124b248e2e28ccd19912f7c3cbccc7198a1f7a179c2b783f120386630cc799941cf05104335847c24ac59bca03123b⟩,
⟨1674,0x6c8b3a0118080038413008b02c012407001c,27,0x1940916854313d61ab013105b504f6492092592470f0a49245c502ce0ade4070cc6198f33280cb0a23866b24ac59bca03123b⟩,
⟨1148,0x8003c41c208b04001e40c2049,19,0x623834097ec2fdc1a2823e0aba1714501891d8f5f0bce15bc1f8901c3318663ccca0e78⟩,
⟨1665,0x4001c20b704f8274116061,10,0x745123c27ee51b092494412bb459bca03123b⟩,
⟨2314,0x1bd60be04001e20e8070834017c0b804e822c100079,24,0x1dd22f0c79c95aa1f126548a2c8e0a320248f0a42124917146668cc8998e33143ef480e1447288259bca03123b⟩,
⟨2865,0x6f58232100078838416e09d04582000f2061,77,0xd242b3808f475e095d1d863cfc5920eee2b566548c6912631c141c9425302ca08323ea440e86d310fc2eb47c815e81670242835606812bb40cb0912078524922e28ccd197c24ac49447b30f5f0bce15bc1f8998c2d8e6684b6e8f23334c5ef87979991331c6628629847c331e665073c0fbd2038511ca20966f280c48ecc4f17e831305fa4bef17eb311c5fb0c3417ea⟩,
⟨2865,0x37ac11908003c41c209d04582000f2061,65,0xd111a48653c21315ab0d585e7c9228f9014b42aa475a8eb81d783a8c5050b381214547440e8a2510c210084f58b31311c6260c0e17ec2fd25fa0924124b248e4924ccd0f6615742e287af85e70ade0fc4cc616c733425b7479199a62f7c3cbccc8998e3314314c23e198f332839e07de901c288e59bca03123b⟩,
⟨1500,0x1bd608003c41c209d04582000f2061,37,0x2cd04d2207435605dc0d0257684f585b7166249209259247065859bca03123b1ebe179c2b783f133185b7479199a62f7c3cbccc8998e3314314c23e198f332839e07de901c⟩,
⟨2865,0xd3767402300f2068032416e09804581e40c201d,21,0x11a822d8106440e82ef0848162413382f9065848949248b8a280c48eccbe12560bce13a02b7901c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨3230,0x1baad9104642000f10708324116079030807c03a019,42,0x211095b091009d025302ca08323eb040e889e177412f8196166f32f849589288f663318663ccca19a11e465ef8797998e33143ef480e06841714501891d84e82ff85fa0bfb17e92fbc5facc4717ec⟩,
⟨3345,0x37ac100078838416e0a904582000f2061,74,0x4ae965412203e244d2068709903cfc75607b415522ea475a8eca1d4e5e384559508047609d866d84a608400b2820c8fac06584924b37999a332265f055d12511ecc179ccd08f231e5e1a105c51406247613a0bfb17e92fbc5facc15188e2fd8490c3560c9e16625b1cbdf198e331419ac2ee1256334c314c23e0fbd0ade0fc480e198c331e665073c0f5f⟩,
⟨3230,0x1bd608003c41c20b704582000f2061,43,0x59509228baf1f20226c43f081d1a221ab064f188e2fd82cc4aed0b8a2cde501891d999a33223d7c2f3856f07e26630b638c5308f8663ccca19a11e466698bdf0f2f1cf06638cc50fbd203819ac2ee1256⟩,
⟨1500,0xdeb04001e20e104582000f2061,60,0x9901ed075a899f1d4e22aca84023b04ec336c2530420103a5f78bfb089e05945facbf48a2014c610082db89eb193c13a0342066b0bb8668479199a62490492c923832c24926644cbe12561ecc2ae85c5140624765ef8797998e3314179c2b783f13318314c23e198f332839e07de901c⟩,
⟨1148,0x4001e20e104582000f2061,40,0x1f58106440e82ca059a09a435606810cd62cc44f585b72fdc1770b638c5308f8492092592470658501891d997c24ac49447b30f5f2f7c6638cc50fbd0bce15bc1f8901c3318663ccca0e78⟩,
⟨1500,0x4001e209d04582000f2061,67,0x3460b8916c40a2c34903608523086a1ab091e13f7244a4938924999a33223d7c92695da2cde3b844d1188e2fd8576470507271c221ca4253081d113c3d9879199a62fdc314c5428a201e5e2ae85c5078530d05fa8217841914c65ef8cc7198a1f7a65f092b09f52ef8501891d85e70ade0fc480e198c331e665073c047c⟩,
⟨1009,0x2000f104582000f2061,59,0x33146da16c21ad2336c7c4868f0d1a1a5433585dc1bc638283948727094c20746298f23113c2a147709868334c2880bf517ee085e106453189f52ef811f02f3856f07e26630cc78f2f2f7c665073c12240f0a4924b37999a33226638cc50fbd203865f092b0f6615742e28a03123b⟩,
⟨1148,0x46420008b04001e40c201d,55,0x4914aed06ac1f20595031789eb097c2eb45d784b90b6c13a02f38692331815f8556198f1ce83b5ccd099941e183cc0cc9199d30d06238bfb19a62fd45fb0bf497ee2490492c92387852cde6668cc8998e33143ef480e12561ecc2ae87af83f10d082e28a03123b⟩,
⟨1060,0x8c03c011608003c818403a019,47,0x2eccaac97be1f58314ccc7977c3174018c4fa9158000016dc177881d0832082017c84b804ce162421204e80bee179c2fc1247065848909128785249259bccc7198a1f7a4070cbe1256157449447b30f5f0d082e28a03123b⟩,
⟨1417,0x369c17c0bc022c10007d03c81840b001d,16,0x1d583a8c5e18a9d15441a5479c9991331c66287de901c15742e28a03123b⟩,
⟨1500,0x10004582000f2069030816006c01d,63,0x1ae0cd9148129084618c8098c731d463ac20c91ab23a83eb040e8ab4112e3b84924997c15741a105c513d41e1a5ef8b2a0f8a0b126274c4819a61e163c38cc8998e33143ef480e13c62ef827d4b37940624761ab091c09eb3318663ccca0f0f1ce8491c924124b0afc109023e03f124ac49447b30f5f⟩,
⟨1500,0x80022c100079030816006c01d,39,0x13e025f0aa215581770356123813d649209259247157449447b30f5f0d082e28a03123b1e165fecc4819a61e1c6644cc7198a1f7a4070cc6198f33283c3c73a057e084811f092b03f1⟩,
⟨1500,0x40011608003c81840b001d,55,0x3a8c5050eb5141e2aa47c88a5c248a5df0aec91540d58475021c8c53080620745108a3a10b41770b2a0f8a0b123d9855d0b8a1ebe4f50b37940624763c2c78697be30446240c4e99a61e1c6644cc7198a1f7a4070cc6198f33283c3c73a057e084811f092b03f1⟩,
⟨2693,0x80022c100079034818406e01d,49,0x488140423fc7c892412ef86354aec918c2470490c35604390806492455d12511ecc3d7c3420b8a280c48ecc1619a61e1c66446e00ee123a8207444b998e331466306298c790bb8663ccca0f0f1ce83ef480e057e084811f01f89256⟩,
⟨2338,0x40011608003c818406c01d,44,0x124419c820c86ac245635209e312382ef827ac4fa92482496491cb379406247665f09288f661ebe66987871991331837d83490dc0331c66286298c790bb8663ccca0f0f1ce815f8212047c24ac0fc47de901c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1148,0x20008b04001e40c201d,54,0x2440a0211fe3e44920977c31aa57648c611d4187c48e0921881d0d580bd821c8a85080624886298c791b801770cc6182c302a663ccd30f2f33283c387878e740afc109023e068406584924cc8998e33143ef480e125615742e28a03123b24a23d987af83f1⟩,
⟨1500,0x34dc0f004c822c100079034018406e01c,32,0x103a0bd88ea040318a628e8c481815331e6698cca06631e163c3878793bd1ce84f501960b8a2cde501891d9991331c66287de901c24a23d983359256⟩,
⟨1500,0x1a6e078022c100079034018406e01c,16,0xb6e16e02db0f2f0b7415f82ee0b8a280c48eccc7198a1f7a407092b0f66⟩,
⟨2338,0x1a6f07c03c0116061,8,0x1e1e39d0cca057e331e17dccc61256⟩,
⟨2693,0x4001e00b70500264116079034018403e01c,45,0x14531f14494c31f8df61ada13fc6c28dc01b3e1b4cc4e980233663e44cd319972736150ccb619662bd02ce07858f0e1e1e199033486651ce81e145c51991331c66287de901c24a23d9833592562bb459bca03123b⟩,
⟨2865,0x4001e00e105b827411607903801a00c2019,21,0x14591f1448f02f815e8312066cccd30f0b1e1c6644cc7198a1f7a4070aed14412cde501891d85e7⟩,
⟨3230,0x1b22d376740230100070836013008b02c00e003e01c,21,0xfac0832207416502cd18a609a4345032c280c48eccbe057e24ac5ef8cc7198a1f7a4070cc79994⟩,
⟨3345,0x23210007082dc13a08b04001e40d0058,23,0x57a091e0f9028b23b245d78dba311c2ea4bf617ee17146668cc8998e33143ef480e15da288259bca03123b⟩,
⟨2693,0x20008b04001e40d0061,37,0x123c2bd051647c88bb3154e667464f0d111662179c2bf0a850d581a04a2095da2ef827ac4fa85dc2490492c923966f15742e28a03123b24a23d7c335847c24ac24881f88f66⟩,
⟨2865,0x6c8c1e008003c81a40b0038,3,0x3b0854d0f0f⟩,
⟨3230,0x1baad6383e01e0069,2,0x76b8f0c⟩,
⟨635,0x33a011808002dc130090045816007001c,18,0x328054304c409ec165041920380cb03c2924932f8511c335966f280c48ec2bf1256⟩,
⟨3345,0x20009804582000f2061,42,0x7d4930504f627ac2db8c53192c3cbcbdf0b310bce15f8924124b248e492455d0b8a24a23d7c335847c24ac663c771151d103a225c491166f280c48ecbf719a6193c2a141f88f66331c66287de901c⟩,
⟨1009,0x10004582000f2061,28,0x23a8198c9de8ab41a226240cd30c9e2a3a207444b8a85124419ac23e03f12cde6638cc50fbd2038495855d0b8a280c48ec9288f66⟩,
⟨1148,0x100053828012008b04001e4038008,37,0x199d1c4e6698a2c97ee12281b0412e896d0ca029c89d2901c15742e287af89f52bb217e02a7123c09f619989121903290849347380e6107e24924a23866b24ac59bca03123b⟩,
⟨2693,0x6a01920b805802a414c0a4,3,0x4768a54119e⟩,
⟨2314,0xd3704001920a004582000f201c,54,0x48516d92d8e3c38c4c844a05460bd8cd097be1cd62278cc9199d334c0bf8236881d150a11f01650a6508080cb03c28b8a33226638cc50fbd203865eccbe0f6613ea15389b906662448640cc749900290849347380e6107e24924a23866b24ac59bca03123b⟩,
⟨3345,0x69b84ce1900c403201500a004582000f2019,33,0xa200b6a17b044f0f3018a66698cc782fe108e11b420c91581f3420741961224244a1e149248b8a280c48eccc7198a1f7a4070cbe12561ecc27d4aec85f8⟩,
⟨1148,0x10006402a414009004582000f201c,28,0x8f846781650f9808324070196197c0bf015389b90666244862a8c749900290849347380e6107e24924a23866b24ac59bca03123b⟩,
⟨1148,0x69b82000a004582000f201c,31,0x174c51b0edb0804298c257047c1a222428c551900290848f4924998e33143ef480e0e6113ea511c33592562cde17e02a7124d1ce00fc4a03123b⟩,
⟨2314,0x674014208b03c8180038019,26,0x2f1042e0b645fb8cd3199d0d82389c35603f0260a51049218b8a2cde6638cc50fbd203827d47381406247619ac92b05f8⟩,
⟨1148,0x10004582000f201c,48,0x1f222bfc79c8b0e313a39607c519a60bca3d94cce8db633285164cc7993c1cd417dccc6190226e2382823e14840ccc48f048514470a9c19ac9121249171459bccc7198a1f7a407092b12511ecc3d7c730924d1ce00fc4a03123b⟩,
⟨1527,0x34de08b03c80dc03a019,26,0x9904161910130842e05e20b2820c85cc06581e14cbe12561ecc2ae85c5140624765fb8bfd99a6333a6650cc7998c⟩,
⟨2314,0xd4e84001c20d8050022c10006002e816403e01d,40,0x2678106472900991f22000066e0b261f1414e81060de30d18379434985061ae819106c2032c0f0a4924b37997c24ac5764be017fb30046290cd3199d3328663c36089f51ce02e28a03123b⟩,
⟨521,0xd37840014009104582000f205c,53,0xe521f144cf85e20d250a1008242a10000156613cc06e04f8097218645580edc1c6a0cb03c292492cde2ae873086841cd45f00bfd980231206274cd3199d3328663ccc606c10d5848d42bf05f708f849589288f662bb23d7c4fa8e7007e22e28a03123b⟩,
⟨14,0x69bc2000a004582000f205c,59,0x63b09e7193d156039741cc0e111eca083010301ff1e063c3c007000008f211d821b044308e2027420c820906584924cbe0e611e5a39a8be017fb30041ba836086ac246a15f82fb925624a23d98aec8f5f13ea39c01f8868408f860b0cd3199d3328663ccc60aba1714501891d8785⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨14,0x34de100050022c100079,56,0x279c1fc8c7608e415ae64f423c8476086c397020c8f651c6a5b6c42e0a4b14922428705000e0dd41b0435612350afc17dcc1619a6333a5f00cca198f1cd43cb4cc612482496491c3c2924932f8495855d12511ecc3d7c73089f52bb239c01f8868408f82e28a03123b⟩,
⟨521,0xdebe9b820008b04001e40b0011,19,0x48e02bf06ac085c10e4bf7125615742e289288f661ebe27d4aec8e7007e2501891d847c⟩,
⟨2633,0x2000e106e028013e09004582000f2058,40,0x327a397071a16c7103a314c64f089e19282880bf4042e0afc48e09248b8a24a23d984fa95d91ce00fc4a03123b0d3211f0798198e33143ef480e198f33286674cd30209083265f092b000e⟩,
⟨3345,0x1a6e04c022c10005801b807c03a011,16,0x8441220bfb17fc04e65fa4bf402ca085c15f819612560d822e28a03123b⟩,
⟨3510,0x4001c20d0050022c10007902e816003e011,67,0x3e4033815dc0910557cbc206ea31185a90c158a3f199e28f06b48cc819b61a40349868e1e723e24b2a1484328a6464cb69961320664e4c9c193d1cb8492c9239224249c1e14924966f3334664455d12511ecc3984aec924d0d0811f070519942f7c6674cd30209001c6638cc50fbd20381b044fa8e7007e22e28a03123b⟩,
⟨3637,0x6c8823c0f1070834411605d01b807c03a011,19,0x35a41ce068b0d180ee466d8d242dec5c243c2998e33143ef480e19940d822e28a03123b⟩,
⟨3703,0x1baa08003c011608003c816007c011,22,0xc15988f088628947860c9e33223d9855d0b8a13ea39c01f89406247611f0cd09992331c66287de901c⟩,
⟨3510,0x100070828012008b04001e40ba058,36,0x311828e0bff0c531c6a5b1c73b8db60d821ab05248b8a33223d7c4fa8e7007e2501891d847c1c146684cc9198e33143ef480e198f33286674cd30209083265f092b000e⟩,
⟨3510,0x80028012008b04001e40ba058,14,0x7358db6333a66981048419331c66287de901c32f849581f8800e⟩,
⟨3516,0x1f00e0048822c0c0058,4,0x1b78389c80e1256⟩,
⟨3637,0x3647a6e133838414009104582000f2058,18,0x40e922908043b6c44a8ee1142a292c5118fbd20382e28a03123b2bb212b853289f5⟩,
⟨3704,0x10007883841b80d80500244116060,5,0x193b1cb862f09a11231⟩,
⟨4570,0x10007083701b00d00500244116060,7,0x64ecc5e0e5c24b248909129249⟩,
⟨3510,0x40014008b04001e40ba058,44,0xa3c3070365852b148462386b48a440d161a306920cdb267c4cf08ed06ac193a48d42018a63331e5ef8cca0e351b7812b86db0e0a331c66287de901c24a23d987af89f52bb239c01f8940624761a6423e000e⟩,
⟨4651,0x2000d805c02dc1520a004e026412208b,18,0x8c4937226ea63a48b0115622fc4a6c8e48fa72038491c9121225249259bca03123b⟩,
⟨4653,0x80022c10007901f00c0052008,14,0x15086ea20381e147b30aba13ea39c01f8868408f82e28a03123b⟩,
⟨3637,0x80038414009104582000f2058,65,0x17fc09fe62282a18baf05604d18708965426ea397497e993b32046314c5e18bd317618609a1123115ac216842c097e245a0b3c40e922b0d821ab064e92350806298ccc797be332838d4257124b06581e14b379991331c66287de901c15742e289288f661ebe39844fa95d9249a39c01f8940624761a6423e000e⟩,
⟨6568,0xdd5022c10007902c00dc052011,18,0xc0a188f05e8218444f046d06582e28a03123b33223d98cd09992331c66287de901c⟩,
⟨6569,0x100050022c1000790340160060011,36,0xd821ab03751235305615f8c47842e144a28803c2999124ac2ae89288f661ebe27d4aec8e7007e21a1023e0b8a280c48ec79819a133246698104800e331c66287de901c⟩,
⟨6569,0x80038414008b04001e40b0030,55,0xc6447783770dbc1ba81a1182a2fec5fb0bf4842e09d015f8cd716c718a6326464f0ee133520cb03c29991157449447b315d90d0811f05c50db62f7c6684cc9198e33143ef480e198f3328667440e99a8334c082420c8e3532f849584fa8e7007e2501891d800e⟩,
⟨2633,0x8003841920a004582000f2058,61,0xf89147a1874b9b8d9109723940bfb0e3414925fb4bf486ac085c13a0688857e335c5b1c3c29249333466449288f661ebe576434c868408f836d8bdf199d334266482440e7712b659bc77f848a33522e2840e99a813ea39c01f8940624766698104841932f84958007198e33143ef480e0e35⟩,
⟨2633,0x4001c20a004582000f2058,56,0x72a186010601ff0d58000091a809d0afc5fd8bfe042e311662285100a381932314c524848812b666a4cc799a133283cc0cc9199d334c082420c8e3506581e14b379991331c66287de901c32f849589288f661ebe27d4aec8e7007e21a1023e0b8a280c48ec0070db6⟩,
⟨521,0x2000a004582000f2058,13,0x209334c1064cce8dbc1c4e292480e197c24ac3d981f8800e⟩,
⟨2633,0x69b82000e004582000f2011,22,0x2bf12380b181ab021c99a6333a389c80e125615742e289288f661ebe27d4aec8e7007e2501891d847c⟩,
⟨3510,0x6f5c2000a004582000f2011,49,0xf0f1eca190c72e0099327000002218fa5041614e42a18e0a0bb6098417882ca0afc48e0356043930585fecbf7124806581e14cc7198a1f7a407092b0aba171449447b30f5f13ea57649268e7007e2501891d847c041212b8524800e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨3637,0x100050027c11608003c806402e011,52,0x15c61a4c244189b1f121ba8bfc965406820d10a42007531fc00007d2820b0a72150c924032c0f0a4924b37999a33222ae873089f52bb2493473803f10d082e28a03123b001c12b879804e808f835a42ec198e33143ef480e05db04126674cd30db6⟩,
⟨3703,0x1b22d37046411608002d81640ac03801b8074028011,22,0x6f285ff097218744cf84880dd428484608377069260a8bfb17ec2fd25fa092387850d082e28a03123b⟩,
⟨3637,0x40014009804582000f2011,32,0x1c6a1ab013082721cee35a42ec05db059413a02bf032c0f0a6638cc50fbd2038495855d0b8a1ebe27d473803f1280c48ec23e000e04126674cd30db6⟩,
⟨3941,0xdeb05b02b014c08003a01c208b03d81c00c806002d81640ac03b0160060022005,26,0x6515942ca822f87c4856315ce32b06c492492cde501891d999a332866747860ea733226684cc919a6331c66287de901c⟩,
⟨6568,0xda704001e40f107403841b00c905b82a413208b,2,0xb6399ae⟩,
⟨3941,0x40014008b04001e402e011,66,0x7b2809b18ea314ccd405ff2a90207430c0f0c08da11d824404430dd460a8c3b184730b05fe4bfc17f72fea0d2403a80dc000014dc106053f06581e14cc88aba0d0811f01048a49001c5ef8cd09992331c66287de901c331e6650cce99a61b6c17e036086ac246a38d49288f662bb23d7c4fa8e7007e22e28a03123b⟩,
⟨6569,0x20502d80f8076032010007c034016,3,0x14202ff97fc⟩,
⟨5600,0x6f582000f105f02e016e0a0045816c07603700f807402c011,35,0x5210af016541f122b9c7be86002ffa0e540ff800001385fd4cd48f900a04267c1960785249259bcccd199133426648cd3198e33143ef480e06c11714501891d8619⟩,
⟨5600,0x1bd6d3704001e20be05c02dc14008b040016c07003700f807402c011,19,0xff809907305fd8bfe1827304c1ba824415e00c320cb03c286840d822e28a03123b⟩,
⟨3941,0x4001e20a004582000f2011,45,0x122d08da2074cd699ae2db85b1c6298c772bc0664455d0e61249a11f01048a49001c5ef8cd09992331c66287de901c331e6650cce99a61b6c1b0435612351c6a49447b315d91ebe27d473803f11714501891d8f65⟩,
⟨4494,0x1b4ed6404402000f207083601920a90500264116060018007c03a011,21,0x118f318e3968c75993d235446388ea152f086e4924cc8998e33143ef480e0e612bb239c0a03123b⟩,
⟨2633,0x2000a004582000f2011,51,0x9d024d82cc18a6463840e82f62fbc6044c149828088626047870c9e1eca1b0435612351c6a663ccd097be33286648cce99a61b6c2924257032c33226638cc50fbd203865f092b0aba171449447b30f5f13ea576473803f1280c48ec23e000e⟩,
⟨3510,0xd9104001e20a004582000f2049,62,0x57198971f1266a42820543268c59509ba92fd3204631470518bd317639e091887852cde6668cc8924d133e186056b0858245a0b3c19606c113ea2e2840e922b08322924cbe06991cc2492c00706ac246a15f82e9925624a23d98aec8e70280c48ec7af847c1cd60fc463a998e33143ef480e0209⟩,
⟨3510,0x6c882000a004582000f2049,52,0x50c14c4278850409806054cd30f0e1b6c31d43c29991331c66287de8aba18f625f880e099f15ac216091682cf06581b0435612351ebe2e2840e922b0afc174c1048419149265f092b069908f8576473092511ecc492c00709f51ce00fc4a03123b⟩,
⟨3637,0x13384a00f2049014807c02e00a,6,0x9e80000a6208304fa95d9⟩,
⟨3510,0x2000a004582000f2049,56,0x327662f072e93422462384450b04ff0a0838d4c0a9802334c3c3ccce8db60c30267c56b085812fc48b416786c1103a1ab091592350afc174c925832c0f0a2e28cc7198a1f7a40709288f661ebe39844fa95d91ce00fc4a03123b0d3211f0007020908322924cbe1256⟩,
⟨14,0x100050022c100079,66,0x75e95dc1cac294c27984f8327665b4cb084b90c3062f0c5c98902ff62b58cd113422462669842c0f241e1e667444a890a10d6211c79897c033282074356198f245648d42018402081836d8202041914920824007124b0f0a3ef480e166f32f849589288f661ebe39844fa95d91ce00fc434c868408f82e28a03123b⟩,
⟨521,0x69bf3a00a104581e40c001d,9,0x57e279217dc735125613ea39c0a03123b⟩,
⟨1527,0x1bd7080022c100079,15,0x10e42028aba171427d4738140624761ab09218209001c11f01f88f5f⟩,
⟨14,0x80022c100079,36,0x9f835a413305230bb0176c1650d110afc10749e48e6b333a66982fb82090d821ab0921800e08f827d473803f106581e14cc7198a1f7a407092b0aba1714501891d8f5f⟩,
⟨521,0x1baa070822c10007901f00dc03a011,17,0xf0e088659f4533166f33222ae85c5140624760038cd09992331c66287de901c⟩,
⟨1009,0x1bd6078822c10007901b807c03a011,26,0x527043a1b8019dc7c496822cde6668cc8800e33426648cc7198a1f7a663ccca0e2704121b045c5140624764070cce99a6⟩,
⟨1009,0xdeb022c10007901b807c03a011,21,0xe740afc3c38212044107e2389c1049991331c66287de901c24ac2ae8cce99a60d822e28a03123b⟩,
⟨1082,0xdeb022c10007903080dc03e01d,38,0x33d86d31f123e40b41167d2d0661a8786188e1ce828e863c87852cde501891d999a33220038cd099920806298c20c83f132f84958bdf198e33143ef480e198c331e6650cce99a6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨1009,0x6f5811608003c80dc03e01d,45,0x188c0ce02acc56b0a5a1e72259c7c80f891e1c1ba8b40167f2cfa2998735843a1932100c1f886842490492c92387852cde6668cc88aba001c6684cc9198e33143ef480e198c331e6650cce99a60d822e28a03123b⟩,
⟨1082,0x1bd608083841b008b01f00e006e01c,32,0xcc64724531897e130224487c48f0e2cfe59f4533199a332249585f80bea2cde2e28a03123b2f7c6684cc9198e33143ef480e198c331e6650cce99a6⟩,
⟨1089,0xdd5022c100079038818406e01c,12,0xbb83b5c78e998e33143ef480e0f663318663ccca199d⟩,
⟨782,0x1b220bc83f011608003f81f40f206102f00f806e01c,36,0xcc64724531881d08320c382440adc313c1bbcc45032c0f0a6668cc8997c24ac2ae89288f6617e02fa8007166f1714501891d97be331c66287de901c3318663ccca0a5a⟩,
⟨782,0x37ac08b04001e406e01f,35,0x2be86f20dc2149c0c3858706d314b43e247c816822d063c302208e2708740fc4360966f3334664455d0b8a280c48ec9288f66001c5ef8cce99a6331c66287de901c⟩,
⟨782,0x1bd604582000f201f,55,0x45608d40c5312fc260417785950dde09a455285f00bce15f83648e741f203e247870c9e2d0059fcb3e977c1ce027ac4fa830e3318663cbdf1994333a6698924124b248e4890912878524926668cc8998e33143ef480e12561ecc2ae85f5000e2cde2e28a03123b⟩,
⟨1009,0xdd505e01fc0fc078022c0f2061,20,0x17562eb42f3857e1ce866847870c9e33242e28a03123b33346644cc7198a1f7a407092b0f66⟩,
⟨1082,0x69b82fc17804581fc0fa079038818406201f,16,0xd8c25e457685f015ac15f84b38e742490492c92392560d922e28a03123b⟩,
⟨1089,0x17e080838416e08b04001fc0fa07002f00f8076031,16,0x1e7e257456e0ad9331c66287de901c17d42fc85c50f0f2cfa59bca03123b⟩,
⟨1009,0x8b04001e406c01f,58,0x5d68c791568314c7d4881d083221602440ad60882663cbdf19941e163c3c21d06ea0da61b245870f911f140fc44f589222d0059fcb3e977c1ce027d4924124b248e1e149249991331c66287de901c32f8495855d12511ecc2fc05f5000e2cde2e28a03123b30586240c52030e⟩,
⟨1082,0x4582000fe07d03c818406201f,22,0x201998f0910370463c8aaf15b82ec450606d314b43ef480e0aba3120629018706c107e22e28a03123b⟩,
⟨1089,0x78022c10007903080e806201f,25,0x403331e28e8cca0f0b1e1e259c2440ad62490492c9238b8a280c48eccc8998e33143ef480e1890061c0fc44910f66⟩,
⟨1148,0xf004582000fa07903401840b401f,26,0x5808f0b1ac21a545560a401510294c55885dc331c66287de901c15746240c4e830e07e22c385c5140624763ce44910f66⟩,
⟨1082,0x6eac1f808b04001e40c201f,40,0x23a8198c2bf04390b6e20742020ca3112e2ad023e0a0308822488b418f9108741bc07c50785331c66287de901c24ac2ae89288f6617e02fa8007166f2fdc624018706c107e22e28a03123b⟩,
⟨1082,0x375608b04001e40c201f,41,0x81d23a8225c33185dc0872314c2018a3a331e3c2c53f0e740afc165052d0f9112445a18b41043a33226638cc50fbd2038495855d12511ecc2fc05f5000e2cde2e28a03123b2fdc624018703f1⟩,
⟨1082,0x8b04001e40c201f,40,0x5ec227840e91d40cc610e42bf0c53080616dccc60a3a331e6684cca1992333a10e81961991331c66287de901c24ac2ae89288f6617e02fa8007166f1714501891d97ee302a624018703f1⟩,
⟨1089,0x375408b04001e406001f,30,0x52d0f8216202448375078533342ae8c16030e0d820fc45c5167f193c3d98787167d1cd6667421d166f280c48ec0071991331c66287de901c⟩,
⟨1089,0x1baa04582000f201f,39,0x3e085010a0115062b582018967091411047870c9e33185a00b3f967d331e39accca199d2490492c923966f33346644cc7198a1f7a40707b30aba1714501891d800e31200c381f8843a⟩,
⟨1148,0x3f011608003c81a003e010,28,0xa0e31d02a1040c15442accb400f3914b03e283c2966f331c66287de901c15740038c48030e0d820fc45c50e700874501891d8441⟩,
⟨1148,0x11608003c81a003e010,36,0x334428bc3690c741e483c3c7c8840c1b78389871396862cfe11f020c998e33143ef480e197c24ac3d98c52043a156262401870aba1714295cb3794062476110400703f1⟩,
⟨1276,0x1fa08b04001e40d001f,29,0x6ea1626122852d0f241e1e3e447130e272d0c59fc80e078530581b0421d0ab131200c3855d0b8a14ae59bca03123b088200381f8847c⟩,
⟨1148,0x8b04001e40d001f,25,0xf0f0914389c3751680161c29607c504fc08f8295c80e07852cde2ae8007182c061c1b041f88b8a280c48ec21d0441⟩,
⟨1276,0x8083e01c008b03000dc062011,14,0x2440a0012bc39a8713966f331c66287de901c09142e28a03123b⟩,
⟨1428,0x375610104581e40d206001f00dc062011,26,0xcc60ad6331e2b647710949149a59f427e08e3118211e423b048a2490492c9238b8a2cde501891d998e33143ef480e0f66⟩,
⟨1500,0x2020fd04581e40d2060,10,0x7878ed11c36389cb3f9682203859bca03123b⟩,
⟨1527,0x1c008b03c81a40c0010,6,0x64a840c1c36389c7de901c⟩,
⟨782,0x4582000f201f,29,0x403331e31ec7710a4d2cfa17dc2ca06ea161c3e282ee047c088210e836083f130580c383c28fbd203859bc7b30aba1714501891d800e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨1009,0x3756101070822c0f2060,26,0x201998f0b283b883708a0f18f660b052c0f911f142934cd307851f7a40705c50f662cfa59fcb40166f13ea39c0a03123b⟩,
⟨1082,0x1c208b04001e40c0010,53,0x93f1abe0c3c4bf12590ffc4724c5e115631b04e6091b8a63080610641961224244a4924cbe125624a22fa85c506ac061c3d7caec8f0e33225ef8cd0999214b23278b3e998e33143ef480e0f6613ea39c0b40167f2cde501891d998f332866741f8800e⟩,
⟨521,0x38411608003c818009201d,33,0xf902fc2283c22202093334296464f0f662d0059fc36f048a08743c38b3e966f33222998cd0999207e26638cc50fbd203800384fa8e701714501891d8785⟩,
⟨1089,0x6c02e016e0a004f826411601c,3,0x19909cc1256⟩,
⟨521,0x1c208b04001e40c0049,31,0x10b855285d30afc11041049256157449445f80bea17141ab01870f5f13ea57647380c9e07e259f4b379406247600387b3198e33143ef480e043a⟩,
⟨1092,0x80822c0f206802c00dc032011,6,0x2170aa515742e28a03123b⟩,
⟨1148,0x2800fc05b822c10007903400dc060017,15,0x1ba858805390a741e14ccd1991331c66287de901c15742e28a03123b⟩,
⟨1428,0x2670a003f811608003c81a0060015,20,0x31203e405598a0f166a1ba827c04f50f0a6668cc8998e33143ef480e0aba1714501891d89f5⟩,
⟨1500,0x8c83f81f808b04000e006e030,13,0xa0f1f202450bf70b8a280c48ecccd1991331c66287de901c⟩,
⟨1635,0x46011603800c8058028011,4,0x48e0b281960785⟩,
⟨521,0xe104582000f2060,55,0x112817b081d23a8461848493980afc198c2ee059408f8314c104848a08742998cc78a59334266507870c9e332466741f895d913ea39c0196078533226638cc50fbd203865eccbe1256157449447b30bf317d42e28356030e1ebe59f4b3f96802cde501891d800e⟩,
⟨1009,0xe104582000f2019,34,0x64f19a6154a5fb821205e7331c66287de901c1ecc2ae8b3e866b247e6340c6b12ac1d1848945f506ac061c3d7c5f98e8b04122fc8007166f1714501891d9256⟩,
⟨521,0x70822c100079,45,0xdc015fe162434a8f39313a62407c88f8a334c3c2c7878f0c1ce815f81f886840cd648fcc6818d625583a3074582092d0059fcb3e9225331c66287de901c24ac2fcc5f50bf2001c59bc5c5140624761ab01870f5f⟩,
⟨1009,0x6f5c1e009904582000f2061,41,0x2f6112e20748ea040318a6663c51d19941e163c3c491032c33226638cc50fbd203827d48c318c531ae48dc9288f6617d40038b378b8a27305764bbe0209280c48ec356030e1ebe39d0c0a9890⟩,
⟨1009,0x375609904582000f2061,48,0xc442bb425c97f117801a546b28a0c141e3e286e78bb71b0a367c7c88a572d0436ecb4183f1313a5feccd3078513ea1a1022084fb268c6314c6b923717d42fc0007166f17144e60aec977c0412501891d86ac061c3d7c9288f66⟩,
⟨1060,0x37ae09904582000f2061,42,0x17b089e103a47502018c5314746240c0a832c332227d48c318c531ae48dc9288f6617d40038b378b8a27305764bbe0209280c48ec356030e1ebe6684cc9198e33143ef480e198c331e6650cce83f1⟩,
⟨1082,0x2f208b04001fc0fa07402e007803a014,14,0x311063815fe12e4c4c17f62fde622cc4507850d082e28a03123b⟩,
⟨1009,0x9904582000f2061,49,0xafa1bcc3700526043a14b4283c34a8f391f203e2421216822d065ef8787199d07e239d0ccd1991331c66287de901c13ea1a1022084fb268c6314c6b923717d42fc0007166f17144e60aec977c0412501891d86ac061c3d7c9288f66⟩,
⟨1060,0xc804041c008b03c8180020008,18,0x1570a570ffc17dc20c966f32f849584fa977c280c48ec7350e1b1c4c6674713901c⟩,
⟨1009,0x4c822c100079,48,0x18a632548ea0a0e103a1ba823884fc084860b0cd3198f333a386c7360e6a1c4e0fc417791863178631434218d831ae11049cc12370f0a3ef480e0aba24a23d985f80bea001c59bc5c506ac061c3d7c4fa95d92ef80824a03123b⟩,
⟨1060,0x6eac20208b03c818406e019,11,0x16dc2dc09222fdc36eccd31406247649587b305e7⟩,
⟨14,0x22c100079,35,0x32784fb8444085e1064531998c331e5ef8cca199d0848179c2c6057e07e227d4bbe0209061c00389288aba1ecc2e28b37940624766644cc7198a1f7a4070cbe1256⟩,
⟨521,0x1af611808741f20f206d032417c0b7050027c12008b030816406e019,15,0x5ce8b0305e914d64e807d29248331c66287de901c2c4e59bca03123b⟩,
⟨521,0x6ea820209804582000c2037,65,0x2330ddc07fc36086ac0412635096a0df609da13ec3358d690cc609842ed0c5304160ae011005b800001770aec84a401a22604bbe0f0c2d0859f8b408bf217d42fccb4292470f0a59bcccd05bd1714501891d8f5833220038ccb925705941064531998c331e6650bdf199d331c66287de901c32f80cb02bf1256⟩,
⟨782,0x1baa08c04001b00cf064826011608002f016c06e01f,58,0xacb0f892f185c485738f7d2b464e9830196c40c4a3c3424409810dd460a8c001447040c13d4279066b0000096c13300a80f0a4924b37999a0b7a66487ac1991001c0b2820c997c065816c82bf125624ae298ccc6198f33285ef8cce998e33143ef480e06d60d822e28a03123b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨782,0xdd50260116080030816406e01f,47,0x1ba8244031c0c4a0edc2c1039930545ff0bf617e92fd00c383688d6918a617682eb85d21bac0cb03c285bd24ae082436b05230d823490213041914c66630cc797be331c65f05c51406247615f892b198a1f7a4070cca199d⟩,
⟨1009,0x19d0104881428008b04000e006e03000f807002c011,11,0xedc1cb031c0dbc1ba819607850d822e28a03123b⟩,
⟨1060,0x4d824c0b602080dc06402e014007c032006,6,0xeb850b0b2416f429186c1⟩,
⟨1071,0x6f582000f1074034019e08b030817c09c01f,14,0xb890f901a301b4c7089225249c4924ccd1991331c66287de901c⟩,
⟨1082,0x6ea82000f1064822c10006102c00dc06402e014007c032011,39,0x29e074704240e52081821784a62d885b803c299921eb06644cc7000e0d8234902130b8a280c48eccc50fbd20385fb8c04981c2ff85fa0c3417ea04d20b28196081d3318663ccca199d⟩,
⟨1060,0x8b04001840bc05802800dc06402e014007c032011,19,0x29e074704240e5208183c286c11714501891d980930385ff0bf418682fd409a4165032c⟩,
⟨782,0x6ea813008b040018406e01f,59,0x33b066d87272de45c2421786cf084812686298efa0874267c40e8f0d091011b423c898107e261a0c1517ea2fd85fa4bf417ee04d234441870d24084c148c3c29991001c16f45c514062476664892b82ca0832298ccc6198f33285ef8cce998e33143ef480e197c065815f892b0209⟩,
⟨1009,0xdeb05802000e006f02e013e08b04001840b0050,25,0x165429083e24c81069531b219ac95613f70e4e51c09128785249259bca03123b33346644cc7198a1f7a407092b1243⟩,
⟨1060,0xdd502d812008b040017c0b805802800dc03a019,55,0x1ecc26404e11b1a35a47518da303e2144c1b9820b133e1b7800006460c6c22ac1a1009d097208ec13b04e80d081e14cc885bd33426648cc7198a1f7a4070cc6198f33286674165032c2fda6070bf417f62fd25f78bf5982a2fd810b820c997c24ac2e28a03123b⟩,
⟨1071,0x1baa08c84001f20e105e02d812008b03f817c09c03e01c00dc06201a,48,0x1e441f9cb8807bb1f1234607080aed1efa5c24300899f103a3c34783048808da2604912924e24922e28ccd199133243cc0bdf198e2c4e59bca03123b3318663c20c997c24ac5fb8bf5181c2fd03844692198a1f7a4070cca199d⟩,
⟨1009,0xdd5040012008b04001840be05802800dc03c019,66,0x40000009ba080018e0b12045808cc375042f09d435a43088d321b4437987c80b38248a4fdca23866b084829e06ff0e8e07e21e14924999a0b7a589c7ac1991331c66287de901c001c59bc165032c0d58495ccc6198f33286674bf717e92fde5fa0bef17eb30545fb0c3417ea085c1064cbe12561714501891d8e11⟩,
⟨1009,0x6ea820009004582000c205f02c00dc03c019,43,0x11b42ee081d2484129868b0d241e1a3c18629977c0942129024d0d4d1abe0fc4912924e249216f4cc90f5833226638cc50fbd2038003892186ac24ae6630cc79994333a10b820c997c24ac2e28a03123b⟩,
⟨1060,0x6ea823210004f822c10006102880e006e011,46,0x18e06ea089211b4507881d1f20129868b0d241e1a3c1862984a1094812686af832c244a49383c292491714501891d999a32f84958cc90f5833226638cc50fbd20380038cc6198f33286674bf717e930245facc1517ec⟩,
⟨1071,0x1baa07f0260116080030816006e030,62,0x79f954d0f7620741e304491f640c704d389102f9023fc50785dc1f2066687ac1991001c5fb8bf4981c2fd06048c1517ec14f03a3839498682fd40fc4119878505940cb021206ac061c495c10485bd2fbc5fac217041914c66630cc799942f7c6674cc7198a1f7a4070cbe0b8a280c48ec2bf1256⟩,
⟨1082,0x1bd608003fc1c20b804f822c0c205d,20,0xd2a3e24333165426ea51bc9229224249259bca03123b33346644cc7198a1f7a407092b1243⟩,
⟨1089,0x40a09a03f81f40c205d01f00ec06401e,6,0x2ff861115da379034a97ef⟩,
⟨1092,0xdd508c02fc10007e83c41b808b04001fc0bc03e,18,0x5930f7d1e7e59f07a9996c2c4e59bca03123b2f903d60cc8998e33143ef480e000e⟩,
⟨1009,0x6ea813008b04001840b0037,74,0x6da0cc52dec35a066d868f0d24108033584ed1f64635022216541f1211044cf8f0d1e0c12204c08959141e10bc7c8043a1c141c94394842407e261a0bfb189e2fda5fa8bf497e82fdc10b89120785249266682de857e1714664879816271eb06644007166f280c48ec20c8a632f7c6638cc50fbd203865f092b020924861ab018712573318663ccca199d⟩,
⟨1060,0x10007f03f41f20f207403681b00c904f8260116061,10,0x73e977c2c0a4908be416272cde501891d9243⟩,
⟨1071,0x37542660f805f82000fa064824011608003f81f40f406102f017007c038,29,0x182b0dd22604c4e0f0c1780567475b0eee1d462c94590878524926674cd099922dc03d60cc8998e33143ef480e000e161c2e28a03123b⟩,
⟨1071,0x6f5b75423107f03d01c209804582000c2037,78,0xacc8e851e1a4a844c085431dd21b843318dfa30565fa8c4c18a33140627c21784ed17e24954919996132b65888b0d12250f0a49242de99922c4e59bc20c8a6332f8490c5078b8a280c48ec6f30de41bda3e242120df62dc0314c2e90dd60d580c3892b998c331e665010497be1eb000387c8199a332235a42ed198e33143ef480e05d707e215f892b199d14f03a38c6d18d4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨1060,0x37adbaa11883f81c209804582000c2037,65,0x54304c25fa89c2866b313217a4bc6925c17805ce8bcd13791e7a10bcc6a12240f0a59bc2de8b8a280c48ecccb99a133240b2820c8a6332f80cb09218de41bda3e242120df62dc0314c2e90dd60d580c3892b998c331e665010497be1eb000387c8199a332235a42ed198e33143ef480e05d707e215f892b199d⟩,
⟨1060,0x1bd6dd503f81c209804582000c2037,29,0x160d2c1c1090b13966f280c48ec1048dd62dc0314c2e9198f33283d60cc8800e1bec35a42ed198e33143ef480e05d707e215f892b199d⟩,
⟨1071,0x1baa08003a01c009f04582000b605902b00dc032011,39,0x198c73b84e80a861998951944726ea57e4a4215d928e05df09259224244a492492b05bd17146630cc79994333a490cb0a0df61bac589c7ac1991331c66287de901c001c59bca03123b⟩,
⟨1082,0x23108c038413e09d0458184032011,17,0x5432542198c74504ed247e6350c6d122524ac16f45c51243288e59bca03123b⟩,
⟨1092,0x11804001f20e807083681b00b8,2,0xb06960e⟩,
⟨521,0x375409804582000c2037,47,0x19ac21d02f12fdc109092098da088837142178df62dc035a462985da0bae17486eb03f124861ab018702090832298c1960b8a32f815f892b17be2c4e3d60cc8998e33143ef480e000e2cde501891d92573318663ccca199d⟩,
⟨782,0xd9108c42000e105c02dc13e08b04001c80c2019,70,0x25f863315ba17684558725047609d825c869530d05f78bfb0f891f205fa8bf597e92fd05fb833182ca1b22128420c97291a4849642a1965409d01a10a3c147528f43a1470892a3290819ac922124128d81a04921924b065848909128785249259bcccd1991331c66287de901c32f849582de8b8a280c48eccc6198f332862f8c6d1903⟩,
⟨1009,0x4700c205b020807c03a019,3,0x12f82740684⟩,
⟨1060,0x1b2211884642000e105c02dc11608003901840b2019,47,0x2c847488ded173c3e4066d8b38290251387c49484288248fc92014470cd60fc46b48dc80bb4175c9248b8a2cde501891d999a33226638cc50fbd20384958c6a19030d580c3892b998c331e6650bf7189e2fd05fd8c4c17e9⟩,
⟨1071,0x6c8846211907c838416e09d04582000b0038,25,0x95d2bec2450b948b3828a25154a421441247e4900a23924917146638cc50fbd2038589cb3f166f280c48ecc6a1903⟩,
⟨1137,0x375423108c83a01780a004c022c100061,68,0x2c445c34ad30d182e123c346920ec416343bb875e179a164857f853e0f3f12ba1b4c4880f9016705204a421225249c4924ccd19a13324640c356030e24ae5fb8c4f17e830545fb021784242cfc589cb378f302ef827d44f582093318663ccca12472490492c7ac1991331c66287de901c001c66742de857e24ac2e28a03123b⟩,
⟨1148,0x6df34dc190070822c074031,19,0x48c4786841912ce122092412471714501891d9991331c66287de901c32f8495856b124b⟩,
⟨1137,0x1baa11884641d00a004c022c100061,66,0x92c84191abe0ddc39288ab0c4e1ad048a047c0c3012e434a8f89068c59502389224244a1e14924999a32f86648c5f06ac061c495cbf717f62fd261a0bf5068409d019ac21784242cfc589cb378f302ef827d44f582093318663ccca12472490492c7ac1991331c66287de901c001c66742de8b8a280c48ec2bf1256⟩,
⟨1276,0x69b8238110070822c0c203f00f8074022008,9,0x8ab33561b1035a095b171459bca03123b⟩,
⟨1060,0xdd508c42320e804c022c100061,50,0x2110488122013f0165041d08e219ac217842430545f78bfb17fc2fd85facbf497e8065816f45c506ac061c59f8bbe09f513d6082492392482496589c7ac1991001c59bca03123b1e606638cc50fbd203815f892b12573318663ccca199d⟩,
⟨1071,0x37ac17e07883bc19e08b04001780b603b,13,0xf9015c05c487770b8a280c48ecccd1991331c66287de901c⟩,
⟨1071,0x6ea84620e804c022c10006101f00c403a011,68,0x2a0e5820ad5842f1a4862781dc97f50ce45b1c1ca04b91ad23c3440e8dc81b8c094015c048a08da107c165032c0f0a49242de97be2da4314c2ca842412b22e2827406180d580c38b3f09eb248e492092596271eb06644007166f1e6015f892b125708f862f8bbe09f50412501891d998c331e6650cce9992331c66287de901c⟩,
⟨1137,0x33a02310708324116010,7,0x3eac20e841920384924cbe1256⟩,
⟨1071,0x1baa11883a013008b040018407c031,84,0x2afe6528b5495a632b64e38b04178c2c1e53d49d19379295a17a47d1125b24c8514474514812908510491f94472d8e19ac786881d085e1228236922424926648ccb97be319c6350c7619032da412b86fb0d690bb409a415c02ca08e2314c2ca86ac061c59f84f592472490492cb138f5833220038b378f30331c66287de901c2ef827d4104832c0b7a15f892b0b8a280c48ec92b998c331e6650212199d⟩,
⟨1148,0x1ac80ce038413a08b030814007c038018007c022008,21,0xcdb047c5138377123f2480511c3c28b8a2cde501891d999a33226638cc50fbd203865f092b04ae⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1071,0xdd508c41d009804582000c203e,53,0x34100ea1a10488066b08f8036c0000205085e1e14c6a02b80b7a2e282ed0d4804d20b282388c530b2a0cb0356030e2cfc27ac92392482496589c7ac1991001c59bc798198e33143ef480e12573318663ccca199d084815f892b177c13ea0824a03123b⟩,
⟨782,0x6ea84620e804c022c100061,67,0x3cf4acc84c92d8e5f744ce8f0d1dd208b001500d101b600c80990076000022ac10286c40d682c304ad842f1a9009a416504ae08e25b48629859508481ab0187032c0f0a49242de857e24ac2e28cc90f302c4e495c4f5998c331e6650cce92472490492cb3f177c13ea0824b37940624763d60cc8998e33143ef480e000e⟩,
⟨857,0x1b7cd3707e03e00f9074026011606101f80d803e011,41,0xe832c3456a879e8ee909960d644ce8f0d0054034406d813200ec000045582050d881ad09249991331c66287de901c0b7a589cb3f177c13ea256c586166f1714501891d84ae05940cb02bf1256⟩,
⟨1060,0xdd507e01f20e8070836016e08b,13,0x178c2f3457acb0d198e33143ef480e16272cfc59bca03123b⟩,
⟨857,0x36f9ac80fc07c03980f9074036413008b03080fc06c011,38,0x2100cc42fec6358bf492ac083e13a0335868124861ab01ac92250b7a15f892b125713d66630cc792472490492cb3f0dd62da43a0c7438e882ef827d459c0b0c2cde2e28a03123b⟩,
⟨857,0x1b7cd6407e03e01cc07c83a01b2098045818407e036,55,0xe0845583420d881ad034697f60d583310bf492443174099c274122724b219ac20c923c06b22c3059c1224244a1e149248b8a32f8589c92b89eb3318491c924124b2cfc59bc6eb0e831d0e3a20a5182ce18a65b48bbe09f5280c48eccc78fbd203815f892b032c⟩,
⟨898,0xdd507e03e01cc07c83a01c20b7050026012208b03d01840b403e,58,0xb000f902f341b18bc60eee2a1656ac64e0ca1058a60e8c4f17eb2fd05fb813486ac31d2331092218bb317462e49139259244848949248b8a33346644cc917be331c662892b998c2cfc59bca03123b1bac3a0c7438e88059c314cb690424331e6650cce8fbd203815f892b032c⟩,
⟨617,0xdd507c02000e806e03401700b7050024011607a03081680b004d02480f803e019,43,0x3e40af406c624783bb833595ab0844328424402c5047c49245c5166f280c48ecccd1991331c66287de901c3318663ccca199d09341064cbe12562fdc6278bfe17e82fec5fa4c1d17de2fd609a4167032c⟩,
⟨1071,0x1ac80e607101b80d4068032011604c,10,0xb52168f1990333c66d9224249c66287de901c⟩,
⟨617,0x37540e804c022c100061,65,0x17f62fd2108013384e80d0819ac34086ac04d210bc20c838206b20b38a518f7d280a37d86298f551d103a1c74197422da45cd06eb042432c06550c8e9909061c0cb09270b8a32f815f892b19922c4e495c4f5998c331e6650cce92472490492cb3f177c13ea0824b37940624763d60cc8998e33143ef480e000e⟩,
⟨521,0x1baa04c022c100061,42,0x133868a2fd8604c18682ce0ba425f840e8c531e0c3d24b7017a904d259f8bbe09f50412495ccc6198f33425ef8cca0f5833246674196166f33226638cc50fbd203800382de857e24ac2e28a03123b⟩,
⟨617,0x1a9c08c04001c20c804581840b0019,21,0x6810cd61ab013389eb0b2a0b382dc125718a66630924124b248e0cb07de901c1714501891d9256⟩,
⟨782,0x14808c022c0e20680308160092019,13,0x20f058600001310c6102280b3819607850b7a2e28a03123b⟩,
⟨857,0x37ae100074838419008b03c01840b0019,18,0x17e897e103a31501870ef11e3e3cc4be01994331e09a480e032c0f0a5fb8c1e8ee1⟩,
⟨857,0x1bd708003a41c20c804581e00c2019,19,0xbf44bf081d1de23c7cbe01994331e37b062a0c530bba17481ac832c0f0a3ef480e0ee1⟩,
⟨898,0x37ae0f90748324116019,18,0x17e881d12fc5e2c78596d82dc254b4b6b16da06581e14cc8998e33143ef480e0ee1⟩,
⟨1148,0x37ae0e9064822c0f0019,23,0xbf44bf081d1de454bcb6e99a133183d58cc78f2f2f7c66507ac838206581e14cc8998e33143ef480e0ee1⟩,
⟨857,0x6f5c1d20e104581e00c2019,22,0x18705d218a6663ccca0efe1eb259f4b3f035908f83b84b37940624766644cc7198a1f7a4070bf7183d⟩,
⟨782,0xa404601160710340184092019,2,0x18705d2⟩,
⟨1417,0xdebed3b4dc0f206c03241700a004581fc0fa0710340184060019,19,0x10647d484a4103a24f417e832c0f0a4924a03123b33226638cc50fbd203865f092b1883⟩,
⟨1417,0x1bab080838411607803881a00c2019,34,0x7d4897e1302162462999a11eac663cbdf19941f223e284910f592d0059fc744967e17d42fc09248b8a2cde501891d998e33143ef480e0f1d061c60f4bf719a6⟩,
⟨1428,0xd9169b81c20d8064822c0e2031,10,0x7d6097e1302501891d97be331c66287de901c⟩,
⟨1428,0x34dc0f8070832413008b04001c40d0061,52,0x13d61a0436f066b115609843560389040407fc1e5091a12740000119822c0948034416504191f58207417e85942f7c3d6492892482496491c1960785331c66287de901c32f816f45c5140624765f84bf7182c310666982c482090afc49580071257⟩,
⟨1429,0x34dc0e104c022c1000710340184060011,39,0x27ac34086de0cd622ac13086ac071208080ff83ca123424e800002330458129006882ca2490492c923832c0f0a16f45c5140624765f84bf7182c310666982c482090afc49580071257⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1463,0x35380e1064826011608003881a00c2030,34,0xbb115f913d63eb023884030832165440e82fd2490492c923832c0f0a501891d8fbd203865f01ac830e307a5fb8cd30589041215f892b000e24ae5b482ca198c⟩,
⟨1428,0x1a9c070832413008b04001c40d0061,33,0x17622bf227ac7d60471080610644bf048a0b6e5b482ca12573318492092592471f7a40705c51406247665f01ac830e307a5fb8cd30589041215f892b000e⟩,
⟨1463,0x1ac9d3704001f20e1064822c0e2031,11,0x4c6820c897e091440709248b8a280c48eccbe1256⟩,
⟨1463,0x1a6e070832413008b04001c40d0061,20,0x2634106440e859505fa16dc1960785249265f0cd30589041215f892b0f593328663c2ca000e⟩,
⟨1500,0xd3783e41d00e106c026012208b,7,0x4c402fb166f280c48ec2bf1256⟩,
⟨1526,0xdeb89981c20a1045806402200f,16,0x4040984000066b013051043c2966f24ac16f45c5140624765fb8165032c⟩,
⟨1260,0x69bc2300f907403841b00a0045806402c011,12,0x9d819ac33182610f0a49582de8b8a280c48ec165032c⟩,
⟨1260,0x3757a9dd3786701f20e8070836012008b0308140060019,26,0xa27123f19b819ac0dc007700ea000010104ec0bec08cc11607852cde501891d97e12fdc669874702ca083265f092b032c⟩,
⟨1428,0x70832413008b04001c40d0061,34,0x24504ec31a858446fb0d740504129016504190bb816dcb138f5917be6650cc7859406581e145c5166f280c48eccbe17ee06b2669878e8589041215f892b000e⟩,
⟨1429,0x70826011608003881a00c2011,14,0x2ca848a1714501891d8c540b280c38c1e97ee334c08242bf1256⟩,
⟨1463,0x6b273a011c08c04001f20e105b82a4140098048822c0c2008,25,0x6ac24880fc4742866b24b248b8c6d18be1ae85468141026b244848943c292490b7a15f892b0b8a280c48ec74717c0⟩,
⟨1463,0x6b273a011c08c04001f20e807082dc1520a004c0244116061,11,0x46a8c7498be3176456017785b72448489492497c0⟩,
⟨782,0x38413008b04001c40d0061,35,0xbf44bf081d0b6e27ac201041d083216547ac999424ae663c62a0c530b28162418712482496491c19607851f7a4070cbe17ee2ff660f41ac99a6041215f892b000e⟩,
⟨1417,0x1ac9d3704702300f9074038413009104581c40d2061,15,0x16dc4f5881d14c62240be012482496491c98812572cfc59bca03123b⟩,
⟨1428,0xd4e04602000e1064022c0c2019,5,0x5d204d2314c7de901c⟩,
⟨1417,0xd3704702300f9074038413009104581c40d2061,26,0xafe89eb2c0e5d3853298b932c05b489178fab0b28663c2c4967e2c4e4070924124b248e49242bf1256262059bca03123b⟩,
⟨1417,0xd3704702300e8070826012208b03c01c40d2061,19,0x3eb040e8c531126663c7978ed61dc432347ac92510b12501891d998e33143ef480e0f1d⟩,
⟨1417,0x4702300e8070826012208b03c01c40d2061,10,0x62a1230191e24882c493102cde501891d8f1d⟩,
⟨1429,0x11807c83a01c20c804581c40d206102a006402200f,30,0x335843a04c21ab010101ff0000034492b844418a837d86440d7404d63cc4cca198f0b281e1492b05bd17140b2819616272cfc59bca03123b⟩,
⟨1463,0x50023010005c0280116080018006402c011,17,0xb380ccc1ba827d84f50cc609849120785249249582de8b8a280c48ec165032c⟩,
⟨1260,0x3e41c209804582000e2061,44,0x2c2248f8c6a198f0cd613b0cc6007501a2000010105b72da41654b3f16272cde60b011602820bec08cc252078509142e28a03123b05940cb0bf084190b120c381ac97fb2fdc0038cbe0e8e334c08242bf1256⟩,
⟨782,0x1c209804582000e2061,58,0xc6a92ac25a83a305f90bf309f619ac2db866304c21ab0a8e820203fe2074000089301a2495c79789221eb213b02fb02330914129016504190b120c3878e9247065848943c2966f331c66287de901c32f816f45c5140624765f84bf717fb30583a381ac99a6041215f892b000e⟩,
⟨1260,0x69b82000e1048022c0c203000e006402e007,19,0x27ac328020b040a4070924124b248e492492b841932f8511c33592562cde501891d8543⟩,
⟨1260,0x1f00e105c026012008b040018406001c,46,0x66017030de02ce091e144e19b601dc1188d480084000027605b7288219ac3c285bd17145f84bf7182c334c0824b3e8efe061c6644cc7198a1f7a4070b37940624766630cc799941eb20038165041932f80cb02bf1256⟩,
⟨1260,0xf807082e013009004582000c2030,27,0x8080000233013a35206e3026104ce1a1027607850b7a2e28a03123b2fc25fb8bfd99a604123a38165041932f80cb02bf1256⟩,
⟨1417,0x99823811807c022c0c203c01d8074032008,14,0x25c861d1b8c177813384e80f0a2e28a03123b331c66287de901c⟩,
⟨1429,0x3757a6e0800384170096048022c0b603e01d807803801a,21,0x60515d0267c7c889eb248a1940356101c2490492c9239249334c495ca23866b24ac59bca03123b⟩,
⟨1526,0xdd5edf02000fe07903c419e0c904581840b805b02700f807601a,13,0x9a9178018147c50ae81a243e445c5140624766274cd30df6⟩,
⟨1429,0xdd5edf35900f207883a01c20b8048022c0c205e02e016c07c03b00e0068032017,35,0x520cb8915e80bec34901dc89eb0736148c2ca92482496491c3c2924933143ef480e180233181650cc7967d2fdc669820c997c288e510433592562cde501891d8543⟩,
⟨1526,0xf807082e013e09d04c022c10006102c80f8076011,35,0x3bb856d15ab1f226550922843a249262901ac96c70b28663ccca0f592cfa5fb8cd302091dfc0c380071991288e59bca03123b0bbc6638cc50fbd203815f892b0dc8⟩,
⟨1429,0xf807082e013009004582000c2059,47,0x165427f86250d5817d86e40dc60bbc1e14c0103591dfc0c38cc88f562f7c6638cc50fbd2038495c4ad866b0b121220cc6198f33283d64007095909d859bc5c5140624760b2820c997c06583a38bfd97ee334c08242bf1256⟩,
⟨1260,0x7c0384170098048022c100061,41,0x9eb085c09ec2ca85890910256427612482496491c2de8b8a2fdc5feccd302091d1c59f477f030e33226638cc50fbd203859bca03123b24ae6630cc799941eb20038165041932f80cb02bf1256⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨1068,0x3e01c2098048022c100061,26,0x216046d13d62074aed151d09d81064924124b248e2e28b379406247665f02bf12562fdc6698104998c331e66507ac800e⟩,
⟨1260,0x3756191080038414009d0458184070030,10,0x3780b38248048f43c28b8a280c48ecc6818ba⟩,
⟨1429,0x3e01c209804582000c2030,50,0x35603f12464150c2ef0b3804c2099c488066b09d81e142de8b8a2ff660b092b931031aa62e491882cd103a3eb021612510b2859f477f030e332259bca03123b2fdc669810497be331c66287de901c3318663ccca0f59001c15f892b032c⟩,
⟨1068,0x1f00e104c022c100061,66,0x6fd0aed1f2238287c51481247e4900a23866b0b122b5842c09590b2a3ba416695aa3204634040e995413d662f4c5d0fac1f56298c918931008585b1c2ca198c331e59f4bdf19941dfc3d6492892482496491c1961249171459bca03123b33226638cc50fbd20385fb8bfd989d1d1c0d64cd302090afc4958007030e⟩,
⟨1417,0x6441f20e80708274116061,17,0x161a1d0e4de491f925c32ba6340c5d98ba2448589cb3f1447288259bca03123b⟩,
⟨1429,0xdd588c43901c007403981c20d8068031017009d04c024011607d03d81840b203b,29,0xfa21f2e3ed48dc94810bba3e445738aed2490492c91212491f7a4070a2394412cde501891d98ac31cc10e820c997c2fdc66982bf1256⟩,
⟨1429,0x19c076838413a09804582000c2031,84,0x6e60dc41cd8648195833703560d663318124c18c0ad615ae165479316a42f2637e8582155b1dd2492cc01184a313a256c4ac8f8a24803828a271614328a6570c88195e2c344de492e043a08885154743967e2c4e0a0812a02ca06581e146e40d48083e13b42de97ee11c6230423b1247249011e420c92591d0848fca23858908580d64cd302090afc003892494412cde4890912997c24ac2e28a03123b⟩,
⟨1082,0xce038413a09804582000c2031,63,0x26a45e006bd15ce1ab024412573318663c6b499941e1e56a82ca8254050410e8165041924b258882220e8428aa3a1c7050f8a26f213b491f924024b80cb091212250f0a4924cc7198a1f7a4070cbe05bd2fdc627418716272cfc256c5c51447288259bca03123b0b1210b01ac99a6041215f892b000e⟩,
⟨1429,0x46021d0fc03e41d00e106c02fc13a08b,22,0xa3d145b280057f4a2a92552f3459dc222161b2e9c5868924124b249c589cb3f166f280c48ecc7c9961⟩,
⟨1082,0x38413a09804582000c2031,42,0x165026b0832663c92c82691d065b486eb059529086408cae98d431a66344c67843a0b125104a23832c244848943c2924932f816f45c517ee06b26698104857e24ac0038b13967e085859bca03123b⟩,
⟨617,0x11807c83841b208b03080f003a019,17,0xc6663c104026704d25b486eb032c0f0a16f45c5167e2cde501891d84e8⟩,
⟨1417,0x7c83c41d00e106c0260116009,18,0x8d8881d31761770918841905940b34177832c249265f02bf12562cfc59bca03123b⟩,
⟨1417,0x6b241c209804582000c2031,55,0x4aa46f112430d5831502498488083248c456b98da317c187422204b907e237d82a18dc81b8c35d01238255050416247879994249648943c2997c0b7a5fec7470359001c0c38b13967e097013a0134866b08742564b378b8a280c48ec21617ee334c08242bf1256⟩,
⟨10,0xdebe9b82000f90740360130096048022c0c205c02b015006201d,39,0x3e94cad946c2bf61ab06b484220c3a27ac005081d09100bc404e846d08324920925924706586638cc50fbd203865f0c01095b24ae12e4274057e24ac5fec4ac966f1714501891d8785⟩,
⟨1526,0xd3703e41d00e106c032412208b,20,0x2bfa581cba7196013d662e47d58a65245e4c4080e12482496491c92496272cfc59bca03123b⟩,
⟨10,0x1c209804582000c2031,37,0xa0a86371812a02820cc6107c16504190bec1650cc6198f0b1209a4274066b08742564196078532f816f45c517ee1d1c0d64cd302090afc4958007167e085859bca03123b⟩,
⟨1082,0x23811808803841160610180074032011,20,0x80804e83931a903718331841f06581e14cbd997c24ac16f474706841714501891d84e8⟩,
⟨617,0x8e04602200f9074038413008b038018406001d,29,0x18be32c048c4afd8f0f3328663c4f58594080417d82ee0419087412e013484e80d0849209259247171465f02bf12562cfc59bca03123b⟩,
⟨1082,0x3e41d00e105f0274116061,13,0x161428aa3a1ca42123c2492589cb3f1447288259bca03123b⟩,
⟨10,0xe104c022c100061,44,0x832496420f8e831bac5868cb004f51f645f2037506f0167010e827614410cd609a4005167e2c4e10b01870359203848909128785249259bccbe000e0b7a15f892b0b8a280c48ecbf097ee2ff660b0cd30209⟩,
⟨739,0x2300f906c82f816e098045812006e01c,34,0x4b6975a0dce48f47d5999422b03150cc782e305de100820183f0083208802170dd606584890912878524923ef480e0b8a32f815f8a23866b24ac59bca03123b⟩,
⟨782,0x4041f209804582000c2010,36,0xe4e177c4b98a511e1e2c147011994331e10082018fbd203861b02dc17ee0afc4958b408f910dca5a143c289f52ef80028c1619a6161c3e28b42166f04122e28a03123b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨782,0x2020f904c022c100061,47,0x3a8c7588b211bf62bfc6f68de61bc835a42ed0f0b1e1e0a08217048a05940c385078b0e0dca3e447c516812d0a5a101960785171459bccc8998e33143ef480e057e24ac5fb8c16189d3148669810489f52ef80028a03123b⟩,
⟨1055,0xdebec882000f906c02f81780b804c024011605602a012007c037,22,0xa4212432c2816c81c1125718a666306fb198f1ad26650924966f280c48eccc7198a1f7a40702bf1256⟩,
⟨1068,0xdebe9b82000f906c02f81780b804c024011607002d80f806e028,19,0x5210b0a12431de816c840e9257249259bca03123b331c66287de901c0afc49586f60df6⟩,
⟨1068,0x1f20d805e0260116080030816c062011,55,0x1cb06f28de80c0a269856b84930b0816c8253924332a45210caf16142bf03bf4cc7998d331810b06fb124b24920038c36046d1e1e107c2ed042e05040b281960785095c256c18715da2bb259bc2dc17ee0afc495892689f52ef80028cd3020909142e28a03123b⟩,
⟨1068,0xf906c027413008b0400184062011,54,0x36502062d88000069201740d5810d492194843206658092b95fb33180e08cc785dd0bbe10b0787841f0bb40a08217048a059412b81960785249266287de901c300449342dc09f52fdc6698104857e24ac5768aec977c0014511c187095b2cde2e28a03123b⟩,
⟨1082,0x8002f813008b02400dc038010,13,0x122f18a848f420103f008324924b379406247665f03359256⟩,
⟨1171,0x1a6f0f804402000f1074022c0c20300178044010005,17,0x15a01a4a33701dd0077046608c42538785249265f092b04ae33285f00cc7998c⟩,
⟨1171,0x1a6f0fe07c01f209e04e826011608003080f8060011,59,0x5934774944f128033701e50077046608c42520f0f0926000010588e40cc6230046504f52f9016c837506f02490491ccbe17e13106511cb37830e095c0b281960ad70dd01e142de982c24960e0862a05b83328177ccc7998c085c5fb8cd30209171415f892b09f52ef80028a03123b⟩,
⟨623,0x1a6f07c836013a09804582000c2011,91,0x250046904a91e1e5c44bc90eee29c24ea47d68ea82f064e1ca6394d729982a1453108c02c0213ec7a108e41f22198c41608ef141e14f4137849324865210ca91968318463e0b09961432bc6570cad99601bec57ec2ef97c033280e08cd1198f18a86634cc61248248e4924cc50fbd20380038c41924d0b705768aec94472cde0c38165042e2fdc27d417f177c06582b5c374042c00141e142de857e24ac2e28a03123b30586698104924b⟩,
⟨1171,0xce8046013c09801b804401e00a,5,0x3fe05d035604ae⟩,
⟨1208,0xce8050023010005b827c1160800180070032011,15,0x150c2db865024861b5880e12492bb4511c33592562cde501891d84ae⟩,
⟨623,0x1f209804582000c201c,32,0x9ea1ba812d86c10d5812e092b826f08580b2821d030e05c60cb03c285bd171460b0aec924d0b7027d4bbe000a280c48ecbf719a6041215f83359256⟩,
⟨739,0xdebe74013c098048022c0b6037,8,0xd8216c83560b8a280c48ec2bf1256⟩,
⟨1068,0x33a026708003681b009f048022c0f001c,25,0xf4e32064dc49d594840ccc19409fb922424926638cc50fbd20384934aed15d9288e19ac92b166f280c48ec36b1243⟩,
⟨1082,0x3757b4ed91099c2020e806d036013e09d04b822c0c2019,56,0x173e336cb43144b1f223a9ca6b88ff2f262a1424914dc31d22074c6a18d1000813b406d84f52e52198c53593a52740150c1961249332216f45c5181530585768aec94472cde501891d97be331c662862984031f7a40702dc09f52fdc669892b12573318663ccca1243⟩,
⟨209,0x9804582000c201c,66,0x56e0de609103e443780f8a2d065a0877f00d10000082c2a1053d0cc613b4c678fa5087410b092182e31bec1778217047c14c6495ccd0840318a666307ab198f2f7c66507ac925104de511c335924806581e14b379991331c66287de901c001c16f45c518a4249a16e04fa977c0014501891d97ee334c08242bf1256⟩,
⟨623,0xdeb83e011607803080dc03a019,19,0x1a482ef02f1085c100ccc799941eb20cb05c5140624766638cc50fbd203816e0bf71256⟩,
⟨782,0x9804582000c205b,57,0x8c011c820f442002fe10384738975915b1f5662f8afc838218a82b5c6af8402083218742c20dd605e212e417d06921bec4070924124b248e0cb091212250f0a4924cbe17fb30d857642dc17ee0d082e28274030e04de03444fa977c0014501891d99a6041215f892b000e⟩,
⟨1082,0xdebeb2411606102d00dc03a019,8,0x5f4162c2ef832c1714501891d97ee⟩,
⟨10,0x4c022c100061,34,0x9210f8a24861a5435602f1070410e492b840318a66630cc7843a061c09bc06885b813ea5df000517ee334c08242de857e06583ef480e0b8a280c48ec92b000e⟩,
⟨209,0xdebe9b84ce0fd07c837019a099045820006e01d,30,0xafe964412da65a0c8198ff31fc521020e06ea08721b043560fb02d0840703c2924927a827f03420b8a3058576492692572ca859bca03123b⟩,
⟨209,0x37ae26707e822c10006102e816806e01d,52,0x10b0207456b122b0c30107020c86ea0bf810e436086ac1f605a086b48efe1eb24944068965424961e149249991331c65f092b000e27a859bc73a000a13f81a643420b8a280c48ecc01182c2bb2382866d998a1f7a407034692573318663c6ba068f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨521,0x1a6e07c83c81e20e806e033416e099045813006e010,20,0x2e6c4f4c66098be3174496499e8404083810649121225249265f092b12572d0259bca03123b⟩,
⟨209,0x1bd7133822c10006102e816806e01d,48,0x1f3229bcc5513e4299e595cc6a98d722a848d47d8123724861ab021d84ae04125a0478317be1e1c3d60cc9199d1f14034492b998c19b6663c6ba068f0d1a1a5470512492cde501891d9991331c66287de901c001c39d000515d9⟩,
⟨521,0xdebedf33a00f907883a016e09904580dc03a011,22,0x7cc8a6f31544f90a67965731aa635c8aa12351f6048dc92186ac087612b880e12492d0259bca03123b⟩,
⟨782,0x1bd7dd5099c116080030816806e01d,50,0xba213d31a2062f8c5c8d2424b234a06af8e110e4e1cb863884040806107020c820924ae6630cc796811e0c5ef8cca0f0e1eb06648cce9224244a1e14924966f280c48eccc8998e33143ef480e197c24ac003873a000a30d8576474700d1⟩,
⟨898,0x6eaf64416008003c41d00e004582000c205c02d00dc03e010,15,0x1b286af8d240e4e1cb83570c710806663ccca0785331c66287de901c⟩,
⟨1082,0x1babd91eb204ce16008003e41e20e80680244116080030817009201f,23,0x349036506ae0e5c3758afd995d3176496491212250f0a4924cc50fbd2038576474712f52cde501891d800a⟩,
⟨1082,0xdd5ec8f5902670b004001f20f1074022c10006102e00dc03e010,16,0xd9a3490396133f1abe10e8201998f0f0a66287de901c1d1c1064cbe1256⟩,
⟨898,0x6f5f4dc26708003e41e20e804582000c205a01b807c03a010,44,0x31d246a8c5f129b23921ff83f90858330c2b581c38618068412e427797c008740e0837506c12496491c9128785249227f034c868417145fecc16186c2bb23a38068830e25ea1064cbe12562cde501891d800a⟩,
⟨1082,0x2670b0040013e09104582000c205c,19,0x357c92c872731783758c6c1235246e489091287852492576474712f52cde501891d800a⟩,
⟨733,0x1bd7d37099c2000f9078822c10006102d00dc03a010,36,0x50c0b7410a820c0000037027884b90c302b5842c081d2a8c3b841c1124b06585fecc0a86ea0d821ab021d041932f84958068986c24ae1a10c1609fc1714501891d8785⟩,
⟨733,0xdebe9b84ce10007c822c10006102d00dc03a010,55,0x4f48b2b995d1a202574c5d98b92c0249647c88d5f0da6384469207270e5c1ab86388403331e665078782dd0dd41b04356043a244848943c29249331c66287de901c1ce827f03420b8a305861b0aec8e8e01a20c3897a841932f84958b3794062476002892b8404⟩,
⟨733,0x6f5f4dc26707c822c10006102d00dc03a010,46,0x68818b91a4857d892c8d321c222574397872e18e2100ccc799941e1e3e44b4096850dbe2fc816e8404244848943c29249331c66287de901c1ce81a105c5186c2bb23a38068830e25ea1064cbe12562cde501891d800a⟩,
⟨898,0x1a6f13386442c00f904582000c205c,34,0x6880d251a50357c70887270e5c4f906eb17442bf64f4ccae98be317662e43c295d91d1c3bf4cc68eef33366650be0198f331859bca03123b1e5a39d0005000e⟩,
⟨733,0x37ae26707c822c10006102d00dc03a010,33,0x6ac0ce6357c6ed8c5424b248bc1c1043a1dde666cbe01994331e3cb4cc602dd25ea10649121225249259bca03123b32f849580070e74001461b074700d1⟩,
⟨1148,0x69bc2c00f1070034419a08003081700aa020,5,0xc6818a81c9cb610d5f⟩,
⟨1208,0x34de16007002000c205c02d0124040011,3,0x1c9c24d0c70⟩,
⟨1208,0x1bd7dd5e9bc4ce10007c822c10006102e016803a011,39,0x3e4469917921a4a1cb0ad115a02b36129cca9195e2bf64f9062a04b819b810802780f0f1dfa35d0be01994331e6634cc607852492003873a000a0d082e28a03123b2ff661b0aec8e8e⟩,
⟨1208,0x37ae26708003e4116080030816806e01d,41,0xc51144c29bc24d0f990e4e62a89f20dd6299e595cc6d18d531ae455091a8fb0246e490c356043924ae12e03c292491f7a4070b378e74001427f05c51406247661b0aec8e8e01a20c3825702dd⟩,
⟨733,0x1bd713383e4116080030816806e01d,51,0x29ccbad0ea709243ac4c6d18d5178037ec91b8aed0d582074244043924ae6630cc799941e163c3c7c8846d1f145a04b4286df2d082fc85f504b805ba1e14924966f33226638cc50fbd203839d000509fc0d082e28a03123b313a5764068830e⟩,
⟨1208,0xdebeeaf6f9a6e078836016e09904580dc03a011,35,0x52a8aa40a72103a4dc8249046d268c1b94c7498c52d065a085f918da31ae48d49cc123724861ab021d878517146644cc7198a1f7a40709ea166f280c48ecc161257⟩,
⟨209,0xdeb899c116080030816806e01d,67,0x3ed09c391c926e65ac8b5b1186268c4e6c95a98c51a206478c7098f3317662e469212591a50357c70887270e5c31bc20e04040806106425c125733183d58cc797be33283bf87ac925105ba0c380689248244848949270785249265dccc8998e33143ef480e197c24ac00389ea166f280c48ec73a000a30d857649268e8e⟩,
⟨733,0x6f5f757a6e13383c41b00a004582000d006102480dc05201d,21,0x1682246a3e2835606820ce42b584ad8858060e492c1960b8a2cde501891d800a302a57640689257⟩,
⟨733,0x37afa6e13383e011608003080dc03a010,37,0x118d31d255208e48fa7317620743ff02dd193a100ccc797be33283c8477f0f5924a2365c9249991331c66287de901c001c39d034c8dec1b42034420c997c24ac10700051257⟩,
⟨782,0x99c1f20d80548280138099048822c0e4070,13,0x18e9231a3bd094d91c91f4e491c9129249331c66287de901c⟩,
⟨1260,0x6f5c11606102d80dc03e01d,5,0x6720d822e28a03123b⟩,
⟨1261,0x6f5f757a6e08083e411608002d80dc05201d,14,0x56b068210b0256c7c506df24961e143420b8a2d0859bca03123b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨733,0x37afa6e133836011608003080dc03a010,27,0x3c302769681246a2074187166f280c48eccc7198a1f7a407073a06992bb237b035604ec01a21064cbe12560838002892b82dd⟩,
⟨733,0x1bd7d37099c11608003080dc03a010,27,0x3758397843a05ba496420e0419244848943c2924932f84958c3606923178636091b86ac09d8034492b800a2cde501891d95d9⟩,
⟨782,0x16007003681b208b04001840b8011,9,0x49a0e4e31046eb07851f7a4070007000a⟩,
⟨733,0xdebe9b84ce08b040018406e01d,37,0x8ef0dd422ac24403770c3a0d0825c84fb268c0c3892182dd318663549cc12370d58495c3c293d4001459bc4fe06841714501891d97fb305861b0aec8e8e1bec1a4827600d1⟩,
⟨782,0x353a1fe08003e41e20be05b81840be05b,11,0x5970b8916011f2234946f30d301c226674cca198f⟩,
⟨209,0x6f5c4ce08b040018406e01d,45,0x12f5245e106462a04a718be1cb0397030e32a465b4caf195b2bf64fc81c10eef1dfa3c3c7ac999b2f806650cc7998d33180b743490df61bd80344747124d2bb21e14924966f280c48eccbe1256001c39d0005186c⟩,
⟨733,0x10e87c41f20f107403681b00c1,4,0x2cea6574ca81951⟩,
⟨898,0x1ac90fc05f02000f9074036018209904001700b603c,11,0x2bfc7c50f911e7a59dcb0e13f527a86674cca0df6⟩,
⟨1261,0xd3789983f81fa07f022c10006102e016c06e01d,39,0x1a60745145b2cf852387c50a2c24a63e44924124b24922e2853c13c6333a379c78798fd088837d877e8e742474495853c99a2331a5df09ea000a2cde501891d8f593328663ccc6000e⟩,
⟨1263,0x69bc3f81f008803fc1fa0f907883a01c208b028007402200e,18,0x166022618a80de0b638cdc2b5c59c81960785249259bca03123b331a6650cc7998c⟩,
⟨510,0x37afa6f10e822c10006102e016c06e01d,55,0x7ec11303b003fc3ba434b8f8a09de080468984ed094e0b74cb092492fc266746f38000013a106491898be088837d89ea0f0f32f81e14bfd832c32d065701c10efd1ce83d64cca000e14f26688cc6998f331848e8bbe00d124ac62743420b8a001459bca03123b⟩,
⟨510,0x1bd7d37822c10006102e016c06e01d,24,0x32b607f81c106841714627491d125614f26688bbe00d12cde501891d8f591dfa6650cc7998c001c663473a000a⟩,
⟨944,0x1ac910e04001f20f1074036017008b,15,0x556cad115b12f34585cb3b961a32b6653cca21247249259bca03123b⟩,
⟨1261,0x1a6f10e87e03800f907403841b00d405c02d814008b030817006e01d,36,0x2df65000b950686177e5d1ca2d8ea82f16521050792551f145e68b2b8f912cee5868b0e1248249649389248b8a14f26688cc6966f280c48eccce9994331e6630c7c9961⟩,
⟨510,0xdebe9bc116080030817006e01d,52,0x1dd21a5cad50f8a2dec59c866e0420083248c4ca91968317c6578cae196009da13c06c88d7403fc4924cbe068417145fec53c199d1f6240709e303b01dfa3c3c73a0f593328003853c99a2331a663ccc6123a2ef8034492b13d4001459bca03123b⟩,
⟨510,0x6f5f4de08b040018406e01d,6,0x6ba068f0d2407f8cc7998c⟩,
⟨1261,0xd6481840ba01d,3,0x35d03478692⟩,
⟨1260,0x1bd7dd5e9b833c10007c83c41d00e106c02e014008b030816c06e01d,24,0x15d0181430e899f0910283c47f84191f2248c492098be0d5811102760df632f849583420b8a280c48ecc161257⟩,
⟨1263,0x1bd7d64ea7411608003080dc03a011,51,0x545040e995108da2ca4375159314245bd84608cdc06ee1080923924913f860b053c034209e035d027618d507603bbcccd8ef12f803cc47878e741eb20038cce999403fc4f1891d12562ef803449ea000a2cde1a105c5140624765fec3c284ed⟩,
⟨1263,0xdebeb2753a08b040018406e01d,28,0x1d503ad0bcd17c81e7a48b020c84ef32f84958bbe00d11eb23c3c7788eef33366650b379406247639d0005000e33443c90be00f31⟩,
⟨1417,0x6f5f593a9c08003e41d00e104c822c0c205c02d00dc028010,21,0xc041d501388bcd0f3d18e448b020184191f7a4070cbe12561e1e665073a19a21e485f007988d74⟩,
⟨722,0x6f5f59208b040018406e01d,88,0x5843aa010c93550a1647402a18bf125424ab0708872518e4314c8ea118b31d86320cb0124632a26518a8a081d133e0dec169046d09101ba850908c1001600001bb8439013a1624277834209e035d027604ed2b8a6354cd103b01dde3c907788f0f1eb26674ccd8f312f8066509259247065848943c292491f7a407000713d41ce827f03420b8a2ff66088c16183d30d829e091d1256278c5df0068966f280c48ec00501fe⟩,
⟨1263,0x37afbab07c83c41d00e7066822c10006503080dc03a011,29,0xeb617861a547c517031dd256a8a83881d08da23fc7c895a32dec49243420b8a3058627491d1256001407f8b3f166f2ef80344a03123b⟩,
⟨1263,0x1bd7da86c8c1f20f1074039011608003080dc03a011,58,0x6298c0123a80db840e917e1dd211b4c64125403fa658092284fb000059dcb2a042002441a341bc0b9f093e336c277978f1d500cb03c2998a1f7a4070cbe13d40d085f84bfd984a247449589e3000a331e0b48b3f166f2ef8034425706ac087227f05c514062476495c0ff199d⟩,
⟨1417,0x1babd3705001f20e807283841b00b805b028013e08b03080f006e011,24,0x2950531c40e846d11fe3e4492098da1f6a6580c7518e42c3439f8bcd1793203849209248b8a2cfc59bca03123b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨162,0x6f5f647a6e07c83c41d00e6072038416c09904581fc0f006101b80c403a011,60,0x18d00b086b68e970432290c52a850b0a26150c9a3000009344dc80510c43295053746f091d405de3ed4276118b31cc6368c64161308885d28bb10f2c2e7254e0bc5124806584924cc7198a1f7a40709ea09fc304460f491d1256278c59f8cce895b2cde267c244081d08da2e28a03123b⟩,
⟨162,0x1bd7d9183e41e20e804582000fe06101b80c403a011,44,0x13a00006ff820e164c144c3de8f281e4e3c90bd080a206581e1400717fb30446290cd104ef0b126674356043913f8495c9e3123a24ac29e0bbe00d130581a109ea000a12b659bc5c514062476267c24401fe⟩,
⟨1263,0xff07c83a01c20d805c028013e08b,10,0xb0d195d2cae635c92292412cfc59bca03123b⟩,
⟨162,0x6f5f6460f907883a011608003080dc03a011,23,0x28847f8f91333a1a10c1604ef0d5810e44fe0b8a24ae07f89e3123a24ac5df006893d4001459bca03123b⟩,
⟨1419,0x33e0f907903c41d00e407083601820a9,10,0xa7c94aa2e9c5340cae98e92f08635cc6b167e⟩,
⟨1428,0x6eac3f013608003e41d00d805b027012008b03080f806e032,15,0x83800007bb0a2606dc79f96772e9c0cb0b37925613f82e28a03123b⟩,
⟨1527,0x364419e07c83a01ce0e104f826412c08b,15,0x51e8b9492a1270a4df8912998e33143ef480e13c62cfc59bca03123b⟩,
⟨1260,0x6f5f7560f907883a011608003080dc03a011,69,0xcaf1a64108039284f00d1e35a452185130a8617dc638849a18a647508c59783323c63b0c64195b32c01650276058b103a267c2368488141e23fc7c885890f0a492434c86842ff66088c16186c14f0663c169167e095c13bc356043913f82e2892b81fe278c48e892b177c01a24f50005166f280c48ecbdf00a2331c66287de901c⟩,
⟨1539,0x6c8b5901f00bf052022010007883a01c208b04001fc0ca06102480f807602700e8044010007,18,0x77715a215b4336c6388dc806f00b08113021904061e14924998e33143ef480e049a⟩,
⟨1651,0x6f5c3e00f907883a015208b04001fc0ca06101b807402c011,52,0x40061c03a80dc0000180c62987b705de4f30a54118b31d86320cb0174e0fce3cfc2858513133e122050788ff065849247de901c27a827f03420b8a2fc26088c16183d314829e091d1256278c00280ff198f05a459f8b37977c01a2501891d80a2⟩,
⟨1655,0xdeb819409202400e8044010005,4,0x40061c03a80dc⟩,
⟨1665,0x6f5c1f20f107402a411608003f01940c203e01b807402c011,68,0x1f0659c83410cdb18e20de016102260432080c00006770934314c3db82ef279852a08c5996831d86320cae19602e9c1f9c79f850b0a26267c24406ea06581e14924999a33226638cc50fbd20381a10bf09822305860f453c198f05a459f827786ac087227f05c5125703fc4f1891d12562ef803449ea000a2cde501891d80a2⟩,
⟨1419,0x1bd707c83c41d00e4054822c10006101b807402c011,43,0x56aca7c0e8529ba4ab0a420b380d0219cca83858b244a49249ea0fb1247449589e3000a2cfc59bcbbe00d10d5810e44fe0b8a280c48ec92b81fe2f7c0288bc60ea733226684cc904ec331c66287de901c⟩,
⟨1419,0xdeb83e41e20e8072022c10006101b807402c011,29,0x43f11563ab036f07ac05ec1124236881d0b163a9c19607851714501891d999132f84958c0a982c03fc6684cc904ec331c66287de901c⟩,
⟨1651,0x13609402d811606701b80a402c011,11,0x1ec028a828f05960bd8236832c13f82e28a03123b⟩,
⟨1419,0x6f5c1f20f1074022c10006101b807402c011,40,0x2950531c40e86731f6a63a8c720e7e1d465e68bc98eb80b164920924999127a86054c110a78278c5df0068966f00141ab021c89fc1714501891d925703fc6684cc904ec331c66287de901c⟩,
⟨1651,0x359011c07c83c41d00e5070827c132096045818403a011,33,0x42f19b410807428e8a09f64a849a318da31906580c8d99072c3439f8bcd1793244a4938cc50fbd20384f503420b8a247449589bf167e278c59bca03123b⟩,
⟨162,0x37ae0f907883a011608003080dc03a011,36,0x26f258689a3195d318a635c2fb978c0ce6150c2c584ec01441ab021c998e33143ef480e13d413f82e28bfd923a24ac4f18005125703fc0b48b3f166f2ef80344a03123b⟩,
⟨162,0x1bd707c83c41d008b040018406e01d,27,0x5e80ad5974e32a66574bc198bd317662e4bcd17ba246248b09a1041901444924cbe123a24ac0028b3f166f2ef80344a03123b⟩,
⟨1260,0x3757ac80be03e41ea0e4070832012208b04001940c201d,29,0xcc92d1e6464c8298ba24b24cf07748cdb17861a545cf8f8a2e745f2079e9224244a49389248b8a33143ef480e13c62cde501891d800a⟩,
⟨1419,0x3757b4ed6405f01f20e8072038419009104582000c201d,34,0x5cf967b19b64c8499e0e8424b265a0ca298be32b86580b0d04ec1d4e491c912122524922e28cc8998e33143ef480e13d4247449589e3000a2cfc59bca03123b⟩,
⟨1419,0x1bd707c83a011608003080dc03a010,56,0xd584a84106054300003a14132014e059e49643ff18da317c6580b0d0ea32f343ae02c58403080810641961224244a4924cc8997c27a86054c4e8a78247449589e3125703fc663c169167e2cde5df0068940624763c3078597be1e1e028873a000a331c66287de901c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨162,0xdeb83e41d008b040018406e01d,77,0x60515d0187463882c20432000033b87b7295212683f38c530a1647501778543231617dcc7618da3190656ccb00594103a267c2368488141e23fc7538ef61f22162427786ac087212b82c58f2f2f7c3c2c7878f0c01440cb09249991331c66287de901c27a839d04fe06990d082e28c11182c307a29e091d1256278c002892b81fe331e0b48b3f166f2ef80344a03123b⟩,
⟨1417,0x1ac707c83a4152070,4,0x1e1e3cbcaa30ef4⟩,
⟨1260,0x1bd707c83c01c808b040018406e01d,57,0x133c19b6496409118be0000658010a961f05405e782760ea71dec4890912924933224f504fe17fb313a48e89e3167e2cde5df00688f06083265f092b0404059e100c17b0b8a280c48ecc0a8ee1331e0b4840e8589014407f81960f0b1e5e3c3c73a000a331c66287de901c⟩,
⟨1260,0xdeb83e41e008b040018406e01d,60,0x31b44904cb00f912c3e1ab052a8f3f041800003dd8264029c1f2c751979a1d7013b0785999127a827f0c110a78247449589e312572cfc5df00688f06059e256cb37899f15ac2160183840305ec2e28a03123b331e0b48770832c302a20742c480a2331c66287de901c1ce8002892581fe⟩,
⟨162,0x6f5c1f208b040018406e01d,36,0x1ea06574bc198bb317248c4bce979509d8106417b081d0b123b84051167e06582e28cc7198a1f7a4070cbe000e27a859bc73a181524745df006894062476495800501fe⟩,
⟨1260,0x37afb7cd916b234dc0f107483901c208b03080dc05201d,51,0x31c415f04c01a48061c06e12b60000267cc8f021515ac62e4150085812b648c49a102cf060e106462982f62f385adcb6e8ee124960cb0912924e0f0a65dcb37997c24ac27f05c5140624766054c1e998f1d4e5e34cc8998e33143ef480e19a1⟩,
⟨1260,0x1bd7072024411608003080dc05201d,61,0xd69098028240b600dc1f22267c000179f1ddc22ac10a95ab107a256c14382a032a60c2816798bd080648c49a104ae06581e1492489fc0d082e28c0a98a4331e3d60b3e966f2f1a1eb075399a109d83d58bdf0efe1ce80028cc8998e33143ef480e0f590144003816901fe2ef80344a03123b⟩,
⟨1260,0xdeb839011608003080dc05201d,32,0x115610fc36f0eac089211b417b041909d81eb019607851714501891d997c24ac6054c1601fe1d4e6644cd08f562f7c3d64051000e331c66287de901c⟩,
⟨1419,0x1bd704582000ca06101b80c003a011,39,0x3e284699654087e1eb492288c11f22284847f86ea248e1e149ea068430583d60b3e8efe014439d0005000e33226638cc50fbd203859bcbbe00d10d5810e44fe0b8a280c48ec92b81fe⟩,
⟨1428,0xff07883b01d00e7070828013e08b,10,0xca915b131b05e7c92092492cfa59bca03123b⟩,
⟨1665,0x1a9cd36866029013606c02e016c0a90500264128068030811007c03801b80c8022007,10,0x15e049a0432314c28591d405de150c8bf1346⟩,
⟨1428,0xdebeeaf5900f1073838416c0a904f826411606d032818407c03b01b809003a011,46,0x1d78d32043608046920c531ddc5c24b638d5f2b6256a8ca918c60d023e442ca000001b813ec2680eac1d623050774832c249266287de901c27a827f05c51822307a614091d1256278c663cb3e966f280c48ecaa0899f⟩,
⟨1665,0x1bab11085f01e20e1066832018808b04001d00d804c,12,0x178638287c50cc819866464912124e1714501891d96f6⟩,
⟨1665,0xdeb83901160800340184092037012007402a011,69,0x50b0c06150c7c8934624826540c6218d60d02336c6008c180f4a13ec27c13d42fc26088c1e989d314848e892b13c62cfa55044cf85940910256c2c5966f0d5810e44fe0b8a24ae207427601fe2f1a3bf873a0f5805a429e0bbe00d1280c48ec0050ca3000019dc1660ea7332266847ab17be1eb20288007198e33143ef480e032c⟩,
⟨1665,0x6f5c1c808b04001a00c204901b809003a011,33,0x2c018e2305426004d00d020b3024d032c0f0a27f0c1e895b2cde2e28a03123b133e12202c58ea7332266847ab17be1eb20288007198e33143ef480e01fe⟩,
⟨1670,0x37afbabd916b201e20e8070834011606503080f80760370120074028011,27,0x5bf86628db41f1435a46c68eb619b61300268042024481e14924998e33143ef480e09fc0d082e28bfd967d2cde501891d899f⟩,
⟨1665,0x37ae0e404582000d006101b809003a011,55,0x64408dc98c6183045f83d284fb09f01a188ea16c718a61a049ea123a24ac4f18cc795410b2812204ad858b2cde1ab021c89fc1714495c40e84ec03fc5e3475399a11eac5ef87ac8efe1ce83d600511991331c66287de901c001c0b4853c177c01a2501891d800a⟩,
⟨1670,0x8003c41ce0e106c03241700b00548280132094,10,0xa7c15ab27986548c7518c622fc4750b639541⟩,
⟨1688,0xdd5eb2033214e07883a01ce0e1068028013e08b0308124022007,23,0xebc10d82011a643490b880eee1f2256ac920995231aa6318c61924933143ef480e167d2cde501891d849a⟩,
⟨894,0x37ae0e404b822c10006101b809003a011,79,0x56607c50d6d1608336c635837e06f00b0811302190406142c9cc85430f0a1a10bf09822307a6274ccb9541133e16504ad86ac0872495c7ac0a7809e0000006e049a0598314c34304fb09a03ab834089fc171412202c58ea7103a13b00ff178d33423d58bdf0f592cfa3bf80510e74001c6644cc7198a278c48e892b177c01a24f50b37940624760028924998f05a43ef480e032c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨894,0x1bd7072022c10006101b809003a011,59,0x4a8474298d50d30630c9a3037e18a61a1800000dc09f6134075706810658489492493d430a048e892b13c6331e0b487ac167d2cde5df00689541103a13b077f0e7400145e34356043913f82e28a03123b24ae12202c58ea7332266847ab17be1eb20288007198e33143ef480e01fe⟩,
⟨1428,0x8003c81e20e706c03401920b805802a4148099,8,0x2b565ae0ca891b231d246808ea1541⟩,
⟨894,0xdeb839011608003080dc03a011,56,0x18e20b00166049a18a61650b7b0cdb098010803d987b40f6e13c41bf099f0910256c2c5832c0f0a49249ea068417145fecc1e923a24ac663c169167d1dfc39d0005166f2ef80344a03123b1d4e5e34cc899a11eac5ef87ac80a2001c6638cc50fbd2038207427601fe⟩,
⟨894,0x6f5c1c808b040018406e01d,38,0xc7492f325363e9c20c837e2a822074276178d248e4894924997c0d3248e892b13c62ef80344b379406247607f877f0e7400146644cd08f562f7c3d64051000e331c66287de901c⟩,
⟨1260,0x3a01c20a904e026412208b,14,0xc7492f325363e9c80e1247244a492491d1256278c59bca03123b⟩,
⟨1419,0x6eaf69dac8d3706a42fc17c0a003c41d00e5070827c11608003080f006e011,35,0x592092816542e123e286920aeb1634122052a8a0f11fe3e44920995132d06354c7498e831ce49245c513c6001459f4b37940624763a8c75c1991331c66287de901c⟩,
⟨1419,0x6f5c15208b040018406e01d,70,0x3dd899f14aa283c4558f91047609d8920849a31b2314cc7291d405de3ed43f391a02954162c3560439083213b0a63954724904924cbe125627a827f034c868417145f84c11182c313a629053c13c62ef80344b3794062476495c0ff198f05a43d6077f0e7400145e4c7518eb806fc6644cd08f562f7c3d64051000e331c66287de901c⟩,
⟨1428,0x1a6e0a004a011608003380dc052011,15,0x1ea8455828f0dbc0b2c224846d06581e14cbe125613f82e28a03123b⟩,
⟨162,0x37ae08b040018406e01d,68,0x1f224aa052a86ac26fa1eec10605430f606314c6a800012b6099014318bb317462e40a7087906140b3c9188403083216503e5881d0b163a8c75c037e33423d58bdf0efe1eb23d60051198f05a4495c0ff13c614f05df0068982c30446054196122533226638cc50fbd203865f092b000e27a859bc73a000a13f82e28a03123b⟩,
⟨209,0x1bd6133828013e09104582000d0061024811803a008,35,0x60e416198681abe10e892c8695317837587c498d82470490891b9224244a4924ccd0f062d023c3873a000a2cde501891d8f58334c6644cc7198a1f7a407000715d9⟩,
⟨510,0xdeb03d01e20e60700364150099045820006e03100f8074020007,52,0x270e47487da115f31cc62c8c7c18be2b9c3d4c4ae96011f2008486eb1248248e48943c29249171466689ea06992d0259bc7ac1991331c66287de901c001c1064cbe12560838495caec924d2ef8501891d8ad610b02074925998c331e6650cce99a6⟩,
⟨530,0x15008b040019c0c2037018809403a010,73,0x2132ff83490bfa933f0972496434a98be1f126580a47161a03fc186035600d1043a000009884f1244848943c2924933344f50342041c24ae0b3c196087908063b28926977c24585e687538eab33426648b408f0e083265f092b0f061eb06644cc7198a1f7a40700070e740014256cb378b8a280c48ec56b0858103a492ccc6198f33286674cd300a2⟩,
⟨722,0x8003c41d00e5066828012208b,9,0x1953317a56a892c9701267a48909129249⟩,
⟨289,0x191054022c10006703080dc03a010,59,0x9081fe0cda1b0436a0dd60d585800b0d123732ba6354c5d98b906584f504fe0b8a2f7c3b28aec977c24585e6862d8cdb05a43a9c75599a13324107092b998c083265f092b16812cde501891d8f061eb000387870e7400146644cc7198a08063ef480e198f33286674cd300a2⟩,
⟨209,0x140054022c10006703080dc03a010,64,0x30220a5cc3402120e581ba836686c10d58034460e8d24267e4964090868d18b6336c169177c24585e687538eab244848943c2924913f81a105c50f062d023c3873a166f280c48ec7ac000e083265f092b041c0014495c167832c10f2100c40e998c331e6650cce99a1332466980511991331c66287de901c⟩,
⟨289,0xd6403c41a209104581a00ca06102480dc05201d,24,0x3076604c15e02a004360854000003d1802349066d933f267a357ccc50fbd203827f05c5140624760b3c19607ac⟩,
⟨289,0x369dac807c83c81e20e804c822c0cc06101b80a403a010,41,0x124d2ef84bf491d16572e9c5894bd015ab32a66408cae98bd317662e492c81211d463af0912122524924f50b40966f280c48ec20c997c24ac107092b998c10f2100ccc79991331c66287de901c⟩,
⟨209,0x2a011608003080dc03a010,32,0x4240a5c1851811305003440908879059e100c1960f0e1e0c3d60cc8800e1ce80028bdf19a133246638cc50fbd20382074cc6198f33286674cd300a2⟩,
⟨289,0x2a0116080030812406e01d,35,0x284837508c108ce09d443c849a248e1e14cc8997c24ac27f034219a133246638cc50fbd203812b82368b8a280c48ec16580d106582074cc6198f33286674cd300a2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨510,0xda76b201f20f107403601920b804581c80c806101c00a403a011,34,0x21004f12fec0a34bee023106f0127c66d959b32a46578b0d179a1d4e1e149249991331c66287de901c32f8495834216812cde12b82368b8a280c48ec165832c⟩,
⟨530,0x34dc08b040019409e04d01b80a403a011,18,0x50906ea118260a811917df04860de0923878513f81a102368b8a280c48ec165832c⟩,
⟨530,0x3d015008b040018406e01d,58,0x34398271f1223fcb818ee91f205664bcf96c22b44336c1090d242b386548caf174d24926668342168108da3aacbc68eb803fc4f90629812101a22074cc6198f332866747830f0e1ce83d600070f3013f82e289ea000a2cde501891d999133426648cd300a2331c66287de901c⟩,
⟨629,0x19d00a004001f20e806c02f013208b04000f006e030,14,0xa420b381f621ba8482101c0f0a49249ea166f13f82e28a03123b⟩,
⟨209,0x15008b040018406e01d,52,0x5443ab0c088bc23050609c13a86951f125f20b2b82121d5607f89f20c5302420b2c23680d1103a0cb0ccd13d413f81a105c50f301e0c6684cc916811e1c39d0005166f280c48ec7ac1991331c66287de901c001c495ccc6198f33286674cd300a2⟩,
⟨289,0x35902090f804001e20e7064822c10007d03901940c201d,16,0x2d84569c66d8ee9173c2f0834a92491714501891d998a1f7a40707559898⟩,
⟨530,0xda703f41f20f207883a01ce0d806482a413208b,19,0x5764bbe11ab2d8e63b08d793e52cee4924cc8998e33143ef480e16812cde501891d91d4⟩,
⟨289,0x1b00c904582000ca06101b80c003a011,50,0x91c86ac33681b0437517dc304e04847c4821232a2635c8d891d4094c1e14924999a13f81a105c50f301e0c5ef8b408f0e1ce80028b37940624763d6000712573318663ccca199d01a25e3475c199133426648cd300a2331c66287de901c⟩,
⟨894,0x1f809c048022c0c205002480dc06001f,15,0x1bb835d86c10f0a6668cc8998e33143ef480e125613f82e28a03123b⟩,
⟨894,0x6f581f20d8054826412008b03e81940c205002480dc06001d,44,0x304e23fc3438f901d6413bca83977c2bb248e092186ac06fc3e3c924999a27a81a643420b8a1e603c18b408f0e1ce859bca03123b24ae6630cc79994333a3aacbc68eb833226684cc919a6331c66287de901c⟩,
⟨289,0xd804582000ca06101b80c003a011,62,0x285899f142448e01018202001e230400006ac046608ec13b00c20d765f78c0e1829304c09d4b2a0f8906fc0b3024d0c530242491c1960785333465f092b09fc0d321a105c50f301e0c5a047870e74001459bca03123b1eb06644cc7198a1f7a407000712573318663ccca199d334c028806884ae⟩,
⟨289,0x4582000ca06101b80c003a011,44,0xcda1b04356123629de57f824d124d2bb2314cbbe13e424743758090978d1d7049584fe0b8a33426648b408f0e1ce80028b37940624763d60cc8998e33143ef480e000e24ae6630cc79994333a669805100d1⟩,
⟨629,0x12008b04001840a004901b80c003e01d,13,0x182a2fbe1ba835d86c10f0a49584fe06990d082e28a03123b⟩,
⟨15,0x8b040018409203e01b80c003a011,68,0x1a2c3e40b790a551a48336c285099f04020de01018202001e00001160233047609d806117de303860a4c1306ea244a49383c29249333465f092b09fc0d321a105c50f301e0c5a047870e74001459bca03123b1eb00038751812133226684cc9198e33143ef480e02cc06581ab013a849a095c495ccc6198f33286674cd300a2⟩,
⟨894,0x10007f83c41d80e806782f813e08b,10,0xc6d1954255856c4a3b1712247648949249243⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<102 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x82010001f803e007a00f001d803a007200e001b8036006a00d001980320cee00c4018002f005c00b4016002b005400a40140027004c0094012002300440084010001f003c007400e001b0034006400c0017002c005400a001300240044008000d0018002c0048008000e00180028004000600080008000 else (if page<2 then 0x102020003f807e00fa01f003d807a00f201e003b807600ea01d0039807200e201c0037806e00da01b0035806a00d201a0033806600ca0190031806200c2018002f805e00ba017002d805a00b2016002b805600aa0150029805200a20140027804e009a0130025804a009201200238046008a01100218042 else 0x184030406000bf017c02f405e00bb017402e405c00b7016c02d405a00b3016402c405800af015c02b405600ab015402a405400a7014c029405200a30142028004f809e013a027004d809a0132026004b8096012a0250049809201220240047808e011a0230045808a011202200438086010a02100418082)) else (if page<4 then 0x2060408080810001fe03f807e80fc01f603e807c80f801ee03d807a80f401e603c807880f001de03b807680ec01d603a807480e801ce039807280e401c6038807080e001be037806e80dc01b6036806c80d801ae035806a80d401a6034806800cf019c033406600cb0194032406400c7018c031406200c3 else (if page<5 then 0x288050c0a10141028004fc09f013d027804ec09d0139027004dc09b0135026804cc0990131026004bc097012d025804ac09501290250049c09301250248048c0910120023e047808e811c0236046808c8118022e045808a8114022604480888110021e0438086810c021604280848108020e04180828104 else 0x308060c0c10181030005fc0bf017d02f805ec0bd017902f005dc0bb017502e805cc0b9017102e005bc0b7016d02d805ac0b5016902d0059c0b3016502c8058c0b1016102c0057c0af015d02b8056c0ad015902b0055c0ab015502a8054c0a9015102a0053c0a7014d0298052c0a501490290051c0a30145))) else (if page<9 then (if page<7 then 0x388070c0e101c1038006fc0df01bd037806ec0dd01b9037006dc0db01b5036806cc0d901b1036006bc0d701ad035806ac0d501a90350069c0d301a50348068c0d101a10340067c0cf019d0338066c0cd01990330065c0cb01950328064c0c901910320063c0c7018d0318062c0c501890310061c0c30185 else (if page<8 then 0x408080c1010201040007fc0fe81fc03f607e80fc81f803ee07d80fa81f403e6180c0f901f103e007bc0f701ed03d807ac0f501e903d0079c0f301e503c8078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d103a0073c0e701cd0398072c0e501c90390071c0e301c5 else 0x488090c1210241048008fc11f023d047808ec11d04fc047266ac11c0237046c08d411a0233046408c4118022f045c08b4116022b045408a41140227044c0894112022304440884110021f043c087410e021b0434086410c0217042c085410a021304220840107820e041a0830105820a0410081c1030205)) else (if page<10 then 0x5100a1c143028505080a0c1410281050009fc13f027d04f809e813c827804ee09d813a027304e409c4138026e04da09b0135826a04d0099c133026504c8098c131026104c0097c12f025d04b8096c12d025904b0095c12b025504a8094c129025104a0093c127024d0498092c12502490490091c1230245 else (if page<11 then 0x5900b1c16302c505880b0c16102c105800afc15f02bd05780aec15d02b905700adc15b02b505680acc15902b105600abc15702ad05580aac15502a905500a9c15302a505480a8c15102a105400a7c14f029d05380a6c14d029905300a5c14b029505280a4c149029105200a3c147028d05180a2c1450289 else 0x6100c1c183030506080c0c181030106000bfc17f02fd05f80bec17d0e3505f20be017b82f605ea0bd017982f205e20bc024982ef05dc0bb417602eb05d40ba417402e705cc0b9417202e205c20b8016f82de335a0b7016d82da05b20b6016b82d605aa0b5016982d105a00b3c16702cd05980b2c16502c9)))) else (if page<18 then (if page<15 then (if page<13 then 0x6920d201a38346068a0d101a1834206820d0019f833e067a0cf019d833a06720ce019b8336066a0cd0199833206620cc0197832e065a0cb0195832a06520ca01938326064a0c90191832206420c8018f831e063a0c7018d831a06320c6018b8316062a0c50189831206220c40187830d06180c2c1850309 else (if page<14 then 0x7180e2c1c5038907100e1c1c3038507080e0c1c0838006fe0df41be037b06f40de41bc037706ec0dd41ba037306e40dc41b8036f06dc0db41b6036b06d40da41b4036706cc0d941b2036306c40d841b0035f06bc0d741ae035b06b40d601ab835606aa0d501a9835206a20d401a7834e069a0d301a5834a else 0x79a0f301e583ca07920f201e383c6078a0f101e183c207820f001df83be077a0ef01dd83ba07720ee01db83b6076a0ed01d983b207620ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d)) else (if page<16 then 0x81c1034206040b081410242040407080c101420204030804100420003ff07fc0ff41fe03fb07f40fe41fc03f707ec0fd41fa03f307e40fc01f783ee07da0fb01f583ea07d20fa01f383e607ca0f901f183e207c20f801ef83de07ba0f701ed83da07b20f601eb83d607aa0f501e983d207a20f401e783ce else (if page<17 then 0x88e111822286730886110810484b82ffe048400781fe088010fc21f043d334e10f021d8439335410e021b918e086c10d421a0433086410c4218042e085a10ac21504290850109c21304250846108821099b00b6e1080331841e083a107020d841a083210602388417082c105420a041308241044208040f else 0x91412242440487090c1214242048309041204240047f08fc11f423d847a08f211e023b847608ea11d0239847208e011bc237046d08d811ac235046908d01198232846408c61188230846008be117822e845c08b6116822c845808ae115822a845408a611482288450089e1138226844c089611282248448))) else (if page<21 then (if page<19 then 0x998132c26504c90990131c26304c50988130c26104c1098012fc25f04bd097812ec25d04b9096e12d825a84b4096612c825884b0095e12b825684ac095612a825484a8094e129425204a309441284250049f093c127424e049b0934126424c0497335e125824a849409241244248048f091c1234246048b else (if page<20 then 0xa1e1438286850c0a16142828485080a0e141828285040a061408280850009fe66a427f04fd09f613e827c84f809ee13d827a84f409e613c827884f009dc13ac27504e909d0139c27304e509c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d509a8134c26904d109a0133c26704cd else 0xa9c15342a6054b0a9415242a405470a8c15142a205430a8415042a0053f0a7c14f429e053b0a7414e429c05370a6c14d429a05330a6414c4298052f0a5c14b4296052b0a5414a429405270a4c149429205230a441484290051f0a3c147428e051b0a34146428c19b10a2e145828a85140a2614482888510)) else (if page<23 then (if page<22 then 0xb1c16342c6026f0b1416202c383f10b0c16142c205830b0416042c0057f0afc15f42be057b0af415e42bc05770aec15d42ba05730ae415c42b8056f0adc15b42b6056b0ad415a42b405670acc15942b205630ac415842b0055f0abc15742ae055b0ab415642ac05570aac15542aa05530aa415442a8054f else 0xba217402e785ce0b9a17302e585ca0b9217202e385c60b8a17102e185c20b8217002df85be0b7a16f02dd85ba0b7216e02db05b50b6816cc2d905b10b6016bc2d705ad0b5816ac2d505a90b50169c2d305a50b48168c2d105a10b40167c2cf059d0b38166c2cd05990b30165c2cb05930b2416442c8058f) else (if page<24 then 0xc28184c30906110c20183c307060d0c18182c30506090c10181c30306050c08180830086000bfe17f82fe85fc0bf617e82fc85f80bea17d02f985f20be20d642f805ef0bdc17b42f605eb0bd417a42f405e70bcc17942f205e30bc417842f005df0bbc17742ed85da0bb217602eb85d60baa17502e985d2 else 0xca8194c32906510ca0193c327064d0c98192c32506490c90191c32306450c88190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b06350c6818cc31906310c6018bc317062d0c5818ac31506290c50189c31306250c48188c31106210c40187c30f061d0c38186c30d06190c30185c30b0615))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then 0xd281a4c34906910d201a3c347068d0d181a2c34486880d0e1a1434206830d04028806882690d0019fc33f067d0cf819ec33d06790cf019d833a86740ce419c4338066f0cdc09d4336066b0cd419a433406670ccc1994332042c0cc41984330065f0cbc09ec345065d0cb8196c32d06590cb0195c32b0655 else (if page<27 then 0xda81b4c36906d10da01b3c36706cd0d981b2c36486c80d8e1b1836286c40d861b0836086c00d7e1af835e86bc0d761ae835c86b80d6e1ad835a86b40d661ac835886b00d5e1ab835686ac0d561aa835486a80d4e1a9835286a40d461a8835086a00d3e1a78220869d0d381a6c34d06990d2e13b434b0695 else 0xe281c4c38907110e201c3c387070d0e181c2c38507090e101c1c38307050e081c0c38107010e001bfc37f06fd0df81bec37d06f90df01bdc37b06f50de81bcc37906f10de01bbc37706ed0dd81bac37506e90dd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d5)) else (if page<29 then 0xea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd839a87340e661cc839887300e5e1cb8396847c0e581cac39507290e501c9c39307250e481c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b0715 else (if page<30 then 0xf261e483c887900f1e1e383c6878c0f161e283c487880f0e1e183c287840f061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b287640ec61d883b087600ebe1d783ae875c0eb61d683ac87580eae1d583aa8754 else 0xfaa1f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c20f821f003df87be0f7a1ef03dd87ba0f721ee03db87b60f6a1ed03d907b10f601ebc3d707ac0f561ea83d487a80f4e1e983d287a40f461e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e583ca8794))) else (if page<34 then (if page<32 then 0x102a2050409881210222040407880e101a2030405880a101220204038806100a20104018802100220003ff87fe0ffa1ff03fd87fa0ff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee0fda1fb03f587ea0fd21fa03f387e60fca1f903f187e20fc21f803ef87de0fba1f703ed87da0fb21f603eb87d6 else (if page<33 then 0x10aa2150429885210a22140427884e109a2130425884a109221204238846108a211042188421082210041f883e107a20f041d883a107220e041b8836106a20d04198832106220c0417882e105a20b0415882a105220a04138826104a209041188221042208040f881e103a207040d881a1032206040b8816 else 0x112a2250449889211222240447888e111a2230445888a111222204438886110a221044188821102220043f887e10fa21f043d887a10f221e043b887610ea21d0439887210e221c0437886e10da21b0435886a10d221a0433886610ca2190431886210c2218042f885e10ba217042d885a10b2216042b8856)) else (if page<36 then (if page<35 then 0x11aa235046988d211a2234046788ce119a233046588ca1192232046388c6118a231046188c21182230045f88be117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a21142228044f889e113a227044d889a1132226044b8896 else 0x1230245c48b09151228244c48909111220243c487090d1218242c4840907120c241448209031204240448008fe11fa23f047d88fa11f223e047b88f611ea23d047988f211e223c047788ee11da23b047588ea11d223a047388e611ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d6) else (if page<37 then 0x12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094b129425244a40947128c25144a20943128425044a0093e127a24f049d893a127224e049b8936126a24d04998932126224c0497892e125a24b0495892a125224a04938926124a249049189211240247c48f091d1238246c48d0919 else 0x133626684cc8998132e26584ca8994132626484c88990131e26384c6898c131626284c48988130e26184c28984130626084c0097f12fc25f44be097b12f425e44bc097712ec25d44ba097312e425c44b8096f12dc25b44b6096b12d425a44b4096712cc25944b2096312c425844b0095f12bc25744ae095b)))) else (if page<44 then (if page<41 then (if page<39 then 0x13b627684ec89d813ae27584ea89d413a627484e889d0139e27384e689cc139627284e489c8138e27184e289c4138627084e089c0137e26f84de89bc137626e84dc89b8136e26d84da89b4136626c84d889b0135e26b84d689ac135626a84d489a8134e26984d289a4134626884d089a0133e26784ce899c else (if page<40 then 0x1434286450c0a17142c285450a0a13142428445080a0f141c28345060a0b14142824504041f140e28185028a04140628085008a0013fe27f84fe89fc13f627e84fc89f813ee27d84fa89f413e627c84f889f013de27b84f689ec13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc else 0x14b4296452c0a5714ac295452a0a5314a40b8c5288a50149e29385268a4c149629285240a47148c29145220a43148429045200a3f147c28f451e0a3b147428e451c0a37146c28d451a0a33146428c45180a2f145c28b45160a2b145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b)) else (if page<42 then 0x153c2a7454e0a9b15342a6454c0a97152c2a5454a0a9315242a445480a8f151c2a345460a8b15142a245440a87150c2a105418a8215022a0053f8a7e14fa29f053d8a7a14f229e053b8a7614ea29d05398a7214e229c05378a6e14da29b05358a6a14d229a05338a6414c629845300a5f14bc297452e0a5b else (if page<43 then 0x15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658aca15922b205638ac6158a2b105618ac215822b0055f8abe157a2af055d8aba15722ae055b8ab6156a2ad05598ab215622ac05578aae155a2ab05558aaa15522aa05538aa616622a945520aa315442a845500a9f else 0x163a2c7058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0e161a2c305858b0a16122c205838b06160a2c105818b0216022c001c10aff15fc2bf457e0afb15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade))) else (if page<47 then (if page<45 then 0x16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b16942d245a40b47168c2d145a20b4316842d045a00b3f167c2cf459e0b3b16742ce459c0b37166c2cd459a0b3316642cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b2216422c8058f8b1e else (if page<46 then 0x173c2e745ce0b9b17342e645cc0b97172c2e545ca0b9317242e445c80b8f171c2e345c60b8b17142e245c40b87170c2e145c20b8317042e045c00b7f16fc2df45be0b7b16f42de45bc0b7716ec2dd45ba0b7316e42dc45b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f else 0x17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ef45de0bbb17742ee45dc0bb7176c2ed45da0bb317642ec45d80baf175c2eb45d60bab17542ea45d40ba7174c2e945d20ba317442e845d00b9f)) else (if page<49 then (if page<48 then 0x183c307460e0c1b1834306460c0c17182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf else 0x18bc317462e0c5b18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346260c4b189431246240c47188c31146220c43188431046200c3f187c30f461e0c3b187430e461c0c37186c30d461a0c33186430c46180c2f185c30b46160c2b185430a46140c27184c30946120c23184430846100c1f) else (if page<50 then 0x193e327464e0c9b1934326464c0c97192c325464a0c93192432446480c8f191c32346460c8b191432246440c87190c32146420c83190432046400c7f18fc31f463e0c7b18f431e463c0c7718ec31d463a0c7318e431c46380c6f18dc31b46360c6b18d431a46340c6718cc31946320c6318c431846300c5f else 0x19c2338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd219a233406678cce199a33306658cca199233206638cc6198a33102178cc3198432fc65f0cbd197832ec65d0cb9197032dc65b0cb5196832cc6590cb1196032b86568cac195632a86548ca8194e32986528ca4194632886508ca0)))))) else (if page<76 then (if page<63 then (if page<57 then (if page<54 then (if page<52 then 0x1a4634886908d201a3e347868e8d1c1a36346868c8d181a2e345868a8d141a2634406878d0e1a1a34306858d0a1a1234206838d061a0a34106818d021a02340067f8cfe19fa33f067d8cfa19f233e067b8cf619ea33d06798cf219e233c06778cee19da33b06758cea19d233a06738ce619ca33906718ce2 else (if page<53 then 0x1ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c1a5634a86948d281a4e34986928d24 else 0x1b4636886d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d64)) else (if page<55 then 0x61c37986f28de41bc637846f00ddf1bbc37746ee0dda1bb237606eb8dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36ec6dd0db91b7036dc6da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da4 else (if page<56 then 0x1c4e38987128e241c4638887108e201c3e387870e8e1c1c36386870c8e181c2e385870a8e141c2638487088e101c1e38387068e0c1c1638287048e081c0e38187028e041c0638087008e001bfe37f86fe8dfc1bf637e86fc8df81bee37d86fa8df41be637c86f88df01bde37b86f68dec1bd637a86f48de8 else 0x1ccc39947320e631cc439847300e5f1cbc397472e0e5b1cb4396472c0e571cac395472a0e531ca439447280e4f1c9c39347260e4b1c9439247240e471c8c39147220e431c8439047200e3f1c7c38f471e0e3b1c7438e471c0e371c6c39e08ed0e341c6638c87188e301c5e38b87168e2c1c5638a87148e28))) else (if page<60 then (if page<58 then 0x1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e961d2a3a507498e921d223a407478e8e1d1a3a307458e8a1d123a207438e861d0a3a107418e821d023a0073f8e7c1cf6002873d0e791cec39d473a0e731ce439c47380e6f1cdc39b47360e6b1cd439a47340e67 else (if page<59 then 0x1dd03b9c7730ee51dc83b8c7710c9e1dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed61daa3b507698ed21da23b407678ece1d9a3b307658eca1d923b207638ec61d8a3b107618ec21d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa else 0x1e503c9c7930f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f191e303c5c78b0f151e283c4c7890f111e203c3c7870f0d1e183c2c7850f091e103c1c7830f051e0816247818f021e023c0077f8efe1dfa3bf077d8efa1df23be077b8ef61dea3bcc7790ef11de03bbc7770eed1dd83bac7750ee9)) else (if page<61 then 0x1ed43da47b40f671ecc3d907b18f621ec23d800070f5e1eba3d707ad8f5a1eb23d607ab8f561eaa3d507a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f411e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f351e683ccc7990f311e603cbc7970f2d1e583cac7950f29 else (if page<62 then 0x1f563ea87d48fa81f4e3e987d28fa41f463e847d00f9f1f3c3e747ce0f9b1f343e647cc0f971f2c3e547ca0f931f243e447c80f8f1f1c3e347c60f8b1f143e247c40f871f0c3e147c20f831f043e047c00f7f1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b else 0x1fd63fa87f48fe81fce3f987f28fe41fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc41f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac)))) else (if page<69 then (if page<66 then (if page<64 then 0x205640a88149028204e40988129024204640888109020203e407880e901c2036406880c9018202e405880a9014202640488089010201e4038806900c201640288049008200e401880290042006400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec else (if page<65 then 0x20d641a8834906820ce4198832906420c64188830906020be417882e905c20b6416882c905820ae415882a905420a641488289050209e4138826904c209641288249048208e41188229044208641088209040207e40f881e903c207640e881c9038206e40d881a9034206640c88189030205e40b8816902c else 0x215642a885490a8214e429885290a42146428885090a0213e427884e909c2136426884c9098212e425884a9094212642488489090211e4238846908c211642288449088210e4218842908421064208840908020fe41f883e907c20f641e883c907820ee41d883a907420e641c8838907020de41b8836906c)) else (if page<67 then 0x21d643a887490e821ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c885890b0215e42b885690ac else (if page<68 then 0x225644a88949128224e44988929124224644888909120223e447888e911c2236446888c9118222e445888a9114222644488889110221e4438886910c221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec else 0x22d845ac8b5116922d0459c8b3116522c8458c8b1116122c0457c8af115d22b8456c8ad115922b0455c8ab115522a645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c))) else (if page<72 then (if page<70 then 0x235a46b08d591aa235246a08d391a6234a46908d191a2234246808cf919e233a46708cd919a233246608cb9196232a46508c99192232246408c7918d2318462c8c511892310461c8c311852308460c8c11181230045fc8bf117d22f845ec8bd117922f045dc8bb117522e845cc8b9117122e045bc8b7116d else (if page<71 then 0x23de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e023be47788ee91dc23b647648ec11d723ac47548ea11d323a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3238447048e011bf237c46f48de11bb237446e48dc11b7236c46d48da11b3236446c48d811ae else 0x5a448c0916122a245248a0276122b0bb848989129224244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210241e4838906920c241648289049208240e4818902920424064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f0)) else (if page<74 then (if page<73 then 0x24da49b0935926a24d249a0933926624ca4990931926224c2498092f925e24ba497092d925a24b2496092b925624aa49509291251249e4938926924c24960ec0925042424924920923837e248a49109219242248213bc9200595247a48f091d923a042466a0cd71239247048dc91b1234246417dc91885f6 else 0x255a4ab095592aa25524aa095392a6254a4a9095192a225424a8094f929e253a4a7094d929a25324a6094b9296252a4a50949929225224a40947928e251a4a30945928a25124a209439286250a4a10941928225024a0093f927e24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e) else (if page<75 then 0x25da4bb097592ea25d24ba097392e625ca4b9097192e225c24b8096f92de25ba4b7096d92da25b24b6096b92d625aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae else 0x265a4cb0995932a26524ca09939326264a4c90991932226424c8098f931e263a4c7098d931a26324c6098b9316262a4c50989931226224c40987930e261a4c30985930a26124c209839306260a4c10981930226024c0097f92fe25fa4bf097d92fa25f24be097b92f625ea4bd097992f225e24bc097792ee))))) else (if page<89 then (if page<82 then (if page<79 then (if page<77 then 0x26da4db09b5936a26d24da09b3936626ca4d909b1936226c24d809af935e26ba4d709ad935a26b24d609ab935626aa4d509a9935226a24d409a7934e269a4d309a5934a26924d209a39346268a4d109a1934226824d0099f933e267a4cf099d933a26724ce099b9336266a4cd0999933226624cc0997932e else (if page<78 then 0x275e4eb89d693ac27564ea89d493a8274e4e949d213a327444e849d0139f273c4e749ce139b27344e649cc1397272c4e549ca139327244e449c8138f271c4e349c6138b27144e249c41387270c4e149c2138327044e049c0137f26fa4df09bd937a26f24de09bb937626ea4dd09b9937226e24dc09b7936e else 0x27de4fb89f693ec27d64fa89f493e827ce4f989f293e427c64f889f093e027be4f789ee93dc27b64f689ec93d827ae4f589ea93d427a64f489e893d0279e4f389e693cc27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b427664ec89d893b0)) else (if page<80 then 0x285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f0 else (if page<81 then 0x28de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430 else 0x295e52b8a5694ac295652a8a540a85294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a389470))) else (if page<85 then (if page<83 then 0x29de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0 else (if page<84 then 0x2a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f0 else 0x2ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a989530)) else (if page<87 then (if page<86 then 0x2b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab89570 else 0x2be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b0) else (if page<88 then 0x2c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0884442c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f1 else 0x2cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b189630)))) else (if page<95 then (if page<92 then (if page<90 then 0x2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d416e96742ce659c8b389670 else (if page<91 then 0x2dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac4b5816af else 0x2e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f0)) else (if page<93 then 0x2ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b989730 else (if page<94 then 0x2f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb89770 else 0x2fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b0))) else (if page<98 then (if page<96 then 0x306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f0 else (if page<97 then 0x30e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831 else 0x316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d30f861ecc3d187930f061dcc3b187530e861ccc391871)) else (if page<100 then (if page<99 then 0x31e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5316862ccc5918b1 else 0x326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f1) else (if page<101 then 0x32e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931 else 0xcd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb91971))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 54, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6518) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6567, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank56575) j)) : ∀ i<6518, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
