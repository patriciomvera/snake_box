import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
    let pair : Nat × Nat := if page<102 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x318a0180411f1805032eea1b02bb166a402010180902070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d0315070201c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c190403019d2f32a90b0c044421140c0a022f8501eb04400c307f090107201f0c031c0f140d0f050336f21c25030503c520020518031d0704042a03061201020c07031b02a201d920010f040b0909025b33a10401a4040c030306090203b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d060330f948496f09010211080301b55b34ed1112130b0d080302bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d11b010209040c080101c0201c030905011001d70a0e10080706080101c02010080705060137a401025b200183051305020402040300,535) else (if page<2 then (0x1e01008073c0502380102202002021801023001031010020208010233e5091728030185060331c6041721070f79070333e50642030e7706033c01031c01030c01032f8502b301e11e080408070103db2fb103a3105420180702110e050c140b0d070230a40482120e150806021b02bb1601b119100f070330fa01b60c36070901060809030a09080305039b3a080715030507080106010102a101a9480107100313080233fb01b6014107100f05080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e070301872f34bb0264071110080501cf140d0305018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e003071b028301ce1210010707080301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf051c010e11300b0236d7032404282506023484671040392f060304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a01804020181803050800,480) else (0x3192743b18040432c51b03cd0214100807191f0a0236da0c44030336e605300f1c050233fb300801c7040301af0848030301e333c620205009112e080301cf210b0420050334a601b730030401c0271803035b019d329b7c11050332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040401c03008030401c1300707040336f22d0b04180502018732ff38019f09110e082109032f8502bb01c1030636ff0108061910060333b62f091728034620080502bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f1111080301af11200110050301c1061910010e0602019f1c440303019f300c24040334e8251f030303c51b020437241b0a0e0c060301c0201c03040301e11c02041c0e1b010205033a03d61a02010c060201fc030309040204b52ebc1c03a90188050301c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301b632f5306e3a0504019f2138030401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803378a010603c0010603bc042510040331863b040801991c0c030c090101c020100304019f2127090f05030c25110709030c0309090101e02f32a557080191084308050a00,525))) else (if page<4 then (0x1c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a200304018e1130030533b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18040436e3380505120106070204872f8503ea0c38050336f60c142404032d3488716c020a070c04090237820c2c0202050236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a04075b33ae1b027c0f10230204010902180e020f038507211c050509150902623707071a1a02040121020f0c010201f72f8502b320600187070230871b028301804e12100146090233fe090e030501a70a0707020f060334b30198020535b219010e040301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a01818030433ef0f190f083006025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0a100f11270c050c00,590) else (if page<5 then (0x32c7600187030432fd28580827050433df01f8020501c01f0811040302850804032d050403860d01021906071108070a0231a93001873a080624070101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e13080236da28020636fa081904060e1f07012d01f931866f1c042c251c0902318a018008391f1806024330df7a064021060331850185241802021c0401170a02019d5b30e672020c2f180f0a100b02318a018040200f05035c02fd31d9780f19170a0e0903328a0e180e0c171107091b0a01318a01801f2216221a070136de180c0c2c050236e313090314050301bb140c240402000636eb3c03100402038c0441060e07060236da250335040301c708111c03180601039538040612030315080132fe7c04600748060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d05022008781f040301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e12030333c6112f0a0707031e08100f081b0204011e110236d70711112e05032d33fb01b7030533fb42025a19050533f9300186013018060301c00120030410570a4f270a0e07032d35ae45030401c038020436a05f210707050301c039020401f1070106040301b22317041014050700,542) else (0x349511020240050136e3080403040333d9770d060121060203a4180403113f06012ebb02a7287c0408100f30090231865b20083d1b0602318a0180083817050232b20608380801020c080201f92f8502b301804f050331bc02ec202049012807032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e940412806022fac028c183f18110e321808330b0131b87a060859050201f92f8503b3372a05023293441b1204025a31952020210f30070331b87a0640170a060204872f8602e940040431b83720206901320701038c0c090329050436f2010603a410020510038c1c09031904062d090101f730cf018010313706022f853f02fc03053192740c2f04040c0c041804032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b04190902319360206711050231f320700804024331d9021c1f061a0a072b0a0101805b150c030917070236da301d0328050103ad30ce3017100801a0070230a502f160123e050232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c20060234f10807051b05021f01402830050332f003a64107142406032f8502b30180030531b87a064017050331b80180400116050301b7280818040234970807110f050201c11e02042e33e77c041705042d33f901af0508150e070401ef010701bd2001b61a0807120e080230a402f1017930050302a301af30030401da071f0304030702021b050401d60307100807190724050a00,591)))) else (if page<9 then (if page<7 then (0x2c040802051d04070101c02010080703060101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120c030201de020e020d0504080210260201c601090608030d0f0b1024020206110004872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c1304032ef1029544201807030c0d1c0a0235a9083851040335d5404504080f5c070102b343020402db1b3d41040201b632fc20401822060232df02db16422819060202f63d380952050101b42d5a2f338c08403d06510a0102ba33bd1453245006012e2d30fc03b33806064f080133a31812025a18040849090132f3041d137b050236da15020433af01fc0c181b4d0c070436e303090318050236e313090308050207080309150306022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012806022d34b2042054111f070236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f10150338060333a34f0c10180502028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de010503941d07030336e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c0103040440050400,569) else (if page<8 then (0x3801021801020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802030133fb42027c3008072108025a31d8723638100f0907560b011a04180b03140a130401e0030d01020c09070202ff1f2c03012106040387010702ff40201008060107080002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e04061001d01707010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e0109060600,467) else (0x30e002cb20510f0729070201853c021d1f050230a102bb01c00f210503019d5a2eac02bb01c0160a1008030199040b21041d06046001900f091f1a0f0f080230e60180053b031d11070301c0011f030532dc01c0160a10010e070201853b2112040301b730850482290408070c080332d20c2f562a2220070402e901f831eb3b191806040c2f562a31030e070402eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a060201e0308702a601a313130642070c0903090d010a290609060516070201c020100f0306060101ac29040803041d070230e60180402010050303d730dd2702601e11340d140a02019f28082104042d31fd018e11411e010925410a055b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080330e601c020110e050301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f06030501348707070a073f060234b37e3a0107071f070201c0011f18040401c02117070403018e3217220404018e32201801060f020809001e01030e0103060240030102a301c11e19072206012001023010020201da01ff09011e190907023e01030e0103060220030101bd121107170118070102b201c30c111f05021001e107070907120701300102100102380103180802021e0103060210030101c02018030401e10e0907050d060101c0200717010e06020180311106080a070700,535))) else (if page<10 then (0x1b93709030401e70a080605050201c0300f030401c038020501f0080703021c060130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb0180402010060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a0134880180570a1817060101f82eac03b3180f10182b16090133b82f1041055b060301b531de01f0070e1925041207130b0230e60180053b2310060230e60180053b200504328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a70a0e0a0730070204872f8503cb3f1117060234a6019d1a3a0404019f1111200e10060233d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e001170102041107012d32eb018e2f3b077f0807050d0f0c01338d03944f1e120e13070201b22c040e050e060201c0201807040301e0180304030e060131bc03ee112c040f06045a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a10080e0220190b04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060131d903ca07210f38060201d7190f03023309080800,605) else (if page<11 then (0x2d33d901d9020510060433bf01f9020601b430e301c101e00e020807080233da01bd230707020b0441090133fe10090f040301e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d70711020c020807122f0a0131c3113f78040233ef0f020635a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b0602029033cb7c07210f110f0802039b043e030334b365193b040301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c0030533ef071130040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c0300807031e060132934030080c05022d33a95001a807210f20080333ae297738040433ae29018827040401b70a2618040335ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a70e23030501af30081104044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027110405180703020c0807070333d47a4a06051c080700,512) else (0x35b129020501c01f020536ef1008071207071f080101af121e120e050330bd02b81e01402841070401af30081107051a070101e0130507052b060233ef0f1908071917070230a403e3380710050201c0012e030432f004b7020536ef380709040301c0330507040235af722909040536fb041724040f060102bf01af30200a080d07012f8602b277094044060201c12e0907050a060133ef0f190f191f060201c0270a030401b70930010e050334a601af1127110718070201f00807030213060235901d04387f0702180f090236fb1b0a1a040807070106090302041806070131b87a06612602050a08000180010103ad02040847050210100202180103080840030120023e030138082003012d31f11302b4110f121806080a5e0c03400103041c0240203e060308021e030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030101e032ee0e0109100807122c7a0b020838020262010320180202300103101002023001031008080301400103200206030120100f077d0502020204030131b108473f0402201f0202300103100f020238010318010308070109040061480c0305073507420f0f41080d00,444))))) else (if page<18 then (if page<15 then (if page<13 then (0x3486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020433ad01bb25030501c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090135f6018023021d02070206090201c020100f03020c070036c6010134e3010133b0010132bd010104a60101049201010180010136b867020130010124010122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020032dc50301f283f060103860d0102023330070131f3120e7826050103c80104032119040f24060103df010403da010403d7010403d2010403cf010403cb01040c02225004040385012120040c06030403050222050134a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a70811060336ef1008071108060333a7019102042d33f901df0305339f3801a71207071f0a0800,441) else (if page<14 then (0x180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e09130701103010030140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e070133d1600b120b0502027e6010020d0603018060100c03050302bd60120306028e01801f020a020109080232d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b02403641009020405170a0236e60c241421050103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad010603a5010603a00106039d01060398300c0309050202fd31d3018104081a1d110203180b01542b030608030904140901348401bb0b152411060101c0201c03030e060130e11c02d2019f031a1c03040d0a0133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c080c0800,449) else (0x10010302080202040438030140010210010202200201019e32a9280f051c160a041d0a0108010201bd4101180401201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a010180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010907022f864503c7041a010306080201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c04400d0400,450))) else (if page<16 then (0x2eef03aa083e4b050101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a040233a53e5403022f33e2020433d60d431127050132ae01801f08194808200801038a10086f0c050301c0300f03021c060132f43865540707190701019e2f85038a100189050202be32f3180741710602180a5e030233bd09681804023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070130a20390030710046e060a0e0a0131e1010431c320200185040231ad0c7403020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041156f050301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c0301018001032008380f0400,463) else (if page<17 then (0x40010320020e030132d05c643e0d050133ac23080903044206030b2a440c0201c00f020601c10e3003061b06025b03ac31d708093106062c2f028e32fd19211e0e541a0a0201e0019e31c0100e0109100807121e0e3b200f030b1b042a04040b1f180b0707130702018633cf0809100f112d190e03290f0d0330df03d10408070c060236eb3c03090705024001032004020201e331fa01dd10562a182a08030201910c1e23031c07035b358b6654040402e933e30b480118060301e333c80f214519111917090432d001db1012040333b82f10083e5b0604018633b8100e11090f2009070e2b30110e03379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d01831728060204b531a51c0452540603018d33170a1e05022f8502bb019f241d170602018e1b0c2607070710080233af010340010320080202019f300206120e0a180403020602020401030201914d030a12020408090101bd12111f09050201f830820e01a21e010e102918152a2322060f0228184818150b501703050a0101bb14111f090502018d531f03020311070030a302da40080199050131ef400191030132af010331d94002032eef038a20080189050131e601025b31b9018003012f9f02d0183e7b05012f851a0380081f050231d3250b151b040f7a080131ad3f017904012f8501bb01af141d280602318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb0196193128017709012eef03aa08137605012eef02ea40464b100600,578) else (0x3010020233ae06126e040333e351020333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090233a73d3b27040233fe102018040234d438651a3a0e060234e90103400103100103019d339702043381010432910186020408783e09080502368f3d233804032eea02bf019d0b410f0707020206020201c0300b030304041803010f0919110f050336f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a201042eac03b337400402103002022f850104432eac048a030330b801c00197030320200202200103101010030132bd61020c09085a061f0504380c0232bb7010124e1f090137090233946d13601f03150703018060071805132907025b5b02a52ebb02e640290e29081b06180d026e2f8502bb6858050402a13220071701153a20100a0233fe21020536ef180f18040302e9019d5b3285091816110803309f01a90f300a0e060330b61801a83f0a0806090f090132dc01af180f0a110e110800,460)))) else (if page<21 then (if page<19 then (0x3a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a090510080132ac245c5f081a070107100c0b01038c0441060e07060250741c1f030e20100f0a27241c0d0336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080301e00b0218041405070333af01fc020a14247e031b0102090c0136e33903140907060101c0201c030306060113038c0502160204122b0902328f201030061d02051e090231a769772010050201e32d34c7071148060360019b042216210707024028170505180605080101be1d021c010207070201c02018070302140700368f01010180010104892fd901c91f0c05070f1a19274f0c011b02d1018903031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132c51b02ce7c10201030080132ae0a7718100c0b4827090132ac245b2008194926080133c401032e33800612770502019e2fa002ba3a0517155a080233cd010333ae4f02033398010432911802040612370303019d2f8603ad022b4006023398671020110500,513) else (if page<20 then (0x1804137030401a907030e2a07060301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f0109070101bd061d1e010207070101c0201e030403aa1d030912010504080132f901b221030334e807221807031607000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e01011001013808020104020603013288127103023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0132ef01020c212010160412140803410e0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c042407011d01893209040336e4010534d4010503a10105039137020432fc7d033404045e019101f807050c2c070407061b1c040401c30402180414060236e33903011305020395380202021206020390281409040436e33804060e10140700,429) else (0x42330203160103308601fc156f04022eac02eb48572005060231df40037a0403401073030301c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f090301b630e102b038060601b4030301210b014331c7018040380606070235901b7e07071a1a07080301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280a050108080232f11b03d21230070713080101804038071110160700,431))) else (if page<23 then (if page<22 then (0x400103200206030108781f2305050135df6d13172a1a06020180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d011907002f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef02f043030230a3038a02022505022eef03902303022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a201004022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a307700502019d329118106705022eac03a31027040303a310081f40050210081f3010050233c511081f310f1907012f85028b43250b370e083f0306080c0230fa5f202021050530b765202003183f0a07180a01018a31d502d2380199050230a303a317086110060131e120018503023288010431db047c030201f7319f38060e7004180800,522) else (0x30a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040234c2087803030851271f040232f70187161a0402590e20030302ea33bc1f310718060234b377221628050132be0e03773927060132c40180402707050232ac01b0103f030202210801329118020333ae06126f0402400102082002012f8602b201c10e111f0601348818103060050334ab08701f2a050201ff050d1e0403318a018d2a1812050201a0070a07200503318a018d330f080a060202be32ce2e10511f32070301f631b2018d020826230703048732b2060805301d070802021e020134a2202001801018060102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f3104025001a807121e20060201872d31bc03a6483818070210010235bc03072a040330fe03d241080403580706540707060232c401e70a08061006010830481f07120f070132ef01032eef03905a030331d9023b400402083802022f850104432eac048a03032eef03bb4f030320200202201808030101e00f1003021329070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f111008022f8602a3101c018b1d2b09070901348801b7072318050201804f260a05130602028b01ff03020c110602028b01ff050c01100602081801c00206190600,515)) else (if page<24 then (0x18931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c0303200c020e02011b070004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603921c02011130060134d4350321040136dd0105039f01050396010503920105038f0105038b3c03091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e031b03031a080033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070130a502d2083f50050235ee08561317050201fb0411074805010232cf01f807110e06025a33d77908100741070134af1301870302028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e030333e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a0303200103081030190400,423) else (0x2eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e30050230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e011b0600,422)))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then (0x3f0010220010304023e030134d66b0407390501200103040838030120010304100202020e0202080830030133ef0140441127060133a12b40121a240602038c0b060605202407014001020420020133cd7c010b08301f070136d703221d031e060136cc01051d0b1f2a1a05010408171107490d1b0f310a02028b01c718201113060131ce01bd0a4651121107011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f1468040230e203ee11074205020180601f060b050333c20180550b1f0908310802338f6030072a050236cc2a061d1f05026003031903061a031c0902038d0242030436d8023f030418060236d7251d0e0403050b1f110712071108022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090131a2421e070e050231ca201807030b6f07012ee902e72602390f05135c090101e01c03030638060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040131b818491f08053320080202d231b8181f490d330f111c0a0130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad021c0400,477) else (if page<27 then (0x35d81e384704031e0240030120010302043c0301200103020838030120010302100202040c020208083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d23070201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d03091307013192740c052a110719080232f10e224e30120e070232ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d0401328c084f0303202002030132bd6f20044d1f093808020180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101c03f020501fe0105040810060134b1100f0301039023084f20031e07000180010134be0e110b44050134e801032d33ad01fc0c03444c07031c04401d0400,492) else (0x35f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f0602432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e040433b301ff21213610300505170a0135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230a102bb01802f18050330e60180063d0419060235af3c4738040301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f3009050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030601c31c20030605030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050334eb420201bb04042d34e93f08380180060402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c5738200a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070201c10e3005050e090701308501f601f1182711070504200a00018001015b33c5086d02401f0700,583))) else (if page<29 then (0x2eef03b30204329c060204328804084f040231ef200a1b0312060304080f200a1b03080a090332b80908460402404002022f850104432eac03ea030330a3039a08480403020437030332880105020c0204328c082f0303202020030102b1261909080503019d309101c046030770070234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c0202080810030113381070040233840847090847190721090032e002da10176940060102860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070132e6018f0838111f0901370901328f6f110f044d1f0507350a010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f09010707020180601f0309053007010180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101b543319742021c3007032d33e960220e0706020180601f0a080629070132d903fe0f030d06030909260a01018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c070130c0743b141d07180a4c1b200b00,512) else (if page<30 then (0x1c0300807030224070001c03f0307040302ca4302043f03010607018f06010180010101f83197053d027b060101f82fdd01ba261c02017a080102d0182a067805012ef01902b12821071709080232b801037131b102032eef02f04303032eef039023086f050102f310020d0207086d08016a0101018b01c0182718050427041418096706014302a50915202202090d660a0132b80103432eac03b303032eef02f043030333ae2802032eef0390230303028f31c1180b2d113707022f850104712dfe03bb03032eef03900204052b0203328a01042eef03b3020430a402f043030428082f030231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11e321111273f0a010180023e03010180010320043c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a084f20210500,421) else (0x180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f05027032a0043b0408074904140a0230100202300e0202380802023801030801f702051a082707030806020301030c212001270600432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101080102044002011801011401010e010132936e0c090401400802013c01023808020204042503002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060202cd3e050330050401b70a260a0e050201af12020501b70a300707050235aa1237010605240700,408)))) else (if page<34 then (if page<32 then (0x33840e0a161a050a096009013288380401050203190c015f0b0133c6225e030101e15b7131f01008081031070809400d01329010043d093f060101f008020506020703023c06015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f02050609020501f80703021c20060132fa310a1307045819080132fd4071030232911868030201b433c30c045905022e70329f205118060131fa1076030232a302046d040232ec3f050507100103025f130b0133b209710303370920510612060131de019e610654050207051c170a1e080a500f0a0130c702b30130070184060233ad0704057b050233b80104329b0e7203023384101a25630e060131fe01c828010e090315160a080b0132cf30100183040233977902026f32aa20590605012f31e030100185050232d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024008270300,455) else (if page<33 then (0x33ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e7070841050230a402a301af301905022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030133d9018a2e0b040240010310040429040035b1102001a104012f8a02b80335030403018f080130a102da400302018731fa020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080132ec3f0604170f02670801339001c00f210f0366070133c6010332a91d63030130bc018801b147040431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f0a0960280a00,470) else (0x1b633a54f10040234b3010433cf087e030335aa070903022d35b0020334d8010333fe010331d90187020334dd0182020308010335b1010434a901860108040201e334ce09030333a102913056020740070110010308023e030110010308043c030132ac0180471838050132ee103060040332bb0718030332c20810030333ef071107073106012d31d701d201f90621060234af020c6407070218080235a307070c0e2f060135a30721012e050135e301032d35b8020301e334de020334860103358c010433d70187020310010335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee0830040233d41f180303308803ee08102005022d33a901f807051c060335aa080910171806014001020810020101b632f134480721060333cb04086a061018200f090130ce018f100216093107022d33a901f80721050301f807120f040334d231780e0e0c21070201f80106210f12060234a57e0721040435a307071a170a060202010234af027007091820010e090101803d1229070509070133b55a020233fb010333cd4008290400,429))) else (if page<36 then (if page<35 then (0xc0440030132c21402021001030408380301100103042002020818020231d50478081205142008011b01d12c047c5010010f040a0109190e01400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b0401349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e3584080187040233a7010302be32f408285f050235b2721d030235d3010334d001035c018734ce030333f6010334b301045d34b1020433d7010403771040290500,399) else (0x32f10e224e220e120e080101f730e1019f0838110f092e090231c211102f221602020716160a0c012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f05040180430c300404048931e1045c040534a50c6f2020030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a080235aa080801b0040335ad023c7f04034330b701a2021c050431907f20081905042f9f01f1651d071e080a080530b85868170a1e1101073f0a03018041023c04030e0901090e0f0a070234a77c07080918180107300a00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00f020401fe01091820050132be02087d040232c2142b0c0401338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e74402d0600,475)) else (if page<37 then (0xe161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050101800103400808030134a220204838050301f9328f0302050e031509281f0a06310e0031f3120e780401339f1d1040110f09070201f00f03020438060132ac0180471831050132e102d10711090404301f1011300c015b33b301f00708050433b301f00906031e060201f00f03021c050232f37c010e04042d33b101f1020c05040192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f050517050235af7c020631a101fc03091320410f0903150b0232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0232ee080188030535ad7e0f030535ad0185080918011f070135af7c0f030535ab027c020d050535a3010d010918060301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d07012ef102a138080f21070f29180a0231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201e332d701f00f0a1806070201f00f0c18041906011b01db762b4f0f030621090231ff01f00f0918030617080132a2100246040201811e213f040234a5021b682117060201ff030607110f060202e833f60810180811300800,547) else (0x3d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb018d02200e3b07080201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a302f04b030330a303902b1f0402019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac35050517481710080118181f310f05010180020e310400,440))))) else (if page<44 then (if page<41 then (if page<39 then (0x2bb0e3107070310070231b601f51209040431b601f51506010f060231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f060102b2232005110603070a560a016b01f50a0e03010f0c54090102e707070703100603101a070707030d070408102b07110607030e520a0101c0380601052b0602018701a60f08200a07070a180a0201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f070710050302b803152a040501cb38071704043c01071e21070704053f070304090712070201b7182603057a01b71b230a050401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d01818080a0e1f490b0901338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802014040020201c1370721210502780103380802020404020103df010303da010303d60403330400,566) else (if page<40 then (0x34a50185180a1605023485018006731e0c14070232f102047837050335aa1818030333e76007190611060335a307020535a406210f040301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d0702420180360710020f1a080201fe01110d0a19060201fe0111170811060201b534a207211a020420080535020c0a070f0135aa1030481e1d020508012f33a30201960265020c080335901b027c0e050435a4020b0136050235aa4048030436d70106030436d703041e2005025c33c6211f51171e07020404020130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c060020634881810030534a20f013069200137080004b1010133b601023388010232cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060231b601f80303120d060232f94307090763060101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c1060360800,499) else (0x60240030132f102047818050235ad020183030335aa103048040335ad018104113105010801030210020201f807050c013006012d35a406080b2f0601048732b206080530060230a502c9050379240124080134ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b072106022d35a4060819050201b530bd1302ab0940291018090208105a06200806025b33cf0f2020292607035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a02041d07012f8a02b81103356706022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f12060132f95506570402338c42061f38050271308901a2020c100f30080232f3018308102005023396401918081f06022d33a50601f9060813070301ff0e0a091d050201ff0e0a0c040333ef01021f02011a070231b8220e270307050207222f0b0301b4339501401928060334a20f31482105032d33a901ff080404019907070119050334ba4029101805035c2d33a901807818060434a24048030535a3010633ab01072d33a901f807110504019907070a040433ab01ff020633d801857a080910060334a57e07130e050333cd01831809040301e332cf018078180e02170a370a00,526))) else (if page<42 then (0x34ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a307080b0e050201ff030e030d050235a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07110e02200a0131b80180080633050201e332cf01807b04081a070235aa20204811050301f807050c040335802d0183030501fb04080911050234a24048030401f9020421040318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073005020199071020040233ef071f030301e332cf7a027c07110e110902019d07031e040301ff03110d0f05022e3484018008701018010e110a0132a4200180410f0f050c08010230fd02cc060857193f080201b632cf018601084048070415090b015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a070180090140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c2705050710690b013801c705132005050717620a0140010308200202041c0202101060030131d30204105d050232fc5110030332fc5a0706540501029f06012e1207071b07090202a6202029060150070134b30f0840040334b3171030194906012f33c60e02304842070101b633c906067b050201b72d33e810560240370800,537) else (if page<43 then (0x3e0204030101fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b030801023b0200338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050132ca02022013050101b4019e31d00818395f080709013381067a030232fb40710302019d309101c0490710055b080231e03709180851063a080001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e30030108200202021e20030101ff0c1014140501329b0e67030202f033105704024040020238080201018002060301040101019d31de7a3f013906002c01b531f501970840190741090131bf0450280a3e060131f501882848071031070101f80703020c050231d9780d030301f807060b30050133a748071f040233ef07031504035a34c9020633ef0106018732cf01f80711050434c907050c070722070134a20e032f4821060201f80703021c050201f807061b040235a3010608040335a307030519050234b370071011050202b1180188030435a30106110403339e3111710e050301f80705030401ff03020c0403018831bd1b02ce2c08381808090a0333ab01f8070a071020380800,483) else (0x6080a09061a060101fe0111150219060101ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c11070134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005015b31d902c9018803390601380101020e30030132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0303011d050201fc03030618050201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050231d17c7c071110172819240a0301fc01020918011f070101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea401056050131b001d9070907030c0a4c09017c040202020240030135d52020460b35060101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206014c0311110b01020909090101fe011110031a0607016a02140504013c043b0300,521)))) else (if page<47 then (if page<45 then (0x2a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040230f301f92620040501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae1810085005015d01c0011a24070a0b1b09025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c3f28080a0a021f031d0a071111070802019d31d1180e200a07091809031f05020a0f070a110e0901470c01061220112a460601019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012ed44302b348282021070133d0110d0317071a02033b0a0233c93f1113043906020110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c20030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050131a10c01f70809071103422a230b0135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060132e15201f70811102f48080335aa08384b15050301fe0109080d061d3e0800,599) else (if page<46 then (0x1ff180414040201ff0903150f050234e04b027c071e0e0c08012d32ab335301ff0513095710250b0c0134a506780718050333d85101930418050233ef070204019e32a929061f050333d101970204018732cf01ff1107071107022f8502b301800e32050334a506780e040434a70183071a040301ff0503190f050203d930d90180030531a831080199040301f90611110e08060134b21001800303104828101807060133ef0711101106410700048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a03014302a403043811060204111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f410704650701030108151b071a070201c03f03020405030c0c091b07050401fd0f3005020218070201c03f030e04032d3001c00f050427070502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a150259400900,501) else (0x5b34b60864023e060103105f04040202023c030102060202040438030135d806185f0937060131d240330233050135ab027b030334a50477030333d018061a0a36060335b2050c101d031d0713100a02020e0202040c0202080802022d33e0450183030506022d35aa0302033006012f33ff018a7503010d2b080135d80677200402021e0202041c0202081802021010020201ff03020c0720060134b2101769040201b630a102db180f3039070201b630a102db2750191f070101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040234c901020418061a07012e33fb081006591116080234d00105018732cf01ff11070719070130850386202048050234cc0c0c0c040235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a0710070201990711020e050234a77c07070e0c17070101fb0411030301ff05030911050201a011070a040234b3010501e332cf01860277210116080103880c11030d050201a0070a07070613070135af018912030335af019704140c410600,504))) else (if page<49 then (if page<48 then (0x2d328402a708064257070318010308010302060247040033b507090f19100f0a16030d06150d01018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010f0c0411040131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006021d11050210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a937290707092749080101b534a504770402028f33c90e030301e333cf086f040235b205135f040203060a09372840070133d90f0810493f410700,380) else (0x200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07015c34af0a403905023384403703034031060228050101f008020506020703021c06013393014039090f060133964045030201e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800103200103100404030110100202100e0202180103080802470400,410)) else (if page<50 then (0x19d31d9503f040231bb02ef58040308062208025b01b333c6030434aa50221d040235d301032d35a8020333f6010331e17710030233cf06027e040335aa0104038c010433d50277030432fd284f0709050235db01032d35b0020333fe010333cf010432f50187020334dd0182020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820060110010308021e030110010308041c030134a220018018040130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce020433e7671f030335bf010434e801045b34e60204348e010433cf0197070110050101f801061111050201f80712060a050220010308020e03013680361c0d040120010308040c03011b02cc02018c04031b02d1018903031b03cc020c200502081802021b02d1019903031b03cc021c040310100202100103080808490400,367) else (0x2001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201f1030c15080403050c300a022d34a30f05100f03011909035b33c7030c090c0606030c1124400d0131a75501f00309050431fc0801e8080408060302a40c101104055501f0030903053d3f080102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d1030218038666030230b71b02ea105705022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b04000180010130a502c910710730060101e333d7020303d931e1018720490500,537))))))) else (if page<76 then (if page<63 then (if page<57 then (if page<54 then (if page<52 then (0x1e0100e0105047807016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b093503400801339d010e090756060202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030120010310010304400202083840030101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070120010304020e03015b34e60407090501200103040808030131d501e0100f410116200802600103041c020210100202700103100c04030170010915031d050517200f090315030f01018060031c030609024d0900,451) else (if page<53 then (0x3930104180402621805030c020a030333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030333cd025b0303020457030331d501e0100f41170603100103038666091010050104a001020180010320020e0301018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd01804e0400,325) else (0x1801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135cd69020235c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f3020180030131cd0201fc0104180b4b3709010187328101e007090b0441340901038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a3103e060701359c01022d34f102022f33d4019d0302349901850202349e01042f33f1027e04022f319702b10e02070702070f43300c02329401e01f0908032d013f0a0a0235c601035b34ed020303a6010403a30104039e0104039b01040397180402540500,384))) else (if page<55 then (0x319f01fe070833075607031e020403011e01021c04020202025b0300349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c9107821050101f807030e10050101ff03050907090601442eab01eb01d0100f10030609012f2ec1047c0458060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722070106022003011c0101080103021010030118074137040201ff05010b0d0a570700,397) else (if page<56 then (0x34c20103135a26030118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0130fc02d31868040233950161030201e333ed01035e050235c109373118050134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060135ca67070108090601045a20030335ca6e0c020460060001800101040418030108081003016020025f040001fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e1003016020020234cc010301f931e1280305090b0703041c0403011c03eb0202018001032001032eea03e7051902025d070035af7c06030301fc03030e105c06002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e050131d940103604012eef1a02e120100f09012c09017c04020202022003011801013282042502861a17490815090135af7c0f0c0a050130ff02c9206107180607011c045b0300,441) else (0x1e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e001270404300702018601ff06030f29060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080201020b1109080f0a0710400b0131e901e028030602b00e1109040430070302b00e011009040b29013f0a010201fd050705020529023e0a0102ad0c130903080c24080231e901e01f0908012f070302b00e011009020d070401e01f090b042903070231e901e0280831023d070101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f0702080907064002083108011f03020c121e0109082e0a0101a91f060b33112c07010f1005043805041f050408300f06070202b150070a030c052b080132ef0102150e0208072009162a0c011f0302043807030e2809010711070c050711181909021f050c03071f0908010e0a1818080231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f0803011e0a0737080a0702011e05020b150a10050a090127600e00,614)))) else (if page<60 then (if page<58 then (0x34e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d02025b34bf020334bd01042f34bb027e04022f34b0082063050233ce1f014033050231d90180020334ba403112040235b1010303a6010303a20103039f0103039b010303970103039301030c02720c04025d34b10c740a026407000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301043c020208380202103040030101020a122a17152a080101b534a50477040208650a2004010d0b1f030102021c030135ab027b080402020602020404180301280102020e0202040c02020808106104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180600500,329) else (if page<59 then (0x4020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d040033d1010301e333cf08018704010180010101e32b33a408285f0601019d31d93003032e01e033ac28203f060133d70277030233a7010332fa2b4f10040108020e03010804020202020c030101e333cf0187030233cf050182030232fa2b57030201e32b33d44f04030808020234ab0186020335aa010403940701080401100402020202046904006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102080802020602020131a101fc01021804021e410f0901670d0001e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407660a000180010101e333de40311305010801020410020130b702ea03114f0806170f09010e01012d31ab01f00f0a0631331009020801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183640400,401) else (0x801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f6204028040135ad01042d35ab027b10050102020c030135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d502018004015b34aa020301e333ce107904013591010335b1010433ce10020334b109400302359301045d34b8202039050135ba60020201e333de401920050134a9087803025b34ba71030235a920020432eb0e122049050235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c0301040408030101b333d40240160502020e026f040001806d0200,399))) else (if page<61 then (0x3852d133f040102ff330d103505011b02da20401705011b01b201bf110f0a100f0a0d7a0b00018001011c03c9020232e1038b3e030232e1018a01c00f580810070234ab6d020333eb01c060150a0806010b07020102020479040035b00102358701022d358502022f3583020234ab0102018934a9020203ac31d90180030101b633cf067a040101e333e60701035e060130fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090134a60a031817090c34080135bf01032d34ba0203018934af0940040235c1010431e82020030231d101f80e1802200f31080133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261730500,442) else (if page<62 then (0x2e8191003031c010702d81a0f110805052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e01008070301860600018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e030235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe012120407a0600,462) else (0x32a101c00206018801b60207019f0a30030502890107019d30a902087901c02e020807060301f10703042105020804030d090204251c09020a350505070709011709020f0402b70a040305072c150a022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c00137030401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108022eea1b516a018f10303008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f090810060401c00f120f0f050301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f38070504180805090902580801d8080305080304082c0d0c030f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a020b0c2f0703041d040101870a0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d0226040101c0300807040201c038060121050102cb26190908101a070102b41c4417040101c1071110380706023f050507110613070101c0201807040201c0201e030301c038060111050102d811090f20180b01860800,523))))) else (if page<69 then (if page<66 then (if page<64 then (0x1e01030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af181910040422070818090f060332fa29080a0e10080703200b0507030503070801019f1031030501c020020501af18191004041c140c0309040f070302d90830070805030c140c100309030505090104010102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f019907110406019907070a100f11300802010e0a0f08071907035b34a1030903150c07050a0a280c027501af020f31050401c0032e03045001af110709170a0e08030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a06042d32fb01c0300807210101870900,476) else (if page<65 then (0x3801ab0d0b04190604018d0401c308040d1007030f05230305190f20030401913f0a03050707310307050504060e030407090f1907090f070201c31a020501bd0a160a180503019f1038030401af1120070a050301c0200717010e0602028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0201b70a3e030302d1121e030402b7071107110504510291100f300503018d0401cb0424050331d0281703071e060301af121f03041802170304281703070717060302ac2237030402d9082010040402e120070305308a01c02804030907070302ca20410304100f39030402ca46030711050412200706040308019f102024050402ca49020501d70a1a04040302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a0906330503038902081a040305070201ac1029081705030a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f050425020801870800,480) else (0x1cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a070703029d08081512020902010301210c0201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f030f080107070a1f121e0603210707050b05030185019f07183a0504019f2237030401b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d191f090202aa0e3a080403029e18290e011e0602081c0c030430bf02b1090e19020420080332a101c02718040301b709310e040301c0013703042f8502d911181905045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a8100b0419100f0a01870a00,499))) else (if page<67 then (0x1001b010210e05032d32fb020632a101c038030402c9070829040432a101df19030401c031020502d9210205073012030501cd01db02060e10019f3b070707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c0010633c907210f0405100801061205041e01a20137040502b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd3102050f3003070e050402b30141030502c901061001b038030501e901061001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e050401c2272103052101fd020903130220051701061201870e00,410) else (if page<68 then (0x1a80705020a020e28080302bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c110304030c0c092004080703070402a5030701c107073b04042d32f901df03050a0e02080712060401c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e0103060220030102ba0503071e230602080d100f2005030117020807081807032d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b73304020906031f0c0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c050302af2d11010907060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f010417011807010c10030503042c070232f002070509110703130a13160c0101c020020501d7091e010513060101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602019f180c142805021a02b106120703021320090302c910111e040302c9010602bd10210e101201870700,476) else (0x1c00106020b01091820060501c31d10030401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c030903030204090101a7013711031c060202c9102f09070f0602318e0d1a0a0e0a0e0703018d0401bc04120a04100b070a0201980401a403101904060207090f03040201881000018419d40201018419d3020101e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d06012d34a10714041404113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060201b531d101ff1818050401f709190f0818060232ae01c3020631f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07025001a807210f05044f01b0220e12050301b728080a040302b1070831040402b8081021090e060231a402a50106050c38072201870a00,504)))) else (if page<72 then (if page<70 then (0x31c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f291207072106012d32d901e007090b0422080201a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a08060906020830030213050402b13f030e0703060702182703020c07050418090101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908032f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6290605019801a60a0e0208071118090301bf1001b0102f050402b401071001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c9102f030501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f0702308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a010401ab020208291b0703019f28082104040f2808030204180704019f1031100f030601880800,585) else (if page<71 then (0x1ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c9270304080403210318060301e130be02e80f020f06037901e702080e180602029107090f191006030e2908030213090f080202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b000201f72f8502d32f0502080840030108023e030108043c0301380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c0301083802022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705014001032004020202020401890400328101d10f100405040309040305070702328101e01009020441070102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503018801aa070f12260603319601e7040d072101880700,443) else (0xf0903182d050332f6110718290f06020705030907480603358a01102a0e1006030109072a040607071a210e0907070307380d03042820010e09040308080232f6110709400706070131bc02e707111010280709050a0104010102018b020031a502a50e02023330070102a6070315021902082d090102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c02220401318e01f90e020807200702030c18090318060201e130f602b0080711060202b1070831090e060202bb37020402e3070908040202be1e020407240c030402bd01070289100807040401fc031503090f041908030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c0806032d31f202b8030e2a0707071f0a0102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102b20241050902121008010711200a0e050302c9100f190710060202bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e050a018a0700,515))) else (if page<74 then (if page<73 then (0x2bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301bb0c020501c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b020401bb0c1424040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401db21020501e01c03030608060101c020010f010e05070101c020100f040301cf1810080302018c0700019d32c602013298010101fc020170040101fb01040d61050101fe01214f04011f4e020101cf0e101244050140010103a8340201020715061d33060130010131ad029c07080910202d08010401fb040a0a0c24070233b201ff110709212c0701260101240101220101010e050419111f0702011e250419050201bd032718040202010202ea0411480403019f1e41030306110709201801140801019f1c440302132501ff110709192208020191421e0303241e06180312060110010131c10840030234d104070109010f0f20090334ce0e010907090f070534ce0e0109100807120e100a0201be4102032821020401dd0a1803030a3807110706060242061803040e060101e01f090302338401a51101064206030b0901019f1050030232f51107090f3806018b0800,465) else (0x2b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e202204030183019f0d1e1321060401c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e0110b0309060201e0100c03030638070102b00c24140402030c090c0c200321080102c5010602c0300c030918018c0700,415)) else (if page<75 then (0x2b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e03130702328302ec12020705060101bb14111f0903019107003698010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050102a70c103003020c030d090101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe01091b040240010320010302040c030120080202040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af300e010918018e0700,435) else (0x30100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c030101ff090310251b060132c503020c102f06022fd81b4f01fd020903090c20130b02400103019d31f62a0303100103019d32970908040233c90718180404018901b532fa11090f19070331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f85038a0203202002022001031010020202a40f05042c0f09031009012f8502e3100305071910080201c03f0505080f0f070140010320020e0301030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f300302230602101802020f312801c80e0119080719170b0230bc02be12030732fa0a0806020f2007032f8502f3270810050201fb04030d040240010320010301c020190804021001b01028070907070202060202019f3030030304010301ae0201db120f0104070202ed060a03030801910700,442)))))) else (if page<89 then (if page<82 then (if page<79 then (if page<77 then (0x3c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0102001910600,401) else (if page<78 then (0x2ae37041404030402a4021e1d05050e08090201c0201f030204019807002001020801020240020110300201380820030140041c030103c0010240010308101003012020020233b501032018080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a0106110a060111052b08010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090201b70c1d180403100f19030607070a10200107070306070b0202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020601950400,408) else (0x33ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030102b003040729050220010308010333ef010401b53393020402af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232812001c7110719060332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020202a8021e1d0a0e03080801400103200206030134a6041844040201bb061f011e0502018b0201c03d07040602110902400103200404030131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d7101811072901980700,425))) else (if page<80 then (0x1fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050101e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f80703021348060131d101f807050c050301a907070a0e4106011808020233d001045b33ce1f030302b70718014001990600,398) else (if page<81 then (0x3e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02030102cf031d031b01019f070001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c06010303220311050202b41c0308092706014001020420020101f90309020c0c04290802100102030c0918031d0310080102c3101904060e060202a4301d0309070601202004030160019c03211d041b070260019c0328280d060201bb06200304018101c11d03160503070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe016004012040019b0300,440) else (0x2b8050307170a130d080102b00c0305070c10190c090101c0012f0107070602010e09181908060301c03107010605060101b7092718040301c030020501df110807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f03020408300701018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e200505071007014e01fd3f05130502018b01c31c2011050304070928030e070901a009001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2120019f0400,445)))) else (if page<85 then (if page<83 then (0x300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e040434a30e01050616180807090201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102bc09040330050120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102bf010302b445020202c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002ad030c030402ad080403180425070102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e01a40800,381) else (if page<84 then (0x2d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb0708171120080102a80c0c030302bc080403211b060101ff06023018050133b301024001020810020102b007070a070702200f090101990721030302b0010632ab01f807071a21060202b106050231050302b70819030402b7071109170a0602020e020131a402ac08090709170b0d0901291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007090805015001a8070a083706022e308d02c91f04032e32cc1804020b06030f0c180419050201f81206091711060231c401b60a1f120707070101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102020801a70300,408) else (0x81820030140010230010201ff030618230502041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f803042106020191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331f302b0070718050331d101f807110e022f070131d101f80721012e060102b007071107042d07012e30c1028a0228050234e3202001a90400,427))) else (if page<87 then (if page<86 then (0x1f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e080206080a0f0820060101f00f03061b0502030309090c0c03070232b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c09070c0805030c091305030c1107010303090309150603030c0903090c140702030c09030414110c080131cc01fd0708091008180801b00a000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304202001ad0400,452) else (0x1fb04030e27050201ff05011b1d05020204110d0403020418061a050232ab01ff070a07050401ff11010609050301e404180504170a0701083802023e0208030101fe0105011b05030501050c070320070201fe01061c021d060201fe01051c0719060201f901050107110d16080201fe0105012a1107070101c40408090c200507014001030204020232a701fd02060635010408014c0401fb030b0a2d030801400102080201b7030003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca300709040102060801b1040001f00f03020438060101f1060805053701b00700,421)) else (if page<88 then (0x1ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a07100602042501f8030601e1010601c1010601a90702055b31cf01f80106110e070330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021811060202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b110701328801c206030513200601b8090006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b107210f1201b70700,489) else (0x38a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e0709050201ff040d0b0520060101fc030c0c0a1f060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850390020102024003010401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005015101f90802160a06080f090101f9060a17190701ba0700,459))))) else (if page<95 then (if page<92 then (if page<90 then (0x10100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff03062c01f808090e0217070131cd01ff040d0b0b15070101ff0301180c14060101ff04081014050201ff0c1c080c050101ff081c0c0801c10600,366) else (if page<91 then (0x181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b70718030333e8070110040120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f806013004011001020801020220020120010208010202100201101002021e01030e0208030110040401c70400,329) else (0x2a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120010304020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc023101cc0600,332))) else (if page<93 then (0x4021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f8060111100501040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b0010502a50403111001d40600,352) else (if page<94 then (0x10020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01ff0501080d0601de0800,321) else (0x1ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e03010206080301040c0401ed0400,295)))) else (if page<98 then (if page<96 then (0x1d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee029b0200,278) else (if page<97 then (0x1a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c70200,278) else (0x19c01010197010101940101018f038d020001a8010101a40101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab02e90200,280))) else (if page<100 then (if page<99 then (0x7801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a0038d0200,266) else (0x4701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b03b10200,219)) else (if page<101 then (0x2901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b03dd0200,216) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701015901012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902002b2ff10200152df702001804e702003504ca02002f01012701012301011b048102003101012d03ff0200,241)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6518 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6518, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨491,0x4582000c204901b80c003a011,69,0x174c087814b829a01eb03f8340090c0ec00698085810884e100000cac04c17c62f5c5eb4bd6026e06d822ac7b289e313ee27d058c84350d301968161848f24320c883b89969329648a03388b6b1dba59487728e4d1ca458fc9eb120d1e5c3cd4914995b32bc658ccb604a21cfa39e421b196032e06584cba866e32ba65647c88ff0⟩,
⟨491,0x22c10006101b80c003a011,37,0x18bb22e457508d293b4186807aca4b976a1cfa10d890d93a41dba5e38cb819612ca43b947268e522c7e4f589068f2e32c06574cac8f911fe03cd4caf196332d865d4337066d⟩,
⟨529,0x4001f20f207403941b00c905c02c0152088,5,0x18bb22e45750a4b976a⟩,
⟨1077,0xda708c41d00d80548264116088,16,0x2e984e58ad4915e22fa62ecc4b921b2c7e4f58906996032ba65647c88ff0⟩,
⟨1078,0x1b4e07c83c81e20e806482a413208b,28,0x2ada489cbb817722b524e9ca75192f086a482cbae8211326464808c111a52768486ccb0195d32b23e447f813a42ca458fc9eb120d⟩,
⟨1084,0xda708c01f20f1074036015208b,22,0xa9595722b025dc0bae971e2c90541c90c921b32c06574cac8f911fe05948b1f93d6241a6460c91992f⟩,
⟨1626,0x37ac23007382a411608003080f807601d,46,0x32f0acf0d7c3d9434c15ac1ebc4814adf94bf2b9a487ccb496522c7e48a4cad995e32c665b0c979935328236c0ad492212e98483021e197032c23b747728e4d1e5c65d4cb0195d32b23e447f80f35245039489eb120d⟩,
⟨1626,0x8c011608003080dc03a011,57,0x42e2f8c5f30c1b18350cc21a6090418a41eca2944a7414972ed45d7032d15a92e9848306d8043c243665a4914165224522500b1f8b6b27ac483423e81eb32b6123c61a04360cda65c0cb0978e1dba3b947268f2e32c06574cac8f351ca46578cb1996c32ea19b87c88ff0⟩,
⟨1630,0x72822c10007f03080dc03a011,59,0x10b8be317cc306c60d438a0c520d7c1aa051d077112802dac4c1847d03d6123c61a04362f1c39e4747197032c2399052d0698240c3e24a3d14971dca19b476e8f2e32c06574cac8f911e6a3934c5d98b52ec648687f80e522c7e4f5890698a90cb448a4cad995e32c665b0cba866e⟩,
⟨2551,0xd6407f82c210007f83e417c0b7045818407c03b01b807c03a011,20,0x418340000015b101343d48be305eb2f9860d8c1a83220ee24f5890699591f223fc04c18603⟩,
⟨1630,0x39411608003080dc03a011,58,0x62906620cc227dc7b2865e32781a607320a51240c29685298f8928f4525cbb517632434486ccb4965224522500b1f8b6b27ac483423e81eb32b6123c61a04360cda65c0cb0978e1dba3b947268f2e32c06574cac8f351ca46578cb1996c32ea19b87c88ff0315262ecc5a865a⟩,
⟨2551,0x1b4e13386d83500ff07c83c81e20e807202a413208b,34,0xb40962c1f1655ccc9e18d926d8468cc9514b126b05274a53949c28fa52fc8be92212b52486c9d216522c7e4f5890684362ede5dc8bae996032ba65647c88ff0⟩,
⟨1518,0x6d3b5901b60d403fc1f20f207883a01c80a904c822c0c203e01d80c803a011,48,0x2f5c17b810f8f5207560db430197411a0064f065c86981cb65b64c951572242455ccb8f14d7272c4830ba609f72ee45dbc3b8921b24504e90b29163f27ac4834914995b091e0b0c61a043632bc0c88bae996032ba65647c88ff0⟩,
⟨494,0x1ec077038411608003080dc03a011,84,0x3dc13ec0e497b030105facc36853430306054c09920206c650ac5f1067806da515065c96231d8055c8ac0921a243e4e904f01652111e11bc24782c3186810d819118a9319863487408e7d1eca17b8c5d98c70cb4260c23e995b32bc25000f58b6b2f1c658ccb60edd1dca3934cb4939629ae48309140e521e5c3cd4b1f93d6241a19b490d975d0cbc6580cb8196132ea19b8cae99591f223fc052d0e64⟩,
⟨2551,0x33811606e030817809e04d024809003a011,16,0x30345eac1d1021f042807f0000003b06da1dc45b593d6241a123c1618322⟩,
⟨2551,0x43a1f9070833811608003080dc03a011,77,0x16f32d925b2ca3116c6197227dc9b9936a28564c60a2a07a1268852b4a3d14c81d8a07b8c859914325c64ac90d121f24364e90b290c34086c625cc6618d22eba4830914139614b439906870d001eca17b832f18bb318e19684c1847d32b665784a001eb2c7e2dac9eb120d0cda65c0cb0978e32c665b076e8ee51c9a3cb8cba8f351ca419b8cb4996032ba65647c88ff0⟩,
⟨4515,0x3f01a807c83c41d00e707083601820a9,5,0x147a29925280b8f1652⟩,
⟨494,0x38411608003080dc03a011,32,0x2dc027dcc9501ee322864ac8d1920c2c7e4f5890692281dca3b747970f351c9a394833698bb0cb45d7432f196032e06584cba866e32ba65647c88ff0⟩,
⟨491,0x11608003080dc03a011,59,0x1984c1a8c522f9813d4100820600001af80160698241007b87b285ee1cfa1978c5d98c731521968161848f130611f44a001eb06441dc4b1f996913c02dac9eb120d2452656c61a04360cda65c0cb0978e1dba3b947268f2e32c06574cac8f351ca46578cb1996c32ea19b87c88ff0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨491,0x8b040018406e01d,40,0x2b5245f0ba618b8311a47e4936919a0fd0103820581eb111e19b4914995b32bc5e38cb18edd1e5c65b0cba866e0d0848648fa921b27ac4834cb0195d32b23e447f8194b24503cd47268e52⟩,
⟨494,0x3e41c00a804582000c2037,49,0xab80d5e210834c0952100e48a4cad995e32c63d7c4a00ee61dc61b2cb2916562caa487c3b88b6b32ba65647c88ff01c9a628c90418a4313c56a4a2a12212e984e90a0b86582c7e4f58906921b31a2628829e853e0bc8394891401eb⟩,
⟨1269,0x1c009104582000c2037,49,0x95214921b4052697fb2ddc5950b29865132ea3b509120f2e03dc515091095a92e981dc45b5996032ba65647c88ff01e6a4e9072694170cb0628cc6898a2245458fc9eb120d2456622cc50853d2450486c29f01eb0bc839488fa11f5⟩,
⟨1269,0x9104582000c2037,56,0x1cfa2e00bb517982642524865c921032c6565c3290ee21dcc3b507718a5a261c397098a0e64241813d4915922a243e48648fa11f524362daccb0195d32b23e447f80f3527483934a0b963f27ac483499e8658313c628cc9618a03116628429e853e0bc8394891401eb⟩,
⟨1518,0x3e41c2099048022c0f001c,29,0xf6e2d5c54649080f260ca4593ccae99591f223fc0c4f18a330f264b08a8920c267a19609d2163f27ac4834c4a18a00a7a48a029f05e4⟩,
⟨1626,0xdd5e9b83c018807f03c41c20de06c02a014009d048022c112037,19,0x50a4368146208c85a5c4038f6e1fe01dc45b5840b329648a0b27163f27ac4834bfd9975⟩,
⟨1630,0x8c03f81e00e303f41ec0f407883a01ce0e106f03601ac0c8053028013a08b,12,0x1f1652e4b6c96ef28c4592ca148ff02c9c58fc9eb120d⟩,
⟨1044,0xe104582000c2037,89,0x47d159a1b6c7af865e294e51e8a5611a52a2e1968ad2936a26e650ac7b30414091648a458c997032b61948796195e30e661b0bfd97f12fa25938bc7196332ea3b507978f2e0bdc14d052d065122a23990906121a243e1dc490d996032ba65647c88ff01e6a4e90b1f8e4d13c02dac9eb120d267a1960c5198c831b263b4c92189e312861e4c5c18a032426284c9d18d131446420c4f853d0a7c179072901eb081613d4ca59228⟩,
⟨1163,0xf805f02dc13208b03c01c006e01c,38,0x914895232b61b40caf0a4d2ff65950b2999630ca265d476a0f2f24483cb83b88b6b32c06574cac8f911fe0628ca2a13a4282e1960b1f93d6241a486cc6898a20a7a14f82f21228⟩,
⟨491,0x4582000c2037,66,0x24906fe24522ae061a195b119a4694caf183b115645f4cb18f661ebe65d4236046f12803b887730ee30d963b68b2916562caa07b82459454244256a4ba60414081613d4c6898b83144628029e94170a7c19600f5921a243e48643b8921b16d66580cae99591f223fc0ca592281e6a17909d2163f27ac48347268e52⟩,
⟨494,0x1f80f004582000fe07a03081780b803e,21,0xe871cf22e846e98b0316d64f5890699601dc461b0c3999751ebe3b8c7268e5232ba65647c88ff0⟩,
⟨1044,0x34dc10006c02dc14009c04c822c074031,13,0x80723f02108205847d329648a09d2163f27ac483455c121f⟩,
⟨494,0x7e03e41e00be04582000fe061,69,0x48f186808b08d282e40752102c21a889523f053a876d037c100e2e9019c084f154a139036d8414159e07b835f06b50ee2652c90213a4272c19c45b58ee22f1c5ec4be5986c32ea1a6090389cf2432486890f920c245048a4cad995e32c63b983400f5f1dc63934cae99591f223fc029f964f2c7e5d304ec81eb27ac48342f20e52⟩,
⟨1163,0x7f83e81f20f007082f816e0a904c822c0c2030,40,0x4da127417216df081610d4b1511f829d43b68ca5853f0bc848109d213961dc45e38bd899751dc66574cac8f911fe01a60903920c2450593cb1f93d6241a48a4cad995e32c63b9872695d0⟩,
⟨562,0xda76a7028012808e04401f20f607903c01c20b804581f40c203a01800a403e01d,23,0xb081190409112a57603500c340db00c1042783220ee22daccae99591f223fc0b27963f27ac4834914995b⟩,
⟨562,0x3fc1f80f9078038417c0b704c822c0c203a,53,0x6db154a08d05d082e41ea4102c21a848b23f053a876d0807046410503b88b6b329648109d213961dc45e38bd897cb2fc85fecc3619750d30481c90612282452656ccaf19631dcc1a007af8ee31c9a6574cac8f911fe014fcb27963f27ac48342f215d0⟩,
⟨494,0x3f01f20f005f022c100061,52,0x9de081c35d00001a8a036027004ac0c0619bc35802321ecc07b83400f5f06441dc4338853f0bc82dacbe597d132ea3b8ccae99591f223fc034c1207139e486490d121f241848a0b27963f2e9827640f593d6241a48a4cad995e32c63b987268e52⟩,
⟨494,0x1f20f005f022c100061,36,0x2ec85814c9b99302b985740c6718cd28b85150a2f17982c4807b84e7995b32bc658c773121a243e486490d93a41c9a483091413961ca4593cb1f974c13b207ac9eb120d⟩,
⟨519,0x2000fd07c83c41b00be05c02dc14008b,12,0x2b986334bb2945c28a85178bcc1624243658fc9eb120d⟩,
⟨562,0xf907903c41d20e105f0264116070,25,0x134722a251507b7120131a461ecc4698972eec5aa876d121b32ba65647c88ff02748483091413962c9e58fc9eb120d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1076,0x6c881fc0f907883a01b00c905c02a013c08b032018403a011,21,0x196132e01a9021a0464109e1a60403922932b66578783196332ba65647c88ff00ce22dac9eb120d⟩,
⟨1163,0x7f03e41ee0be05b822c100061,81,0x41209d032e45730ae730d85f2c7af8f6632ea65b021a0de228c45a0cb2c16751d80553cabd156d29145a5c7b7147a26ea3a3891391512630642cc9098df2b9864c0c8c987b3176625cc97192d325664a8c97840b2bd447f49a3949f2c4e51507c282322b9a5e2c90d121b32b23e447f8194b1c9a19c429f85e416d6481c10381ee2c9e4e58906174c13b207ac91413a41ca458fc9eb120d⟩,
⟨1269,0x2660f8069831010007d03c41d00a80538240116089,7,0x55b4a640f6e1f103fc090d121b⟩,
⟨1626,0x22d11088743e010007e03e81e80f107703a01c20d806b0250116061,16,0x2de64cb89e896752ed2396c72d152b2af655c8ac0920d2432488890d9914⟩,
⟨1630,0x88443a0f407903b41cc0dc06d03601ac094,4,0x265659d4b799753⟩,
⟨1269,0x3f81f20f607883a017c0b704c822c0c2036,66,0x672162319425e40bb497090cbc5b74730157a250e5b64aa7865a1f1851f48d284f526d8489c4e71151263047f4c90991431d06350c98191931da6364c5a987b3176631cc4b9347293e589cacf192e325a64acc95192f28a85c787c28ff0243447d4911121b328c081cb27939624185d304ec9228274858fc9eb120d⟩,
⟨1163,0x3f81f20be05b822c100061,37,0xf6e240245449a3987b311a625ca2e15da2f145c68b99170904645aa876d04f50916486ccae99591f223fc09d20e4d241848a09cb0e522c9e58fcba609d903d64f5890681ee⟩,
⟨1269,0xf907b03c41d20e105f0264116070,29,0xf6e240245449a3987b311a625ca2e15da2f145c68b99170904645aa876d121b32ba65647c88ff02748483091413962c9e58fc9eb120d⟩,
⟨1626,0x39c0f307883981c20d806402dc13c08b03c018403a011,12,0xd3010bc914975c2eb6309cbc8176932ba65647c88ff0⟩,
⟨1633,0x7f83f01f20f407903c41d00e106d03601ac0be05b8250116061,21,0x157a0cbc396c73015b5244a486cc959921325a56b0c98193c32545c78b27963f27ac4834ae8121f⟩,
⟨1163,0x1f20be05b822c100061,67,0x5210b2f16ef2d8c58b0a3117302b685c1833097530cb446947c4136c081656b04e71151263047f4c8598d4327864c0c7698b5318e625c9a3949f2c4e5678c97192b325464bca2a171e1f0a13d4ae8048b040e481c7f8121a243e486cca58f35274839349061228272c14fcb27963f2e9827640f593d6241a179072901ee⟩,
⟨494,0xf905f022c100061,58,0x10f836d058607f065d0d01186a0000b6316d92d2e34ec0d9040b2ad247f476016270d0651507af97b11f0a5178cba8ede32d8658ccaf195c32b6273c24581ee240814fc7f8121a243e486419107712436652c2f213a41c9a483091413961ca4593cb1f974c13b207ac9eb120d⟩,
⟨1163,0x353a0f107083440a002000e8044010007,12,0x43e0db40fe0cba1a025b18b6c97b132ea65b0cb1995e⟩,
⟨1129,0x7c83c41d00d806402d811606101f00d803a011,49,0xd500c1013801a3841206da32e8585848b3270648055c94e411881f7045588c504dc08d823480000586123c04f04a206441dc4b1f994b24505d304ec97b12f9665d4cb61963186a19c45b593d6241a1a08caf195b139e486490d121f⟩,
⟨1626,0x1b50d4e89981f20f1074026412208b,13,0xe7e1d145da8bcc0f1423fa593cb1f974c27ac4834cb1995e⟩,
⟨1633,0x6d4353a21d0fe03e41ea0f107403841b00c9045818407c01d,25,0x16cb2c8a32905858ec017402e003418e7e1ebe5da8bcc11f42444486c5b5964f2c7e4f58906996c32c61a08caf1697⟩,
⟨1129,0x1f20f105e02d813208b03c018407c036,52,0x9d610489920cba29262c2c9cf992131be62ecc96992b2ad25750af506612ac65a5c33884690bdc102c32d15952f964878cba8ede32d85e40cb1997132bc6570cad89cf2434487c90c921b16d6652c9d20e4d241848a0b27963f2e9827649eb120d⟩,
⟨1626,0x353a1fc0f803e41e20e8070834011606102800f803a011,26,0x6a8062c09c00d981a3841206da32e87600b0b2af41dc490d964f2c7e19c45b593d6241a1a08be5981932ea65b0cb1995e⟩,
⟨1163,0xd3783e41e20e8070836016e08b03080f803a011,25,0x1f2186a122cb4b865a09366484c9b992d32560000ae5009e32c66578cad83220ee2486cb27963f0ce22dac9eb120d⟩,
⟨1626,0x353a0fe07c83c41d00e105b826411606101f007c03a011,42,0x5858cba1a76104811604e003e610506a8038c324264dc21706be0cbe5f44be597b103f464b4c958f6632ea0000ae5196c013c658ccaf03220ee24e58b27963f0d0819c45b593d6241a122c9061228⟩,
⟨493,0x3593a6e08003f81f20f107403601a00b7050026411606101f007c03a011,32,0x732225476281ed03e60820abd84140718648421706be2fa25f2cbd881fa325a3d98cba80002b9465b004f196306441dc490d86840ce22dac9eb120d⟩,
⟨1633,0x6c8c4520f907883a01a008b04001b80c2011,48,0x22bc4694403884f0d48625c2158c34161861ccc97842f1ecc65d4ae5196c24363e447f806710cb407b434c12292878122c2f704a22b6e11a45e90b6b1e6a2c640f7164f272c58fc906174c13b207ac9eb120d24503948c5c98f0⟩,
⟨1067,0xdd5eb23539a6e0e706a033010007f03c41d00e10680264116072030807c03a011,19,0x45788d28807109e1a902158c34085e486c7c88ff0241848a09cb163f0ce22dac9eb120d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1076,0x1b4ed9107c01f20f1074034019208b0400184060011,48,0x92c10dc68017ae2ad85fe0bae86d51d1c213c21a0807086c1dc490d9960274819c40f68698245250f024585ee094456dc2348bd216d63cd458c81ee2c9e4e58b1f920c2e9827640f593d6241a48a0729178e32ba65647c88ff0⟩,
⟨1076,0xda76c883e00f907883a01a008b0400184060011,63,0x2b983400ab209622a942720f520daa1ac821717f930ce5f18c3017cc30da3d94bd797ac2f565ec4353848f186810d03b8996932c06574cac8f911fe01a10338865a0d3048a4245920c245050f02f704a22b6e11a45e90b6b1e6a2c640f70e521d8a55ec760157a2436593cb1f974c13b207ac9eb120d⟩,
⟨1079,0x11107f022c0c203e01d807c03a011,13,0x42e2f8c5f307b297ac2f565ec4cb4996032ba65647c88ff0⟩,
⟨1645,0xdeb6d3b5901fc0f804702200f9078838411607f030814007c03b00f8074022008,26,0xb210cb91ebc0db4566821f30e2619c0fd17cf2f9a0000217009a06441dc490d963f27ac4834cb4996032ba65647c88ff0⟩,
⟨1645,0xdeb6d3b5901fc0f803e41e208b04001b80c205001d807c022008,39,0x73029901fa09de0e3858317b22f9861b4be2866d0d7c3d943b8996932c06574cac8f911fe0179030184370bdc1288ba609d92b6e11a45e90b6b03d6394879a963f27ac483458c81ee⟩,
⟨493,0x8a43f21f007c83c41d00d004582000c2011,63,0x4d34a6293781284314832f866d091e0b9061a115e2412201c2320414086865c0cb0842b326e625cc95992f27481a1032d01ed0d3048a4a1e048b0bdc1288adb846917a42dac79a8b1903dc4e5890612281ca462e4c78178e1e0c1984762957b2c9e58fcba609d903d64f58906921b32ba65647c88ff0⟩,
⟨493,0x4521f007c83c41d00d004582000c2011,31,0x5d58bb515ba2bd407b4bc7066132ba65647c88ff027484830914046917a42dac58c81ee1ca43cd4762957b2c9e58fcba609d903d64f58906921b⟩,
⟨1067,0x45010007c83a01b00bf05c02dc140099,7,0x4c609bc134b2e3c57a8c969895⟩,
⟨1076,0x4521f807c83a01c20d805c02dc116078,13,0x17562ed456e8af50f2632ba65647c88ff02c9e58fc9eb120d⟩,
⟨1633,0x330116080030814009203e018007c03a011,24,0x82432e427219630daa65b0bfc97c632ea5ebcbd617b10d4e1dc4cac8f911fe048a025106840ce22dac9eb120d⟩,
⟨1645,0x3590110067033011605000f8074022008,9,0x21f06da0eac65c8d000ee265647c88ff0⟩,
⟨493,0x3e41e20e804582000c2011,50,0x21717d12f963d98cba996c32c619b421b84140cc20b0c61a16c62db25a5c69d81ed324210ac32d06982452122c1910f911fe04e909061228272c593ca1e15b708d22f485b58b192c7e07b834205ee09445d304ec81eb27ac48347290f35⟩,
⟨493,0x1f20f104582000c2011,21,0x45f08c8201cbad99752eda5d94b550eda1dba3adc0f68b6b27ac4834cae99591f223fc07268e52⟩,
⟨493,0xf9078822c100061,33,0xf262eec10acc96188d31166228900840b03da11a4cae99591f223fc0ca58f352748483091413961ca4593cba609d903d62c645e901ee2c7e2dac9eb120d⟩,
⟨1079,0x4500f904582000d006102480ec062008,50,0xb6716141ebe3b3065c86af2b9a0af04a10c520cbe14f4c509939245017909cb164f2e98276458c8bd216d63c18c0619751dc66574cac8f911fe01a60a1e09cf03d6486490d121f2c7e4f5890681ee2452656ccaf19631dcc07b47268e52⟩,
⟨1129,0x1f208b04001a00ce061028013c092029,45,0xc5215780ae8688830616326030c3986be0d3050f09148f662b6e273c0f59219243458fc0f7084f058c2ae0421030416d64f5890683222fc865d47718ee232ba65647c88ff0243e656ccaf19631dcc07b47268e52⟩,
⟨1079,0x1f20e9048822c100061,65,0x13a9244c4bcc5c015cd2ec639e474904691a0032e4988130e1a7648acc8b188b086e2ae042102c6060830d0b588eb7064447d08fa921b16d6658077117e432ea3b8cadb81ee100e47e8bc7195d32b23e447f809cf2432486890f920c24504e58b27963f2e9827640f593d6241a656ccaf19631dcc07b47268e52⟩,
⟨1076,0xf9048822c100061,59,0xaf0629065f197219549870e5a10be0b18c97922b186810d0c459200085610dc40391fa064447d08fa921b1e6a4e909061228272c593cba609d916325e38c0619751dc66574cac8f911fe01a60a1e09cf03d6486490d121f2c7e4f5890681ee2452656ccaf19631dcc07b47268e52⟩,
⟨493,0x7c822c100061,58,0x2478c3404da4694172043529d43b68403884f0d4811f4338842e0bdc102c21a0f660d3056dca1e09cf2452656ccaf17d12f965ec4bc7196332ea3b887730ee303da2c640f7164f2434487c90c8b6b2c7e6574cac8f911fe0652c79a8e4d24185d304ec81eb27ac48349140e52⟩,
⟨494,0xdd5eb201e20e105b826412008b030812407c01d,42,0x29a131807104d1c0fd145100003d98301809a085c6348c4b889531e409b811b042f0ee2486c9d213962f625f2cbe899750d30481c906164e2c7e4f58906922932b6657824782c30816652c9140322⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨494,0x1babd6403c81e20e807082dc152099045818409203e,47,0x55c865c96e00472340024394ac082a62809bc13740a68648ca0b86520a7a194432b065803dc486ccac8f911fe017909d217b12fa265d434c120724185938914995b32bc123c161840b23f64e58b1f93d6241a652c9140322⟩,
⟨494,0xdd5eb201e40f1074038416e0a904c822c0c2049,25,0x53f04682c640f702c3081647ec191194b0bc84e58bd897cb32ea1a60903920c24505938b1f93d6241a48a4cad995e⟩,
⟨566,0x6f5c1160680308124052011,6,0x222048f0ee22dac9eb120d⟩,
⟨622,0xd3704a011606801f80a403e008,11,0x1e5844a82870d601a804a0163f109e2dac9eb120d⟩,
⟨1070,0x1b4e0a4047811606802d01600a004901f007c034008,12,0x3fe0e20104800005740148191077132ba65647c88ff0⟩,
⟨494,0xe804582000c2049,79,0x2e907460d271ebe39f421712fa23fe32e430182bc0828314036a865f04dc3b00abd1922311819c4342120126280f3c2058236058c213c4038c7c03dc0c883b8921b16d6652c2f213962fa25f90bfd980c30d865d479719701e585e3834c1207139e486490d121f241848a0b270ed41c9a3948cb0195d32b23e447f8163f2e9827640f593d6241a48a4cad995e32c63cbc0f68f35⟩,
⟨1033,0xce803c81e20e10648264116010,16,0x259a6224c9198e124021024205921b32964830914164e2c7e4f589069697⟩,
⟨1071,0xe804582000c203e,64,0x1a001054ab6053432463a483288656050c19c43ce86d50ee2486c9d213962fa25f90bfd99751e5c1a60903884f08c82dac161040924520c88403920a186807b8cb80f2c2f1c483091409cf2432486890f964e1da83934729196032ba65647c88ff02c7e5d304ec81eb27ac4834cad995e32c63cbc0f68f35⟩,
⟨494,0x74022c100061,49,0x53f04682c6421782c20812201c9050c3403dc0c882f217b12f9665d479719701e585e3834c1207139e486490d121f241848a0b270ed41c9a3948cb0195d32b23e447f8163f2e9827640f593d6241a48a4cad995e32c63cbc0f68f35⟩,
⟨491,0x22c100061,84,0x1ecc488c5668d001ebe30f8650042e1972180c15e0414324463b462806d531186224c44065f0ce21a109009314079e102c1370236058c213c61a08072d5a545c75b81ee0d30481c4e7922932e0656c796195e30e661b0c0617fb2fc85f44b27178e32c665d476a0f2f1e5c07b49cb120c2e9827640f58e4d0bc8394890d121f24320c883b8921b16d658fc9eb120d32c06574cac8f911fe0652c9140f35⟩,
⟨493,0x1b4e08003c41d20d8064026412208b04000f805201f,52,0xa6813bc98c06031bd24d1c20a0e3628a80bf8c8518d131285f90be8988b3118622861a195b32ea480498a195e1e5c3910cb1977a32d40c883b8921b32c06574cac8f911fe03cd44ec95a91d6e14fc2f212041c744b1cb1f92211c9207ac9eb120d⟩,
⟨494,0x7c83c41d20e105f0264116070,3,0x5e2c11904f5⟩,
⟨562,0x6df41e20e904c822c100072,14,0xf70ded1df06574cac8f911fe03cd49108e4903d64f589068ef4⟩,
⟨562,0x36fa0f10748264116080,10,0xbbb8f2c1e0c3c0c119195d32b23e447f80f35⟩,
⟨493,0x1e20e9064026412208b04000f805201f,16,0x3da59389060e4432e065ac119163f27ac4834cae99591f223fc091401eb⟩,
⟨564,0x6d381e20e904c0244116037,14,0x2dc8a472ef45e505b593d6241a6580cae99591f223fc02b79228⟩,
⟨493,0x1e20e9064024411608001f00a403e008,30,0x107027d0000138408302582fc85ef8cba996132e008d02b781ed064458fccae99591f223fc091415a913c0276472481eb16d64f589068eb7⟩,
⟨564,0x1e0098048822c06e029,17,0x195b148e6578bc719631dcc20e82cb056f16d64f58906995d32b23e447f81228⟩,
⟨566,0x34de0f004580dc052008,5,0x1963054a6578782195b⟩,
⟨622,0x37afb4e04581a00c004901f00ec05202400f8074020008,37,0x182c192412b0bd300d40078059c06c01c7000013d010705251cf209f414703220ee26580cae99591f223fc04f017cb2fa219c441502992fc82dac4c189d91c924f589068603⟩,
⟨700,0x1ac8078038411608003801a009203e014807c020008,49,0x130e197238341bb0de209580d00270826e0c0610503388299240814fcbf217cb2c9e65d47710ed41dc61dc45b5996032ba65647c88ff01e6a38e8ad492210d821790963963f245208d890602340816652c91409d91c9207ac9eb120d⟩,
⟨564,0x6c881e00c804582000d003e014807c020008,41,0x53f0ce21b3c36a8f2e2fee65d4bf017e4060a258c15e0c3432bc3910cb183220ee258fccb4996032ba65647c88ff01e6a48844f00b6b111e179011a040b329648a011b09d91c9207ac9eb120d⟩,
⟨493,0xe9064022c10003e014807c020008,20,0x5325f904b199751dcc65b011a023603da102c7f8194b2450276472481eb27ac48344478eb7⟩,
⟨700,0xe90458200052011,24,0x1dba3cb8cba84422fc80bb0191077116d66580cae99591f223fc0ca5194b24503cd44ec8e4903d64f589068eb7⟩,
⟨493,0x3a411608001f00a403e008,10,0x11b16ab07ea07b415e09d91c9207ac9eb120d⟩,
⟨886,0xe8064822c100010,21,0xf2f32c647f8caf12e207e80ff41fa840b1f223fc0b1f994b24503cd44ec8e4903d64f589068c83⟩,
⟨1013,0x69bc11608001f00c0052008,24,0xce214fc36a82f52ff665d4cb619632c9c657811b0e4332b60c883b8963f244227804ec8e4903d62dac9eb120d⟩,
⟨1033,0x6c8f4dc08b04000a403e011,19,0x14fc17a842c32ea1b48797996c06441dc479a922113c0276472481eb08c82dac9eb120d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨1070,0x6f5f4dc08b04000f8052011,18,0x44a88b408821b2436a97fb2fc81dc4ca5922813c0276472481eb08c82dac9eb120d⟩,
⟨1071,0x380100070822c0c003d,14,0xa08865828a819c457b921b16d658fc9140e3a244239249eb120d⟩,
⟨1076,0x674025011807c838413c08b04000a4038011,16,0x805bc29f85ee06442dac79a89d9244239240f584a22c9e58fc9eb120d⟩,
⟨558,0x32411608001f00a403e008,66,0x5d18de21ebc09d471a945e09c24e58117026b08683b00abd169711180bb0bdd17e02fee5fd836a842f32166484c69192e325a64bc90e16a22c9e65c0797196132ea10b87220f06081248a41fa846406ec0c883b8921b2c7e65a4cb0195d32b23e447f812281e6a56a491089e013b239240f58b6b27ac483436081ed⟩,
⟨1033,0xd37022c10004901f00f0052011,21,0x2ec2fc02188bfb99750daa10b823203220ee26574cac8f911fe027804ec8e4903d62dac9eb120d⟩,
⟨564,0x1b22078022c10003e014807c020008,10,0x42f823432ba656461a195e32c608b87c88ff0⟩,
⟨622,0x1b22080022c10003e014807c03a008,65,0x26e08281e8014c8ba430d85f90cb80f5f32ea3b00b120c7c1df03cb8abd145414a06488c68992c1bc46230c450e0e24024c5011a120c148e103c20584090ce21a1090d8b6b2c7e6580ca592281e6a38e84ec95a9244239249eb120d111e07b4bc70f061c886574cac81eb186808b87c88ff02452656ccaf1963⟩,
⟨622,0xd91040011608001f00a403e008,39,0x23ec2320242081613aca148a470ca614509071204282214fc32c026e23e81dc490d963f329648a071d122113c027647248b6b27ac4834bc70e4432ba65647c88ff003d6656ccaf1963⟩,
⟨564,0x6c8811608001f00a403e008,33,0x44205d608d063e0ec92c9c593c1370c3432bc3910783196306441dc4b1f995d32b23e447f8194a329648a079a89e013b239240f58b6b27ac4834447822e⟩,
⟨622,0x6f5c19008b04000f8052011,10,0x181042e08c80c885b589d91c9207ac9eb120d⟩,
⟨1044,0x3647a6f07c83a012208b03000a403e008,26,0x906026b2b941960c96120f31144804971164f046c390c3b8963f245056a491089e013b239245b593d6241a5ef8cba996c⟩,
⟨1071,0x6c8c4ce19108003e41d00e1050022c03e008,19,0x483013595ca0cb064b0907988a0ee248a0ad4922113c027645b593d6241a5ef8cba996c⟩,
⟨1076,0xd91e9b81e008b01b80a4020008,11,0x65781f78f0812c60a947730ff0111e5f90cba996c⟩,
⟨1077,0xd91899c2000f907883a01c20a0048822c03e008,2,0x900842f⟩,
⟨1079,0x6d4364626708003e41e20e806c028011606802680f807803b014807c03a008,28,0x1d260a38ad604e11ecc12b032e0679327864c07af992a28bc572890f8771243658fc9eb120d13b256a491097cb2fc865d4cb60603⟩,
⟨1079,0x1b50d91eb204ce10007c83c41d00d1050024411606802480f807803b014807c03a008,18,0x10a0000057405546d804371a0032e4988930f1a760c88cac8f911fe06030cba996c⟩,
⟨1079,0x6c8c2000f9074022c0c003e014807c020008,53,0x65c1ecc3d7cae796242c4e5150c68992c31186228c44122b086e2ae0421093e0ca465c442e82ff148e3bec1fe8dfe1be6391421a921f064447d08fa921b1f223fc05b5963f1c7456a491083f6245265d4cb604340828102cca5922813b239249eb120d⟩,
⟨493,0x11608001f00a403e008,21,0x1652086e10d020a040b04dc65d4797996c046808b80f6963f329648a079a89d91c9207ac9eb120d⟩,
⟨558,0x1b23d6403c41d00a004f826412208b04001c807c03b,46,0x5868d11159e34007498f66262265c4ae695d01e2c48ac77d95f4311664b06ff1627314e62989060f84240c481c8fa11f5243665647c88ff0245038e8ad4987332ea5948b1f8f5f242839240f593d6241a3cbc79a996c⟩,
⟨564,0x34dc11807c83c41d0098048822c0c0008,20,0x311a4804af00db01bfc5cc810c8a470ade3fc01910771245038e84ec8e492ca458fc9eb120d⟩,
⟨558,0x3647a6e07883a011608001f00a4020008,38,0x1170df31c8a483090382341570210836a8af01ebe485034c03f624523fc090f87712b5227804ec8e4903d62dac0f6840b329648a0bdf17fb32ea65b0b29163f27ac48347978f35⟩,
⟨558,0x1b2307883a011608001f00a4020008,27,0x15bc132920c2b9464b0c45120132bc390ccad822e0ee256a44f009d91c9207ac5b5840b329648a0b29163f27ac48347978f35⟩,
⟨558,0xd9183c411608001f00a4020008,33,0x15da1b60623410c92010ade37f8b8d17322e1208c8bbb822e2ca43fc019107712c7e38e84ec8e4903d64f58906840b329648a0cb58f2f1e6a5ef8cba996c⟩,
⟨558,0x6c8c11608001f00a4020008,8,0x86808d811709d91c9207ac9eb120d⟩,
⟨558,0x11608001f00a4020008,39,0x258c47d0ec91e5c5940b27164f240e483034c0a472452656ccaf0e441e0c5e38cb1822e081658fccb0195d32b23e447f8194b24503cd4ad489e013b239240f58b6b27ac483444781ed⟩,
⟨4,0x8b04000f8052008,57,0x2420a68035c7bc8004325415bc90e12072fc05a88bfb8c340daa10245780f5e11f6657890a164f1c88658c797196c242a65d434c042e24520fd415e0464094408b80f6921a06441dc4b1f996932c06574cac8f911fe048a079a95a9244227804ec8e4903d62dac9eb120d⟩,
⟨493,0x364408b04000fc052011,54,0x2b7920c082648487970ed22fee5ef07b2997508845f80bf117e405d248543cb0698112a48a4cad995e1c88658c191077132d26580cae99591f223fc0ca5194b24503cd471d09e0128058fc4fa09e311b21ab45b5852e0f902764ad48e4903d64f5890682bc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨493,0x8b04000a4022008,35,0x390c9060895240e1e5834c056f04f6117817a97e432ea1b48797996c03da0c883b892281e6a27804a0163f13c623643568b6b0f9000104ec95a91c9207ac9eb120d⟩,
⟨558,0x1280458200052008,23,0xc0844a83760f2c3adc13d8299064427804a0163f13c623645b587c800082764ad48e4903d64f5890681ed⟩,
⟨4,0x458200052008,39,0x481c9060698148e48a4cad995e1c885e38cb196561e5c65b07b299752fc808b820581ed0d5a27d00020b6b2c7e65a4cb0195d32b23e447f8194b24503cd44ec95a91c9207ac9eb120d⟩,
⟨4,0x22c100029,40,0x268e51508a8964f31a26250797988c3114658c895920c32bc4b88205856f07e80ff416882c4058c0b90002032223e847d490d8f911fe058fcca592281e6a38e84ec92211c9207ac9eb120d⟩,
⟨493,0x200099048822c110080,30,0x40391701c864dd8906114f22a24d1ca4f98b831285150c45113322564810963921923e847d490d963f245038e89108e4903d64f589068004⟩,
⟨558,0x36460980458200020009,20,0x2d5e0dd8bc80c3532bc0fcc1fa02c50ade0c887c88ff02450276472481eb27ac48347978f35⟩,
⟨558,0x1b230458200020009,30,0x8be151a100e62e06ff0e43311a6228b27912b03da4b1c1170f2f1fe047d08fa921b2c7e3cd4ad48e4903d64f5890680040816652c91402e4⟩,
⟨558,0x458200020009,38,0x8b8134426ec454489498b81ef64830c450807148e44accad92e232bc3910bc71963045c0b908fa11f5243658fccae99591f223fc071d09d91c9207ac9eb120d0008102cca59228⟩,
⟨562,0x6c8b4dc099048822c110080,48,0x12a4293447d11291e3e3b3cb28120c22f83bec7220f062f1c6580cae99591f223fc09140f35244227805e981ed311a62e0c45080700081ab434c1229240c6290c44112b23e84b1c90d91f52c7e56a44ec8e4903d62dac9eb120d⟩,
⟨562,0x34dc099048822c110080,32,0x23025df8ae289522cac1b487978232100e48a43b88f3513b256a49108e4903d600105e981ed16d66234c5c188a225647d0963963f27ac483490d91f5⟩,
⟨493,0x99048822c110080,14,0x52d997132bc390ccae195b046407b4b1f89d91c9207ac9eb120d⟩,
⟨562,0xe804c822c100010,62,0x6880d1f15c8335c33c8d01197431a4988130e1a763b989158f5f086a10bca2f11f423ea486c1170f04186a466c7978f350d30481c90615a9102c487c90c921a0ce2194852d997132b8390c4ec92211c9207ac963963f16d64f58906985232ea65b0cb1995e32b6201c8cd01ed0816652c9140004⟩,
⟨564,0x1ac904001f407c03c01d808003a01a,9,0x4ac0cf613806a8066f2f9665d4cb61963⟩,
⟨493,0x4c822c100010,65,0x17642c8864dcae615c5319c6334a2e14542f3058907af82340c062ae446707dc11a622bc76f02320daa5fec356867132ea1a603290f2f32d8481c52d9963241865c4caf0e4332b8656c40b0807233407b4963921a243e48643b8921b2c7e3cd471d15a9244227804ec8e4903d62dac9eb120d0008102cca59228⟩,
⟨562,0x1ac908003f41f20d8050022c0c0054,20,0x1ab464dcc9815d02b8a6338c66945c28a85e60b12121b2c7e38e8ad492211c924f589068e45⟩,
⟨562,0x1ac9080022c100010,57,0xf6f225661ecc46992f2b923d98bb50a121cfc39b46e102321aa016f061a96af1dbc176010c91f730e65ef8cb8826532ea4b885238efb1e5e65b07228f082f20658c7f8032223e847d43b8921b2c7e3cd4ad489e013b239240f58b6b27ac4834205994b045c15bc0f69228⟩,
⟨558,0x80022c100010,70,0x3d70e6d0a4a14cc6800b9f04b84c407730f5f0ca648ac9009624268e62346dd145c1e4817086d8021930d85ef8cba92e21df05d706ff178e2f2a5e2cbc517712ed25c68b990f032e12291c1fa195b32bc08c819111f423ea1dc490d963f32ba65647c88ff01e6a38e891089e013b239240f58b6b27ac4834205994b045c15bc0f69228⟩,
⟨562,0x79822c100010,24,0xb3e1b4877c0dfe2f1c5e54781877116d658fccae99591f223fc079a89d91c9207ac9eb120d0ade07b4914022e⟩,
⟨493,0x22c100010,18,0xb2785ba1c86291c119022e0ade07b42058b6b2c7e652c91409d91c9207ac9eb120d⟩,
⟨558,0x808384116080,30,0x36a97fb13e82bc023f99751ecc3d7c76a0f2e2ca25940b27164f0ee258fccb0195d32b23e447f80f3513c0276472481eb16d64f5890681ed⟩,
⟨558,0x404116080,20,0x8fe3b183690f2f32d437f86f98dff045c3fc03b88b6b2c7e3cd44ec8e4903d64f5890681ed⟩,
⟨562,0x1c008b04000c4036019,37,0xd3c07221374172861004b01b042be8db0058210802f203220ee26574cac8f91245027804ec8e4924525ef8be8997532d837fc7f809402c7e2dac9eb120d08fa07b472181eb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨566,0xe00458200076018,40,0x14a2527cb138f791f084da490a8698084e14fc2b7921a0ee2486cb1f922813b256a49108e4927ac483425101ed045c48a4cba996c2a383cbc79a8efb1be637f84038e43000837fc7f801eb⟩,
⟨562,0x70022c100031,30,0x1c402e50a281b042be8db0046410802f2023608fa2500191077116d658fc4ec8e4927ac48340f692291c865ef8be8997532d837fc7f801eb⟩,
⟨566,0x70022c100019,27,0x139436a82580d5a15f46d802c1084017901910771245027804ec8e4916d64f5890681ed2f7c5feccba996c1bfe3fc00f58232⟩,
⟨562,0x380116080,43,0x53a0b138f661c183e104fa06980daa10b033886840a7e15bc11b02322ff665d440392291e5e65b06ff0e431bfe3fc03b8921b2c7e48a079a95a9244227804ec8e4903d62dac9eb120d000812880f6822e⟩,
⟨566,0xce88264116080,31,0x4e78c5d91f629d43cbc790179032c665c4caf195c32b62018914921b1e6a38e8ad48e4903d6001025101ed045c483091413962c7e4f589068232⟩,
⟨622,0x458200060018,54,0xa2a12ac1f0a10a0a750f1f100e656ccaf19702f1c658c797196132d85eb8cba97f82ff61b543568698046c481c3389396241814fc2b78771243658fccb0195d32b23e447f812281e6a38e8ad4922113c0276472481eb16d64f589068004094407b41170232⟩,
⟨700,0x45820006001f,32,0x11f60908a1484eb241c194ca0886580a2809b035691f40ee2486cb1f92281c7448844f009d91c9207ac5b593d6241a08b811905e4058209b819101ed⟩,
⟨886,0x14008b04000f806001c,51,0x657878e195b100c48a431d8f260a6836c01210420325823ecc679429284a5150275920e282e194c32c11f40ee2486cb1f995d32b23e447f812281e6a38e8ad4922113c0276472481eb16d64f589068004094408b811902c104dc0c880f682bc⟩,
⟨886,0xa0045820007c030,32,0x1cc102833f049e0908210196c2f745f18cba97f72fec5fec47b84db0d080dd83b8922813c0276472481eb16d64f5890685e4058209b819101ed⟩,
⟨1011,0x8b04000fc03a019,25,0x62006740cc01b617c606165efcbdc97b804b8136c3b889e005820c880f689e311b227645b5852e1c9207ac9eb120d⟩,
⟨886,0x50022c100030,48,0x2b865be4797196c32ea64b0bdf18cf04845094a2a1343269613ac90714170ca619601f9852e06ec47d03b8921b2c7e6580cae99591f223fc09140f351c7456a491089e013b239240f58b6b27ac48341170232058209b819101ed⟩,
⟨622,0x22c100030,28,0x32d865d4cb197fb32bc1b54cad83f30ce248a432c0698282248541bb02bc04dc1dc4b1f922813c0276472481eb16d64f589068232⟩,
⟨700,0x1bd7050822c100019,33,0x62f32bc025ccad80002452081434c024204b0108017397cb2f7c1dc44f009d91c9207ac5b585e405820c880f6921509b61960a0882322c7e4f589069228⟩,
⟨700,0x50822c100019,45,0x3882f9807e8bdc00000a2809ac0b906030d302ae0914995b32bc658ccb6197505781960a089215243e1dc491409e013b239240f58232128058fc46688ab08d8486490d046f04dc2dac9eb120d0bc80b0419101ed⟩,
⟨886,0x11608001d807c03a019,22,0x20b17c62f985ee4bdc026b0ee248a04f009d91c9207ac4a0026e2c7e2dac9eb120d0bc80b0419101ed⟩,
⟨886,0x1baa045820003a019,55,0x45f47b698b830f2629890b144a2a045c48b5114ea1c181a601bb0ab8100e48a4cad995e32e05e38cb18edd1e5c6584cb6121f24366580cae99591f223fc079a95a91c9207ac00204a2045c08c823f88cd115611b090c921a08de09b80f68b6b27ac48342f20684⟩,
⟨831,0x45820003a019,47,0x3830a73816f100e48a4cad995e1dcc3cbc317833f012e01cc00002051b60093c121042005ce5f2cbdf197506ec136c3420771243658fc79a95a913c0276472481eb00081288117047f04dc2dac9eb120d0bc80b0419101ed⟩,
⟨886,0xd37022c100019,38,0x7b6947822e029504a9080724523fc05b589d92b52001025101ed04dc17909a2065323e86348c3c98b8319e5150a0b8658067e48a015e0e3a2c7e488472481eb27ac483490d822e⟩,
⟨700,0x22c100019,39,0x3cbcae199631e4865786fc995b06ec64b0c6918cf284a51509a1934b241c505c3298658067e0af08fa121b2c7e6574cac8f911fe048a079a8e3a2b52488472481eb27ac48341170232⟩,
⟨831,0x69bc116080,52,0xfb84e7846718bb157264bc21391f62b9465d47640f2f32d85e40cb1995e1e08656c90d121f24321dc490d8f351c74276400204a208fe11bc236026e16d607b429f9221272c58fc34c1207241808c8ad48e4903d64f58906822e046c15bc15e1228⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨4,0x116080,50,0xa2a12ac086c3e14a7519702f1c3b747728f2e32c265b0cba842c100e0cfc34c1207046c4e58906053f0ade0af023f826e046408b825101ed0008278091095a913b238e872481eb1e6a486c5b5963f27ac4834cb0195d32b23e447f81228⟩,
⟨491,0xd37099c4620f907903601700a90500264116078,26,0x47d0eda1e3e2048b121347293e5150910921b32c06574cac8f911fe03dac5880a9d12a00010b1f8b6b27ac4834c69088f⟩,
⟨491,0x1a6e11883e41e40d805b82a4140099048022c0f001d,40,0x2b6e51787b286d92f6209b4172115e1db42ea86988bad2e9839240f58771243665a4cb0195d32b23e447f8194b24502c4054e895000082dacad5189731761a6090318a92c7e4f589069229⟩,
⟨493,0x9981f20e806c02dc140090045807c03a008,28,0x2b6e51787b286d92f6209b46988bad2e9839243b8921b32d26580cae99591f223fc0ca5922816202a744a800042c7e2dac9eb120d⟩,
⟨558,0xdeb6c883fc1fa0f807383901c607e03a01b00d606482dc116070,29,0x16752cb05d707c7157b2af456b091196971eca39105de8bac1dca3d78cba921f24362dac9eb120d32d26580cae99591f223fc07b58004⟩,
⟨562,0x1b220f004782380d8068028011606001b807c03a011,22,0x9b040237886f48e351c6c3910191077132ba65647c88ff01ed62c4057880042c7e2dac9eb120d⟩,
⟨493,0x3645a6e11883e41d00d805b828013209004581c003a008,55,0x10e4cb088f411ea08c869d82332fa25f2c117136c2630642cc9098df327864c0c7698d925584d1cc97192d32545178a2a0a50244227640f6921b32c06574cac8f911fe03dac5880a9d12a000105b595aa312e634834c1206315258fc9eb120d2452102cca59228⟩,
⟨493,0x1b22d3708c41f20d805b828013209004581c005201d,24,0x1dc45ac4b55045f32ea3b7475b81ed32c06574cac8f911fe02540002163f16d64f5890682c20644102cca59228⟩,
⟨491,0xd9169b84620f906c02dc140099048022c0f001d,35,0x119cbf219611ebc3d7cb121454244227647248bb317543bd00f6880703d6102c90d8b6b32d26580ca592281ed60010ad5163f27ac4834c69178e32ba65647c88ff0⟩,
⟨493,0x1bd704581c4092029,16,0x13b21b5018283220ee22c405788a9d12a00010b1f8b6b27ac4834bf217fb⟩,
⟨558,0x6c884ce1c009403441700a0048822c092029,28,0x1bfe23d498a086228a80fbc17f122113b20c8890d995d32b23e447f812281ed62c4054e8950000858fc5b593d6241a6578cb184a2⟩,
⟨566,0xdebec884620b80500244116029,31,0x217c18192011b4e5d30724822e2fc80c88cae9959153a2540002163f16d64f5890698d218683dfccaf19631f223fc069d922b311a486c8fa11f5⟩,
⟨622,0x1baa133064012208b,14,0x772920117545d307248b6b27ac4834cb0195d32b23e447f80004⟩,
⟨491,0x6c8b4dc23107c836016e0a004c822c0f001d,44,0x24023b9472208f917583d78bfb96242fc05150117122104dc65d411b0807186848ac9150f7f03d647d08fa921b32d26580cae99591f223fc07b58b10153a25400020b6b2b5458fc9eb120d311a6348caf1963⟩,
⟨558,0xdeb6c8b4dc2670e003e41b00b8050026011601d,50,0x13802322f5c5f18be617bb2f725ee013586982bd0484876e8f651c882ecc5de8bac1ebc0b04b12040b28a8291c91089d906441dc490d996932c0652c7b58a9d12a00010b1f8b6b27ac483491499632f1c6574cac8f911fe015bc9141975⟩,
⟨558,0x6f5b645a6e0e003e41b00b7050026011601d,24,0x40e56dc7af0ee51eca2eb05d50bad1c9208b8cba8b6b32d26580cae99591f223fc07b580042b5458fc9eb120d⟩,
⟨566,0x6f5c4cc0f904c022c0f001d,21,0x66c0bbc1b50ba60e490ee22c405788a9d12a00010b1f8b6b27ac48342b792282f625ef8be597fb⟩,
⟨491,0x3645a6e11883e41b00b7050022c0f001d,41,0x6982406095852502c11ef4527c205880728a8291c17a922113b208d8bdf022e09b615bc0f583220ee2486cca592281ed625400020b6b245256a8b1f93d6241a62a4c69178e32ba65647c88ff0⟩,
⟨558,0x69b82300f204c022c0b0037,9,0x40b0840291c2b78b6b27ac4834ca59228⟩,
⟨622,0x6f5f645a6e13388c41f20d905b828011601d,48,0xfd0102c180842d32e0658447a08f518681a606ff93b4240c4830117162428a848844ec832224366580ca592281ed62c4054e895000082dac91495aa2c7e4f58906988d31526348bc7195d32b23e447f8195e32c636c0bdf17e4⟩,
⟨566,0x37afb22d3708c41f20b7050022c0f001d,8,0x241808d8ba6026e27ac483491401eb⟩,
⟨622,0x37ac2660e002dc14008b,20,0x2c4851447af0f6517582eb4ba60e4924362dacb1f93d6241a65a4cb0195d32b23e447f80004⟩,
⟨491,0x1b22d3708c41f20b7050022c0f001d,62,0x90e993c32603e20ad9192a26b045c8afa0f811eda5be490092132ba05c48b51170424183b9476e8f651c882ecc5de8bac1ebc5890a4f96272b3c5150910826e32ea08d80f5921a24362daccb4996024503dac00215aa2c7e4f58906988d3152631cc5d987b312262d4c69178e32ba65647c88ff0⟩,
⟨566,0x6eaf6f9b22ce8099c4620f805c028011601d,37,0x42d08161a6090092131dc839103680bb711ea5890a2a122113b21dc490d996032ba65647c88ff0329648a07b58b10153a2540002163f16d64f58906988d31526348bfd9975⟩,
⟨491,0xd9169b84620b7050022c0f001d,29,0x14511ecc23d45d6974c1c9208d877c0f2e03d6486ccb0122816202a744a8000416d648a4ad5163f27ac4834c690f0632ba65647c88ff0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨491,0x6c8b4dc23105b828011601d,41,0x698242610b47ac0bc50816589090094541c882f0ccb0922113b22ef05dd8bab1e6c3ce879d81eb24362daccb4996032ba65647c88ff0329648a07b58004245256a8b1f93d6241a6234c5498d2⟩,
⟨566,0x46013008b01b807c03a011,12,0x58209ac2b783220ee248a054e80042c7e2dac9eb120d⟩,
⟨619,0x6c8c4ce19807e03e41e80e106c02dc14009904a0240116060,49,0x16752cd659bcab48e352cb05a5c7c691f626d84c60ad612233216637cc6a193c326063b4c6c992e325a64acc9515ef1fe0487c90d8f6b2b545740368077113b25feccba81ee1dcc488447d196c153a2c404a800042c7e2dac9eb120d⟩,
⟨619,0x1b23ce8099c4620e105b828011601d,41,0x120c04d608d820586982402484cca59897311a62a4bdf0f2f1e6c589c9a388f524501b403b889d92ff665d477308fa2c48515091098d22b54486c7b5996c153a2c404a800042c7e2dac9eb120d⟩,
⟨622,0x6c8f591a6e11087f83200ff07c836417c0b7050022c0e406001b807c03a011,29,0xd3b194408cc13782c32b6830d070c13b406446574cac8f911fe0652c9140f6b12a00010b1f8b6b27ac4834caf18e8046c5ef8cba996c⟩,
⟨622,0x1a6e13388c416e0a0045807c03a011,72,0x9f41e6c74c8534050c1ed417602c22630204813702360644625cc4697be2fc85fc4a4f93471c8a64ac74995ac32603b9836817fb32ea64f0c9506c81bda6574cac8f9111f427647978f360ee22ef47af96242c4e2bc490f99711df637f86f9826b24523fc047a945424426348ad5121b1ed62c4054e8950000858fc5b593d6241a65b00f59228⟩,
⟨622,0xd37099c4620b7050024011601d,33,0x2f5100e15bc70612060d3009b820583220ee2652c91498a90d0865d447a945424426348ad5121b1ed62c4054e8950000858fc5b593d6241a65b00f59228⟩,
⟨619,0x69b84ce23105b828011601d,34,0x17f83f40fd01288137195e1bfc37cc722826b11ea515091089d90644486c7c88ff024503dac5880a9d12a000105b592292b5458fc9eb120d311a6348cb601eb⟩,
⟨491,0x34dc23105b828011601d,20,0x28a23d9847a8bad2e983924135996c03d6486c9140b10153a2540002163f16d64f5890698d2⟩,
⟨491,0x1a6e11882dc14008b,33,0x6a31f0c2eb034c174c1c9256dca1e122128a8505c32c01eb243665a4cb0195d32b23e447f812281ed62bc454e895000082dac91495aa2c7e4f5890698d2⟩,
⟨619,0xce8099814208b,27,0x5eb8bdd826d05de0b0426d856f0cb04e5820794111b4e34c4971174c1c920c88ca5922812a00010b1f8b6b27ac483434c1215⟩,
⟨622,0xdd503fc1fa0d005b8284116061,24,0x325a57d0abe97982ba03b9476e94771e5c486ccb0195d32b23e447f80f6b2b5458fc5d58baa00082dac9eb120d⟩,
⟨623,0xdeb822c0bc05c01b807c03a011,14,0x20101365f44be583220ee22c4057880042c7e2dac9eb120d⟩,
⟨700,0xb7050822c0c205101b807c03a011,20,0x1eca09b87af197504de34a06930d3b32d26580cae99591f223fc05d68bac16d64f589068004⟩,
⟨831,0x35901fe08f03fc1ec0f106882f811606101b807c022007,17,0x162c2db437a4680020104181dc4cac8f911fe03dac58800042c7e2dac9eb120d⟩,
⟨700,0x1a6e05b8284132090045818403a008,59,0x5b4cb260cb91bc404740bd0000067e64dcc9e192b325457d0bcc15d032c65f18be6026e1dca3b74797196c2f585eac7b28f5e32ea09b4119832232d26580cae99591f223fc07b589502b542f28b1f8bab175a2ea85d60b6b27ac483400202bc0816652c91409d904d61a6090a9229⟩,
⟨831,0x6ea83500b7054822c110061,17,0x117d32e03b74797196124366580cae99591f223fc05d58baa00082dac9eb120d⟩,
⟨886,0x6a03300f905b82a413208b0440184090037,29,0x1150184429289a215bd22ec45c876d121b32ba65647c88ff02b542eac5d50f66175a1b6c19f89500ee22a7458800042c7e2dac9eb120d⟩,
⟨700,0x69b84620b7048022c0c201d,38,0x796178e0870394c797922406ec65d419f880705860b4417202bc2554102c191195d32b23e447f8194b2450625cc5d98af242a27643420bab16d64f5890680041cc809ac0f59229⟩,
⟨886,0xd37028412208b,10,0xcba947707ec292025113d6241a27641359229⟩,
⟨1011,0x6c8c1f008b,3,0x3cdc7978004⟩,
⟨1013,0xdbf6c8f5901a807902dc15209904581800a2011,35,0x5cb46770c9f1c304ee4ae518e83258647cc90191e2ae0340065c8ee6091c12342480c34273c547090d995d32b23e447f80f6b000856a8b1f93d6241a65781f98d3b⟩,
⟨1033,0x6eaf6fdb230f803c81e20ef076833c19208b,11,0x2efc7b3175a2dc455b090d8b6b27ac48347b58004⟩,
⟨677,0x6eaf4dc23105b822c03a008,62,0x1cc87b1112a0db011203ab1a001024762957b2af46484c9695ca27685ddc61a02a505fe201c1fa8d3b04660c8890d99591f223dac588095000082dacc5d97b1084e1dc4caf0e451df637f86f983f31bfe4e5811b17be32ea102cca592280d3048544ec826b245258fc9eb120d1fe00af01bb01eb⟩,
⟨677,0x3757a6e11882dc11601d,38,0x9cf151c1868201c16182d1054a0fcc77d995e1bfc37cc7228dff272c08d8bdf19750644486c7c88ff02b5458fc9eb120d31761a6090a89d904d648a4205994b24500af01bb01eb⟩,
⟨1033,0xdeb6ea823c11007c83c41b00d006482a411604f01b807c032011,25,0x175c29b055cc65c8f65047c106890d996932c06574cac8f911fe03dac4a800042c7e2dac9eb120d32c665b01608322⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨1033,0x1bd6dd507c039c11e08803e41e20e1068032415208b01b807c032011,28,0x1ebc5d9c5de975c1eca55b09118d00081255e890d8b6b27ac4834cb48f6b0008658ccb614ff32e06584cb0195d32b23e447f816a2⟩,
⟨1033,0xdeb6ea823c11007c83401920b7054822c0c005101b807c032011,37,0xe3f2d9c5b7c65c8d001ebc125424b8bb317883b8c204990b324263b4c97192d32544870b510b6b27ac4834cb48f6b0008658c722196c29fe65c0cb0996032ba65647c88ff0⟩,
⟨1043,0x3fc1e20e8070834019e08b,12,0x19e85b7cb710d1d23ea488890d994627ac48347b58004⟩,
⟨1033,0xdeb6ea823c11007903401920b7054822c0c005101b807c032011,38,0x71f96ce1bd232e41c6823e07563400209990a2afa2f0c5e28f6a24481024a7f921b32d265807b58950000858fc5b593d6241a658c722196c32e06584cae99591f223fc01608322⟩,
⟨1033,0x1bd6dd506a031011e08803c81a00b7054826012008b030014406e01f,21,0xed522fa12407b68c340812486ccb0040b329665c0cb0995d32b23e447f8195e32c665b02b79228⟩,
⟨615,0x1a6e11882dc11601d,52,0x83c09381338807081209b413817ae2fc25f30bdd97b82f7c0b0426d82360ade4e58cb80e4432c651dccb0996c054a0af0191077132ba65647c88ff016202bc44a800042c7e2dac9eb120d317661ec34c121513b209ac914840b06ec07acca59228⟩,
⟨569,0x35900f1068833c12008b03080dc03e019,24,0x2f5c5eec11c85a6197230d0b6116941a7665647c88ff012a00010b1f8b6b27ac483416083220816652c914195e⟩,
⟨622,0xdd567401fe0d005b828413008b0308138032011,37,0x2e5071a5f44bdf0de91ebc33d013716e2064447d4911121b32d23dac34c121513b209ac5d60ee51a00658ccb60edd1e5c2eaccb0195d32b23e447f80baa00082dac9eb120d⟩,
⟨569,0xdd5674016e0a104c024011601c,50,0x4f605c81b60169813c864a2f7c3d9413702391a003b94797042617542eb45d58e4432c665b03b8996932c06574cac8f911fe03dac5880a9d000856a85e48bca16d61a6090a89d904d6504432c163f27ac4834160853e0644102cca59228⟩,
⟨491,0xd3708c416e08b,49,0xd3c1a440e44116038d09ba0b9412b064a0b425f44bdf17b132ea08e416094110ca814f832c026708160dd84ec826b0d3048545e481eb31460c888fa077132ba65647c88ff0329648a07b58b10153a2540002163f16d64f589069229⟩,
⟨569,0x1bd7d37099c1f20f205b822c032011,17,0x14ea1b60201c21002f506441dc47b58950000858fc5b593d6241a07acbdf09d9⟩,
⟨615,0x6eac3f00e006c02dc116060,20,0x1bda5728478995d32b23e447b58950000858fc5b589d92e984f589068df31e760fcc6ff8ff0⟩,
⟨622,0x1b7ed91eb203981c4079036c1ac0d406402dc15209904581800a2011,14,0x677172d1a0062d8650848e091a0fd469d9959186865787c88ff0⟩,
⟨563,0x6eaf4dc0e005b822c0c0011,51,0x2944a4f962731483e10903069804665468137080705860bfc61a13c0276e4ed09dc82670a7e15bc11c8efb32bc0fcc6ff0df31c8a37fc191121b1f223fc0ca592281ed62540002163f16d648a4c6c18ec325e07accba89d924425d309eb120d⟩,
⟨615,0x3757a6e07e83e416e08b03f01c006e011,27,0x201c22f8eda1d6e576436415d02f301dc4cae99591f223fc07b58af1153a25400020b6b2b5458fc9eb120d325e07accba8f66⟩,
⟨622,0x3757b7cd37099c1e20d805b822c030011,9,0x4380a7e15bc9140f6b000865d44ec9221⟩,
⟨563,0x3757a6e07002dc12008b,43,0x194051b0dce0b9615f021005e404dc3cb07930e532448099c36d8baa175a2eac119840b0ee26574cac8f911fe0652c9140f6b16202a744a8000416d648a4ad5163f325e07acbdf197513b25d309eb120d⟩,
⟨615,0x1a6e13386402500f805b8244116078,34,0x63f03f405324810caf07e8148e658c7930f2f24486574cac8f911fe03dac4a8000416d656a8b1f93d6241a64bc0f589d924421288172112b23e80dd890d91f5⟩,
⟨615,0x3757a6e07002dc116061,46,0x40382991db43adc364179804ce0b90895988c31a2515036d88f517542eb45d591f423ea1dc490d995d32b23e447f812281ed62c405788a9d12a000105b595aa2c7e64bc0f597e432ea2764910974c27ac48341bb0233⟩,
⟨563,0x1babd37038016e08b,36,0x22f862e08cd126d2a34201c90202ff148e0fcc1fe8dfe1be637fc1338376094408cc91089d92e98486419111f524363e447f80f6b12a000105b595aa2c7e4f5890681eb⟩,
⟨615,0x1a6e07c83c81c20b70548244116037,8,0x24185398523963f27ac483491401eb⟩,
⟨622,0xfc04601f20f307082e0116037,20,0xb4815bc61c0db0278c3c98bc5978a2e642dac9eb120d32ba65647c88ff024503dac0020f3b⟩,
⟨677,0x1f807c83a01b00b70500264116037,9,0xa501f0a3fc090d963f27ac48347b58004⟩,
⟨494,0x6eaf4dc26707c82dc12208b,30,0xcaf196307de3b980f702a511e2201c9060267148e4b88251122812a000105b597e4244209b84ec82332f7c65d4c9781eb2b5458fc9eb120d⟩,
⟨494,0x3757a6e13383e416e08b,29,0x2ec1d6e201c15294ea24184e582b78239081607b8137032216d6652c9140f6b000856a8b1f93d6241a64bc0f597be2fc865d411989d9⟩,
⟨562,0x1b22ce8078023c11c08803841b00b704c8240116060,28,0x58630d0138042904641a6029f9207272c17901910f911fe03dac4a800042c7e2dac4ec92211c924f58906995e32c6102cca59228⟩,
⟨569,0x6f5f5901e00708360140090045818003a019,19,0x38d46f1027005ce3dac4a800042c7e2dacbd889d91c924f5890682c10644102cca59228⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨569,0xdebeb233a01e0070836016e0a004c0240116060,29,0x5340c76104412c04eb282e194c32c02391fe047d090d8f6b153a00105b595aa2c7e5ef89108e4927ac4834160856f0644102cca59228⟩,
⟨562,0x37afb22ce807801c20d805b8240116060,20,0x46c196034c1411242a08e4119040b2c7e652c91417b12f7c5f2cbe889d91c924f589069963⟩,
⟨494,0x1babd3702dc116060,38,0x17f080718f847e090203f4148e4b88251023232bc5e38cb183f3244807b891089d91c920c88cae99591f223fc07b5895000082dac91495aa2c7e4f58906990c03d65f90cba8233⟩,
⟨569,0x1babd3703e016e08b,64,0x2d2e0b4ca7d880718680b44caf06a704da102ccb8196324023cb01f98e5332ba65647c88ff0329607acbd88bab1a62395434c12172b543dacc4618d1241815bc17886582422627cc6714511ecc2eb41358e64245223d490d86db12a01dc454e8b102c7e376ccba832216d64f589068da703dc00109140233⟩,
⟨494,0xdd5e9b816e08b,37,0x15c92f3008e4906056f05e21960908989f319c51441358f661bb6369c36d88f51cc82eb40f7023332ea0c883b8921b24502c4054e8950000858fc5b593d6241a48a4c9781eb⟩,
⟨493,0x34dc0f9070836016e08b,31,0x5e60ae48f5e1eca07b45da0bb31868201c76e96ae29d448705b593d6241a65a4cb00f6b000864bc0f5978e32ba65647c88ff032bc658ccb601ee⟩,
⟨563,0xdeb6ea83fc1fa07c83d416e08b,22,0xad60ee51eca2ecc5de975d1ebc5da8bcc121f16d64f58906996932c00010cb8196132ba65647c88ff0⟩,
⟨569,0x1bd6dd508c01fe0f9070836c16e08b,23,0x2ecc7718f5e1e5256f0ae80b6b32d26580cae99591f223fc07b580042b5458fc9eb120d1e7608ccca09935⟩,
⟨569,0xdeb6ea84600f9070836c16e08b,30,0xb0c16242eb03d78ae68bbd1e523d945e2023904662daccb499601ed60010ad5163f27ac4834c9a993b32825e38cb6195d32b23e447f80f3b⟩,
⟨493,0x1a6e07c838416e08b,34,0x32482622f7c08e416296f8186815bcb8916a22e0848306d801ed064448a07b58a9d000858fc5b593d6241a48a40f5978e32ba65647c88ff032bc658ccb601ee⟩,
⟨569,0x37afa6e07c836416e08b,52,0x67e62e08cd126d100e0fd8205830108721a1061a053f276817901170db024320c888fa921b329648a07b589502c7e48a4bc7197032c26578cb189d924425d3077299601dba2ea872201ed32d800105b593d6241a6574cac8f911fe007b8bdf17e4⟩,
⟨615,0xfc03e41d00d805b822c0fc07c,15,0x57407ac171e2c9058fc9eb120d32d26580cae99591f223fc07b58004⟩,
⟨493,0xd3703e416e08b,33,0x15d01e523d94119823904ce3b747728bac17542eb472201ed1e762daccb4996032ba65647c88ff01ed60010ad5163f27ac4834c979935328207accb601ee⟩,
⟨563,0x23007f83f41ee0f207883a016e08b,15,0x5e10ac096202ece5d60ae7121b1ed60010c91993b2c4858fc9eb120d⟩,
⟨569,0x37ada6e074039416e08b,67,0xa10403821e292e1e8416183ab290430d01b6865808165a5c65c9429260a55e4ab2161b2ece3a3819107712436652c9140a9d12a0648cc9d8f0732bc488479d0d00244663c80f58bc332c61a6090b96241ebc2eecad5163f1eca2ef0cb48f6b1bfe2eac79701ed32c06574cac8f9116d64f5890680041fe065b00f71229⟩,
⟨563,0x1bd6d3703a016e08b,77,0x17ba046c5eb499f82702658633c32c02c32df25144907165f1868102cb8a946e2f025cf4b4b93142c5858bcab915812af65dbcbae8239244008cc191121b329648a04a818d8324665040f5978e32e06584caf196324482f0c4ec92211e741a6090b96241ebc2eecad5163f1eca2ef0cb48f6b1bfe2eac79701ed32c06574cac8f9116d64f5890680041fe065b00f71229⟩,
⟨566,0x1b220ff07f02520ff07e83c41d20e704581e4092029,34,0x3c80ec017c4592c65c97072e165904b7c97150f303a2cb1612201d005db0bb7163f32ba65647c88f6b32c6488479d0dff17562dac9eb120d00083fc075b97e3⟩,
⟨563,0xdeb69b816e08b,63,0x58b0ae317151d8a5be03d417070f6a2ff851c96182c363a48bac02362fbc0c044038c342a2e5aa475b82331a0058909118f5e1eca0c88cb48f6b12a058fcc79193b328207acbc7197032c26578cb18bc317762ef04ec92211e7437fc5d58f2e03da6580cae99591f222dac9eb120d00083fc0cb601ee⟩,
⟨491,0x69b816e08b,39,0x201c18091fc07e8291c25102322fc808cc6ff89d917563ce85e192241e5c07b4caf19702f1c658ccb0996c03dc64300f5832232c06574cac8f911fe02540002163f16d64f589069229⟩,
⟨493,0xdebed3b591a6e11803c4116049,60,0xd0847e41e7840b014200001060d000d30488c90b8f6611ea3cb821e1513100e0c04191077132c0652c5880a9d12a009ac9148bad2f625f44bf218f21e4c48309d2056f0b485ef86d38e492e98273c90c921a243e2dac914163f1e7456a40f593d6241a3dac002195d32b23e447f8192f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨494,0x36fa26611803c413208b,27,0x5920bbb06db1e5865843b88b10153a25405b58e491e4c4830914174c274858fc79d13d6241a3dac002195d32b23e447f8192f⟩,
⟨493,0x37afa6e11803c4116049,22,0xf6996332e065ac0f7056f0b482dac91409cf2432486890f8da71c920010ba615a903d64f5890697be⟩,
⟨524,0x1b4e13307e01f20e806c032417008b,22,0xbae97721eb05758b8f16482c7e65a4cb0195d32b23e447f80f6b2e982eb45d60e4916d64f589068004⟩,
⟨524,0x6a734dc23008c03c4116048,49,0x175d2ede5d9c7b306db1e5c0830abd157b2d5a65c00f7120c274815bcb4b842018680fd03b8921b32c06574cac8f911fe048a07b58b10153a2540b1f89cf2432486890f8f3a175a2dac6d38e4900085d30ad481eb27ac4834c91992f⟩,
⟨493,0x1bd7d3708c01e208b,21,0x1ee045c65acbc8196332bc08300f689cf2432486890f8da71c920010ba615a903d64f5890697be⟩,
⟨493,0xdebe9b846008b,46,0x40383001db430d0b2413b524186578117196304dc57dc47a0ee61da807b4c97832232c06574cac8f911fe048a07b58b10153a2540b1f89cf2432486890f8f3a17542dac6d38e4900085d30ad481eb27ac4834bdf17e4⟩,
⟨494,0xdebe9b81e008b,54,0x3f403ef081609bc34c0654242e08b8caf0f6611ea5e38cb195f71dc63b9876a11f432c06574cac8f911fe0652c9140f6b16202a744a8163f2452273c90c921a243e3ce85d68baa16d6369c6ed8de61c925d30ad481eb27ac483400217be2fc86234c5181ed⟩,
⟨493,0x6f5f4dc08b,66,0x91316d32c9032e476e99631e5c65b01b68f581ecc07e490980000d30026c137920c0a7a15bc210040b240207b8c5198a9311a07b4be597be2f620c883b8996932c06574cac8f911fe0652c9140af112a058fc4e792192434487c79d026b24522eb45d50bac16d634c46d38ddb1bcc3924ba615a903d64f589068004⟩,
⟨494,0x69b813208b,70,0xc0a03632f582f883538e7d1d800db461a161b2c9832e4b4b8e5a2c8455f4c9b8684325a64ac2f7040b2c9047f4906121b329648a04a80d311bb63b94bcc178e32e0658476e8baa32bc658ccb60698242e58907af0bac2bee3cb8cba8f3a2c7e3d940f68bad1c922daccb4996032ba65647c88ff01ed60010ba615a903d64f589069229⟩,
⟨491,0x34dc08b,49,0x4132db2340020c840b148e15bc0f70698242e3b74afb978e32c658907728f2e32d83d787b2997503da2eb05d50bad2e98392479d09cf2b5207ac914921a243e48645b5963f27ac4834cb4996032ba65647c88ff0329648a07b58004⟩,
⟨493,0x1fe0f1070822c032011,35,0x5b44bb1157a2af66484b63192d197457b011f026505820c883b8921b153a25405b595f72c7e4f5890697b132ea65b067797772f200fcccb1995e1ed60010cad81eb⟩,
⟨494,0xe8070826012208b,21,0x2c5186a09948ff11f725c40c883b88a9d000858fc5b593d6241a0fcccb1995e32b607ac2b79228⟩,
⟨493,0x78838413008b,53,0x6761aa00b9c6e70cba0cb0580cb2114112c9a3c9410384212f304884ad489d91ebe3924c980bbd175a48787b3026503da0b0420581ee243e0c883b8994b1ed62a740020b6b32ea65b079d95f72c7e4f5890697772f200fcccb1995e32b607ac2b79228⟩,
⟨493,0x3c413008b,48,0x47c0b04680840b19745a5098496922afa64b461a8f660d905e602d30bad2b5227643750e432e9807b42b783220ee2486cca5922816202bc454e8950000858fc5b593d6241a5ec4bdf197532d85ddcbc803f332c66578cad81eb⟩,
⟨494,0x3c41c008b,65,0x22c03f80b0c6808c352ae05a4865d036d03f20000205817a1a764b3ca2e13c22afa6484c6915d02b7a1a08c96992f1ecc14fc364179811ea2eb491095a913b21ba8721974c06441dc490d994b24503dac5880af1153a2540002163f16d64f5890697b12f9665d4cb617772f200fcccb1995e32b607ac2f201ed⟩,
⟨505,0xff078822c022008,34,0xb6897622af255c8b631921197464b411f15ec19de486c7b5895000082dacafb963f27ac4834bd8997532d85ddcbc803f332c66578cad81eb241807b891401ed⟩,
⟨519,0x3c411607f,25,0x145e24423d7c7248bbd175a486c5b5800432d85ddcbc803f332c66578cad81eb272c58fc9eb120d241807b891401ed⟩,
⟨505,0x3c4116011,51,0x1a6020a8e312d2e205829a133f186a45788ac915105860b4417201f92434487c90c832224362c405b597d132ea33bc90913962bd03dac00217772f20625cc5d95ee1ecc081ccb615f707e6658ccaf195b03d658fc9eb120d241807b891401ed⟩,
⟨493,0x1e208b,22,0x205920103f26234af70f66040e48300f701ed329648a0cb615f707e6658ccaf195b03d658fc9eb120d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨4,0x8b,56,0x25c102862f04b80b9c21002c10ade1960205939628224b88a2e17202ba02ed891095a913b25e60b120f661c8a1b5047d0bb417543b980f697fb2f965ef8cba83f332d8658ccaf195b03d6254054e8af116203dac002194b245058fc5b593d624361dc4191120d⟩,
⟨491,0x4420dd06a0284130095,2,0x99b9342⟩,
⟨493,0x1bd702e011004001d00a0044010005,5,0x1d0f3a01cc04d97cb⟩,
⟨494,0xd6488c445222107f83e41d00ba05c02c0152087,15,0x3fbcab0977223d45d80a4a90fa239a3ee8cb18efb1e105e40c5d8004⟩,
⟨505,0x334424a0a0046013009003e81c40c0005,5,0x17317662bc07248b6b⟩,
⟨519,0x35939a20ce03fc1f20f007403841820b805882801300610280104060011,44,0x2a9c555088f962c20e64d78b8d8d5b2dfe48e432c053400e60e141210279044a64f0c8c97be2f6264acc9519752bd865b0132979032c63dd83b184a205820c9406b80113294652c2d5856f2cac2f385e68004⟩,
⟨524,0x1af6d6403fc1f20e806f03601a80cc060825810e06102c8130090019,6,0x9af111b0bac30d865d8cb9⟩,
⟨558,0x37539480be04441f80c104001c40c205c02b015009804802080e006002000b8050018008,24,0x39c2364350030b15802e9409687a000322f785718aee1ebc1b64192801400225ec4bd697b22f565ff4bd60004⟩,
⟨558,0x6ea729017c0b804441f80c104001c40c205c02b01500a004802080e006002000b8050018008,9,0xefd174624745bf0cd7045c3d78bd897ac⟩,
⟨562,0x69b84cc23110a08243f80ff07e83e41c20dc06082c412c08003881400820380100044010005,27,0x274c4e206980d601b2436a127b061e0c48a60129e11ce47a8018160f1d805934b25953600d411fc5e797f92f3062a4c638004⟩,
⟨524,0x364421410484601fe0fd07c83a01c20d806082c412c087038818409004101c0044010005,34,0x88d935e0bac657461a195932a6653032c011d04180234b671707285202247300232089e393424c8baa32cc6534ca8195b32bc658c73217c6325e64dcc959648⟩,
⟨562,0x4700b8041010007402800c,2,0x19c0671⟩,
⟨563,0xbf02000fe07a03b01840ae03e,2,0x5840d7e⟩,
⟨566,0x34da1f00b004001e20ec074038019a0b004001840ae020,10,0x3838c341a005a48b6d157a2b0265786c89959⟩,
⟨566,0xd916b1f4da16007e83d01e20e807003341820b004001840ae020,10,0xb7c96cc2c82592cc9b991f046c5b4c6c81653⟩,
⟨569,0x1baada76c8758e0fd07883b41d00c105d02dc160078,21,0x100829624a0cab0155521d464b48f50f752b7e3ca4ae697981e5c56a8b2995482f285d74bb38004⟩,
⟨574,0x8c02000f907383601920b7,5,0x16ae2e3c5734bb8992f⟩,
⟨615,0x69b81500710308104062018,5,0x194c103815bc41d0e4d⟩,
⟨619,0x33480c9044821c030010,4,0xadc3fa82030004⟩,
⟨621,0xcc03601920c105b8264122087,2,0x96390a4⟩,
⟨622,0x4ce1f80e003e41e20e806c03041600a0,4,0x14a059484ec95a9⟩,
⟨623,0x1bab08083c418208003b017807c03b,7,0x2af87b30f5f2ca8594cc399975⟩,
⟨624,0xe807083601920c105802a4122087,2,0x81c12e2⟩,
⟨677,0xd916a6c2c00e006702000fe06102d01580a0020,6,0x687070d1a003514cb1995d⟩,
⟨700,0xdd5e7444941f808083f81f80f9074038019c0cc05482000e206102c815808203e01e00c404000a,25,0xcd715ba359865d0d4432b60c4049989e8054a2e60c36183b16043d987af99751b602764ba608af11a634bccac9953⟩,
⟨721,0x3645af5d6386782c00e006082dc13009104382000c2056028013c09a020,15,0x15bc34b05c5206e1ae06a28db90e241c5c385995032b66578cb18cca⟩,
⟨723,0x3645a9b0cf03f81f80e006b03381980c105b826012208704001c40c205601f00b8058020,21,0xb07159e3448687030b30da3d787b2983530760b44cb48d7532c032e46800d2f32ba01a80081963⟩,
⟨802,0x674033c16108c036c1820be05b826012c09104381840ac04101e00e006e019,14,0x2648d4100c4171412b016b0d2240dc6e7194c01ae0040c1b9839⟩,
⟨831,0x2280e406403180f907403941aa0c905e02e01640b00548280122087,5,0x10082246463c7f28004⟩,
⟨886,0xdeb6ea42c00fe07e0380100061028013c09a020,5,0x717199e34387af0f65⟩,
⟨621,0x6c882020f907403601920c1054824410e0710308158082031,81,0xccf1aa21c5c69f80ea0d70132c1bb0c171976340803105c50bac65a412b016b0b080c8834890371b9c5bcc19f8e8e2b98295c526898a0b76035c4a9194c1130159cca9995905a66598392893e12a025004980c83002053b44ec98b9314862d8c3e98b720b209b4c4b0bd417a641005e5988c3174638479d965522e84410c9791d022ec4398ad4974c04e02f544b98fe52cac22bc4698004⟩,
⟨723,0x6b1b3a021d0c804781dc0be05d02c014c0a004e824411008703080f806e019,7,0x493ca8f912b250065642d1195d⟩,
⟨723,0xdebeea73a021d0c804041f20f7077030416e0a904e824411008703201840b405902b010406e031012007c032014,29,0x6af061a1ab046988af32d804306a282d31a8234f426597d112e624f84a80940126001a800810e617a82f2cb2916552cac254cb2785c5⟩,
⟨723,0xce804602020f907403941b60d8064830416e0a9048821c0c205602080dc062019,47,0x9b4772996c32ea0b4ccb480620b0809580b580101b9c3a38b6a9763323a4740b2b1652208643d8b9904eb266e4c8052b917329da525cbb50bd3316e429c5e5989631745c18ca60698206e6290c5b117621cc25cc7f28004⟩,
⟨802,0x375410107c83a01b00c906082a41220870308158082031,4,0x4da06bccb60010⟩,
⟨886,0x6f5f7579d112507e02020fe07e03e41d00e0067033015208003881840ac04101f00f0070031010006402800a,17,0xc90199e376857e87120a6634bc25219590578654cbdf183b30e65d307af8f66⟩,
⟨886,0x6f5c2020f906c03241820a9048821c0e206102b0104062019,47,0x5bcc169833f2b98295c4a9037601ae1c9449f0950128024c0035001029da2f505e997be2caa59584ec98b6317261f4c5b9104325e410c82018e123a06230c5d10e0179645d04b990e62b525d30b278bd51fca0c88a7e8004⟩,
⟨700,0x37ae10107c83601920c1054824410e0710308158082031,42,0x6800dda1a1c1c4838a0d2f05786564ca605670ade0dd8392893e12a02500035001030764230c979043208063848e8188c3174438087315a92e98593c5ea897317963d7cb2a8f66064453f4b2b0004⟩,
⟨886,0xd916a6c2c00e0067033010007f03081680ac020,5,0xcbe197234001529963⟩,
⟨700,0x1bd708083e41b00c906082a41220870308158082031,50,0xb7982d3067e573052b89520ace654ccac83761dcc0af05810f6606441c944a8094029da2f505e997be30765948b2b09d9316c62e4c3e98b7220864bc821904031c24740c4618ba21c02f2c8ba097321cc56a4ba6164f17aa3f94a7e8004⟩,
⟨700,0xdeb84041f20d806483041520910438184082031,45,0xd1213dc06bc7ac0f5f199e1c5c65f0d0a1df832e4680195d32b2159c07c8d911b080af0820072512a0250000817be307661ccb2a965613b263848e814fd20866230c5d10e021cc56a4ba6164f17aa2f2c4b98004⟩,
⟨723,0x35362240c803381820ba058028012208804381c40c2051,7,0x479c9290fa0226034bc69d8004⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨700,0x6f5c2020f906483041520910438184082031,42,0x6800dda1a1c1c4838a02d332b23d987af99531dcc65b04a909422e5436c015e1043311862e0c5d11d021c04398ad489532e98593cb2b14fd2caa59484b98bd50e4a25407f28bd417962f4cc1d8004⟩,
⟨831,0x1babd4de7442020ce06081e40e2054027010406e031,6,0x4f389331aa0656c6800d01⟩,
⟨886,0xbf01fc0f2071030813c07c037,2,0x57e8a3f⟩,
⟨975,0x1b23d4d872032010107c038019c0c9060824410e0710308140082031,39,0x2df86678cb9208053f06cd8d980dfe3c4013389331ebe2858b2b8f6606ec0cfcca60d610ade36c079785a8146825cc392895012802f2c77a0e4d13b25d305ea986c30e665d4cb6195d⟩,
⟨1007,0x1bd707002000fe07d038818409e03e01b80b8058020,18,0x193995b062065786a20acf1bb427b857d0b0c160e1c5c3868d121a1c341cc1d9873⟩,
⟨1011,0x3647a9b08083e419c0c10388184082031,36,0xb8a15bc6a80712329828484ac093315c82b9c4f40dda1e10656c6800d0107de2764ba60f661ebe593cb2b165517aa1c9449f09501280393445788d3307661cccba996c⟩,
⟨831,0xdd5ea6c2020ce06081e40e206102c8138082031,13,0x174c1b8227646cd833f1a002f544a80d61329815bc2ea0e4d⟩,
⟨886,0x1b23125040418208003f81e40e206102c813c07c03c,16,0x1ebe2b8cb280e6d1b405d3074f8b0c13b22bf4689037630d861cccba996c⟩,
⟨831,0x1b23d4d840419c0c10388184082031,47,0x63848e803cf29f845e861a0fe432bc102c6cd8d980adc279c873194d1266099c2b01950142c56a44ec974c2ca2595c7b303761a0e0cfcca9994c0ade31682ea0f2f12860fcccae897317aa24f84a809401c9a11fccb60004⟩,
⟨886,0xd91ea682020c10388184082031,24,0xb50276415e174c186c167c088040b0ade652cca6096c1f22004cca9995917aa254077a0e4d08fe5ef8cba996c⟩,
⟨975,0x4041c20be05802a414009f04b024410e061,7,0x622cc53903424f239707310ffe⟩,
⟨1011,0x69b03220f70580298110028,4,0x100a62e0c46988a⟩,
⟨1012,0x4941a907b83941820be05d02dc1640a9050027c122087,11,0x5bf8a099033206e40a4a76903931726290c5b1497⟩,
⟨1013,0x3ec10107b838418e0c1,3,0x5a28b28964f⟩,
⟨1021,0x1b2108c83e01000720388160082037,4,0x1e5c65d450617be⟩,
⟨1033,0x92843a19c06d02e815c0a004f0274128091,7,0x493c91711e527c658fcc4c0004⟩,
⟨1041,0xd3683c01900700308104032005,10,0x880c342f7c6578cba99631dc63b98cae9959⟩,
⟨1043,0x1a6c0540104074031,2,0x41b081e⟩,
⟨1044,0x7883b01d00e106082dc13a091,15,0x40c07ba988d23d4648caaa95ae2af44c1498a12ff2c9c505cad50004⟩,
⟨1046,0xbe03040fa0740360170082031,2,0x5d20950⟩,
⟨1054,0x6740496231070836017a018,8,0x263215bcb9b194c2bec4d1c9f613d6⟩,
⟨1056,0x334411c04e02600fa05b02080f0034014,4,0xcfc12b03a40658⟩,
⟨1057,0x1a6f08003c41d80e5066832417a0b0,6,0xc8f94892ad65aacb13949f⟩,
⟨1064,0x19bb07201e407402e,5,0xea02eb639dc4639950⟩,
⟨1065,0x1a6f0f804001fe0ec06482c015e070,9,0x15622b023b987658f0432c65e40caf195b⟩,
⟨1068,0x3647ac9d63e9bc1f00db0640140010005,11,0x1447590c591e583738b99196b301865d4cb60c35⟩,
⟨1069,0x3a01820bd054824410e021,2,0x3b78fe4⟩,
⟨1070,0x10007883a01c20de06e03401820b805802800c0040,9,0x157b32422cccc69190a320e643071c0004⟩,
⟨1071,0xd37e6ec4ce1e00e003841b60d106082e815e0a004d818008000a,14,0x181081f12e65a545aa0e212aaa296cad489d932bc656ccb8995c⟩,
⟨1076,0x1a6fcdd899c4961c0070836c1a20c105d02bc140087,38,0x2058569214c625c05780680604211443c990c103e10bc9eb144c284e0c702fc0e631e085f90cba996c002025cc97b8ee62aa62d505ea95552b52296c4ec997132b8658ccaf195b⟩,
⟨1076,0x1a6f133892c3800e106d83441820ba057828010e07d,31,0x2bc42288790fac02f420597342e6a10d077314d325ee554c4b98b542e6c2f54bf2197532d8658c52d89d932bc656ccb8995c0020239caaa95a9⟩,
⟨1077,0x69bc1c20d906881f40aa005,24,0x17fc39dc0c4819a18d2340477316c12d8c32e8664818c186a5a546d80d3b1e086030cba996c32c66578cad8d6c⟩,
⟨1076,0xd37899c4960e106d83441820ba056028010e07d,18,0x21a11ea31a46430710843500204f587318d501b9c296c4ec995e32b665c4cae0004⟩,
⟨1071,0x69bc4ce24b070836c1a20c105d02b014007d,14,0x21791e7320e63347b90f701f1e10d09eb031c0bf02f547318004⟩,
⟨1076,0x329224b04f0270120010,4,0xd2e199420503e0⟩,
⟨1071,0xd37892c1f80e106d83441820bd050026c10c060,43,0x58b4aad8ec51ed62468484846e08f410d045f8c691dcc30d4b759698262a22a421791e72a7634ec782185232ea4ff4a00193e1ee43d7ccb6196332bc656c7c7995615722b4ca13944c32943dd89f60004⟩,
⟨1078,0x66ec18007d03880dc06002c,11,0x228047b09e016cc5feccba996c32c66578cad9950⟩,
⟨1079,0x337626707083041740ad0480218080028,24,0x1eda45c0a3c139614a652545a80b5d1034207cc3b98b6319a3dc0a9d8a5b13b26578cad995032a256a8ad48004⟩,
⟨1080,0x34de07101b80a402200a,9,0x2eb108a21e4bf2197532d8658ccaf195b⟩,
⟨1079,0x19bb13383841820ba0480218080028,27,0x3db48b81478272c527c5aa0b5e297655548f3843714b62764ad515a932a26578cad99501034207c7b91877316c63347b80004⟩,
⟨1081,0x66ec3f00e406082dc0e20690308154036011,37,0x16561ecc57284730db0124a135c44b047a116c13943118ae41c9637687af95bf1d082fd074115cd1d4039f8bad995130a461b0cba996c32c6126475b8eb91de86578cad9950⟩,
⟨1084,0x1ac90fe07e01fa0f9074032418209b,5,0x16a127e05954b241624⟩,
⟨1118,0x69bc4960f9070036419209804802000b8050,11,0x1d8438916a11b6060eccba996c32c63914caf195b⟩,
⟨1119,0x337626712583801b60c105801c40d2011,54,0x4f0672002015087b8069714aa1af82e604390c301c486a80761284e51306e7183b32ea3d98b2b15ca08bc392c6ed0f5f087864ec9eb04991c9a3914251192f23ae30d4638081a0870276418e05f82b54654475b95a91d723bd0cb6196332bc656cca80004⟩,
⟨1081,0xcdd87e01b40d806082dc0e20690308168036011,12,0x2b845da8b8804391b74354075b8eb91de86578cad9950⟩,
⟨1119,0x19bb133892c1c00c105801c40d2011,45,0xde31d3239dc6e106310c6610e422f8f662cac572822f0e4b1bb43d7c21e193b325e475c61a8eb918e03adc9eb0ef4094456a8ad49951103410e04ec831c0bf061cccba996c32c6393424c8e4532bc656cca80004⟩,
⟨1127,0x66ec4ce1f807c83a01b00c103881a00a0011,17,0x47a13d024907b30f5f2cac3dacb2415ca13b256a4782196c32c66578cad9950⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨1129,0x1b50d9187e41f20e806082dc1600a9,13,0x11d323d65730a4a90fa239a3dd4c5d992b325464bcad50004⟩,
⟨1134,0x6d434de23107402e01600a903881a00b0011,16,0x30439f80630c3521f400408eb8f7531766030cba996c32c66578cad8004⟩,
⟨718,0x19bb12587e01f20e807203801b20c105b81c40d0011,29,0x21c186a0b3848e062d08bc1c487258dda1ebe56fcae68e7e2eb60c702fc04a232a260eccba996c32c6393424c8e4532bc656cca80db0⟩,
⟨718,0x19bb133892c1f20e006082c00e2011,37,0x47a0c4c248451d0e9a1c983d98a740e772ed43a38167046e1b60119c234951b2b5456a4ca8881a0870276418e05f82f206148c39997532d8658c24c8e4532bc656cca8045f⟩,
⟨718,0xcdd899c4960e006082c00e2011,54,0x7e78cba1fda63847610ab01eec53f88eb89211240652861a847a0a6a31686d806220c2819fc51a0575151e39284f08f2c059c117c9eb0ef42b5456a4ca8995d32b4206821c09d9063817e0bc8196b30766148cba996c32c6393424c8e4532bc656cca80004⟩,
⟨1119,0x34de24b070027813807903881a00a0037,14,0x2ad8575151e39284f085f8307665d4cb619631c9a3914caf195b⟩,
⟨1127,0x496160070027813809804001840b6050,3,0x15d42ad85f8⟩,
⟨1149,0x4600c205501b806402200a,6,0x12802c10b40137420e05c5⟩,
⟨1159,0x19bb133892c1c00c104001c40d0011,58,0x7b309242cac56fc5ab92aa32546334c5718c2318c4d6083d10e61eec65282b4847d2b8a5c406dd0d5008ce12885ea95aa2f7c60eccba996c1c9a25ccb0406392b5c566cad48f2f1e40117c31b8635103e0b389eb04991c8a206821c09d9063817e0ca8996332bc656cca80004⟩,
⟨1119,0xcdd899c4960e006081c40d0011,39,0x2d5c95518d2315e53a0bcc0f661ebe39307258f6b090e3cbc22f84a217aa56a840d179032d8658c72684991c8a6578cad96082b5c56a431a8637103e0b3821c195013b20c702fc13d6⟩,
⟨1159,0x10007c83c81d00e006d03601820be05e02dc15209e04e0260120040,6,0x9550b57315e5790a7515aa⟩,
⟨718,0x66ec4ce24b07003040e2011,48,0x20f441ac7ba98c72b8a64bcb8804391b74119c7b584872d4230d475c8c701d6e117c31b86352b3656b831c9608103e0b3824c8e4d1c8a4f58ad48ef409442f5440d043813b20c702fc1790307665d4cb6196332bc656cca80004⟩,
⟨1081,0x36a1a6f12584001c20c105b82a40e2069,39,0x5540adf11152d2651b8bad8fd71f904fbc31c98df32786464a698fed28c04788c96992a23ae3dd4c6918bb2b765398b510c351d7231c075b85f827ac3bd0ad519632f206578cad8004⟩,
⟨1119,0x6d434de2310e403a01c20da06c032416e0a904001c40d0030,17,0x911197434ec73f0fd41fae3f207f6985232ea65b0cb1995e32b662ec7ba8004⟩,
⟨1127,0x66ec49623108003e41c20da06082dc15209e04e02000e2011,38,0x3a0896044a08e824802c3186a117cc6f877b08f464b4a300ad72b764f5cb9013d6063817e0ad517b130a465d4cb6043932a2546cbc8196332bc656cca8189d31a400407ba8004⟩,
⟨1127,0x337624b11884001f20e106082dc13c09c04001c4050011,19,0x36c0ae5046e08d2207c31c84670bf04f58ad5043932a2546cbc8196332bc656cca8081a⟩,
⟨1127,0x337626712583e418209e04e02000e2011,30,0x800cc086e30d431c8dce2d4437e46d814ea08ce3cec9eb04a217aa5e40731843914b66578cad82ce103410e04ec831c0bf06544ca815a9⟩,
⟨1134,0xcdd899c4960e106d836018209004001e40d0028,28,0x1d1c3f784ef10f91fda53f86b58437103e2a486a806391b9c5c182fc13d617aa56a8ad499511034658cbc8195e32b665404f089d9⟩,
⟨1159,0x34de24b064027813809804001e40b2038,4,0xab617045490c35⟩,
⟨1163,0xda869bc49623007083681b00c905c02a413c09c04382000e2068,21,0x1899316e4f5c87c895512e624346808cba2d2634ec7ea110e1fda4f58cb18c8329fc6578cad98e1⟩,
⟨1269,0xd37e5dc4960f804f0270130059,7,0x17486e5056932bc656ccae995a⟩,
⟨1119,0x3376267125830413c09c04c02000e2011,60,0x19744cc40d096fa1d16444cc6e9344294e39f8bad959b2b5c117c8b88fc8103e25ccc5d98c723a0122c7f690e61eec0044ca504f529fc121c2370db013c228d079604671de81288ad5195d32b45e40cb5997532d8658c21c8a5b32bc656c167081a0870276418e05f832a26540ad48004⟩,
⟨1159,0xcdd899c4960c104f82000e2011,58,0x68088e21c3a233865d10d515603b14485090b157211e83110db018b2124051a0c35313043c88eb18cd321843985aa0b4c086e207ca1b0637287851309eb0ef409442f54ad515a9329e3c1040d0438063817e0bc8185232ea65b0cb18e6314b60b384ec995e32b66540ca88004⟩,
⟨1341,0xcdd899c4960c104e82000e2011,62,0xb7f96032e165ce8b0e8ec01c722428a14847a13ba18886d809e118b2124051a0f2c186a43c88eb18ce326a64305a80b4c086e207ca280635284e505ca0893d61de812885ea95aa1e086574cad179032d66148cba996c32c6398c21c8a5b32bc656c167081a0870276418e05f832a26540ad48004⟩,
⟨1342,0x92c2000f206d03601820b70548280132087,9,0x11df28c04228c4a109e213856a88e20004⟩,
⟨1119,0x66ec4ce24b06082000e2011,36,0x28c0633421b8f700a7c11b87960a44272c119c22f853d090e3bd02510bd52b546574cad179032d6658c21c8a5b32bc656c167081a0870276418e05f832a26540ad48004⟩,
⟨1127,0x337624b08003841820b704c82040e2028,36,0x277418e48ac881f1fd241d484818941ee0633cc668b572b6e58907b30f5f1dda3bb079611ca272c17e09eb0bd52b546574cad081a2f2065accb6196332bc656cca80004⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨1134,0x1b50d37892c1c20da06c830415209e04e026010207103400dc022005,31,0x51403bd96142d9c086473f0cba0ab6589002980c8019812401618f5f186a3bb071e8df91b600c702fc17be301865d4cb619631cc6296ccaf195b⟩,
⟨1159,0x359224b08003841b40c105b82a414009e04e02040f2071,24,0x2b665bfcb7d161727de4f5cc9e1898319c63345ab94502b6e58907b30f5f1dda3bb09eb0bd52b545e40cb61963⟩,
⟨1159,0x6d4359224b08003841b40d806082dc1520a004f0270102071,13,0x11df28c011a4c9615e41e383c8079784872b54658cbc80004⟩,
⟨1341,0x2310fe07b02000fd07d03e41e00e106082f01700b205602a4138098,7,0x4c9ca97133b2c425934b0b1798⟩,
⟨1342,0x19bb08003841b40d806082dc14209c04d826010207803881a0050011,40,0x123e125c7628d012c5e56c4ae80ebc1de43d7c29e93ef2b36518ca3214d1103e25ccc9b9914327811a4c95992a2a0a3c707900f2f1de856a8ca8881a2f206148cba996c32c66578cad9950⟩,
⟨1343,0x4001fe0fa070835c17c0b805b82c814c087,7,0x631cca093582b6641e8b8a95c6⟩,
⟨1404,0xd37899c49610007f83f41c20da05f02f01760b8054827813809804381e4040011,37,0x106a22e214d07f685d8048430d404680d701f00b04c5d855b326c64ec6dd16172e205be829f93ef2b364f5818e05f82f7c65d4cb6196332bc656c00810e62b5227844ec8004⟩,
⟨1134,0x3376267125836818209e04e021c0e2011,37,0x18d131382d789eb881f0af856dcb120f661ebe3bb4776053e0ef6121c23713d617aa56a8cb6196308722068233845f14b66578cad9951059c10e0ca809d9063817e0ad48010⟩,
⟨1159,0x69bc2000c105f02e01600a904081e40e206802d0100022005,15,0x31280660c3523ac2d78b120f5f1dd85e40cb619631aa06578cad8004⟩,
⟨1159,0xcdd84001fe0fa06f03041740b704081c40d005a02000a0022005,14,0x41299412ba056f879784872b6e56a840d196332bc656cca8081f⟩,
⟨1134,0x19bb133892c18209e04e021c0e2011,40,0x14b257d05ae84692f3043c87900f2f2c483bb47790f66090e207ca0013fd0c723738237001027ac2f54ad5179032d8658c21c8a5b32bc656c167081a0870276418e05f832a26540ad4845f⟩,
⟨1134,0xcdd899c4960c104f02700e2011,42,0xa8184f51b605c4010c877b1b740b04a300dca0ad218e4c9518cd329410dc7b80f7608dc4f582510bd52b542068bdf197532d8658c233845f14b66578cad9951059c10e0ca809d9063817e0ad48004⟩,
⟨1159,0x3376267125838418209f04802040e2028,39,0x45c07f5906a289a3d987768f2c314843c8c6698b820ee43985aa0b4e086e207ca1b0637287851302fc13d617aa56a8ad4995d32b42068bc8196b32d8658c52d89d932bc656cca81951⟩,
⟨1342,0x6d4353a1fc08003f41b80bc03c81a00b00500248044010005,10,0xb0a0e7e1974014c064180c32ea65b0cb1995e⟩,
⟨718,0x337626712583040e2011,63,0x3898b8592b62dfe5b5c7170e391b6014f8a148f661ebe12401618eed1dd830d4796190c31ec475887918d1319c00405a60b50086e207c5a40635284e505ca08846e090e117c21c8a5b1cc60b38cb6196b2f20658c40d195d32bc10e0cad195b32a265409eb031c0bf0276477a04a217aa56a8ad48004⟩,
⟨1081,0xd6483300d8059028013403600c,10,0x6a80bef0c580d8c1b3181932ea65b0cb1862f⟩,
⟨1119,0x6f5c0f2071034019409a005,2,0xd08e8b⟩,
⟨1134,0x7f02000fd07483941b80bc,3,0x5874bb59764⟩,
⟨1159,0x22911088743f81a808003fc1fa0f207083041740b705802a413a087,23,0x45c08350fe220044a0c8f2940f2dfe58b0bb6176e2ea611b887715b72b544398a089417285264f0c4f8004⟩,
⟨1404,0x19d008c02a413c090038810006e005,2,0x592016f⟩,
⟨1412,0x5e00fa07903881a00b0037,4,0x15063bb078809e1⟩,
⟨1430,0x2f007903981a00b0038,3,0x2a0877f0efd⟩,
⟨1441,0x8142f007903881a40b0038,5,0xe6715143a607548e83⟩,
⟨1444,0xdebea7419807903881a00cc005,4,0x8be39e065d195e⟩,
⟨1446,0x19d008e02a40e205c01e0074022005,5,0xb240eec10c004d84a2⟩,
⟨1502,0xd3703c41620a904f0270120021,3,0x1d045ad1950⟩,
⟨1518,0xd3767444960bb008803c01a005,7,0xea444b863f00e801ccca80ad7⟩,
⟨1595,0x1a6e12585001800bb04000e0060020,8,0xc7e19c434c86d732a058405b41611⟩,
⟨1595,0x34dc24b0a003e01800bb04001c0060020,41,0x1241c323088bd889b0134665d4a8c10751e5c3cb47978ed40e022b7854e0a9a0c76274c3688ad70c724fb431a93eb0c6e17e09eb152216d058440080f8a2ab454e8ca8196032ba6564ca99610⟩,
⟨1609,0x34dd9d108003c81920be05e02c0152040,5,0x11d616bc53b45b38004⟩,
⟨1610,0x6df34dd9d106d036415009902d0104060005,18,0x5bb0f2e30b865d4bf097e4027831fc70c8c2f27826580cae995932a665accb8081c⟩,
⟨1616,0xdbe6c843500f105c02a4122087,3,0x41309781518⟩,
⟨1617,0x1b22d6384001d00de06e03681ae0cd06482a410e060,9,0x190a31be38fc8c696911fda446c71e0e44⟩,
⟨1618,0xd7b6b1c3900e8070836019a0c9044021c0ac054,5,0x111b1a9246348901691⟩,
⟨1626,0x6c8c1e007901800a4032005,5,0x88302085f90cba996c⟩,
⟨1631,0x34dd9d00588244080028,5,0xab82c202b683f70b6b⟩,
⟨1633,0xd3769073a024b,3,0x2ae0b080ada⟩,
⟨1644,0xbf02000fe07a03b0178082037,2,0x4fa0b08⟩,
⟨1645,0x1b50d9183000f20760388104060020,8,0xdae5fec57a1975176065b054e0bb2⟩,
⟨1646,0xdd584001e40e106c03401780bb05b828013e09604701f80f8060,7,0x38a4c548e2c24ee583c7b30f5f⟩,
⟨1667,0x2b00780398164090018,3,0x15546c20d6a⟩,
⟨1703,0x494140030816407803801b80cc060027,7,0x1b543ac0da72e981f0c3e30b6b⟩,
⟨1708,0x19a206082c4030010,4,0x259c102c2b7994b⟩,
⟨1905,0x6f5c0d806802080c005a029,11,0x2c81f606a00a1c3bf8796109e0c7845a17e4⟩,
⟨2024,0x34dd9d112503241760b1053026410e036,14,0xc61189213804298acd90752e98274c4ec8bce17982f1cb1f8b6b⟩,
⟨2054,0x10a813409202d0120050010005,3,0x6c03e8180⟩,
⟨2055,0x3c81940c20560248104052005,2,0xa98bab⟩,
⟨2066,0x19d00a0027812008002080f006e030,5,0x6d50d5a1d0c34c09e0⟩,
⟨2085,0x44a0da06b03501780b805902b0150094,5,0x1321291e5e28bb496f5⟩,
⟨2114,0x45a0d805c0280132094,4,0x20c03dd0c4b0004⟩,
⟨2197,0x1e008003c41c20d8066828013a060,3,0x38d4a0f16c6⟩,
⟨2293,0x46022108003c81de0e607083681b00d0057028013a060,9,0x16db2a9e5be0b7f94211c6c38d4c86191d⟩,
⟨2297,0x10007903a016009204101800a4048008,6,0xc2e0a832fc221781448a9c⟩,
⟨2298,0x6b241f808003c81900b0041,3,0x2e247841963⟩,
⟨2299,0x69b32ec11002800e80600270100044010005,6,0x44c03b800e8020c11504a2⟩,
⟨2371,0xd3603c416203b,5,0x163f15b42b58cab9953⟩,
⟨2540,0xdeb6ea41f20f107403041760b705882040c2041,13,0x1585326e64f0c95992a2b7e57407af0f6517582eb45e70bcd⟩,
⟨2551,0x3fc1fa0f907883a01820be05e02ec16e0b1,7,0x5614c9b993c325664a8adf95d0⟩,
⟨2572,0x3f41b60be05e02ec1640ac0500274128090,4,0x254c4f249f0960d⟩,
⟨2614,0x69b334412807e83e41e20c10588260082011,40,0x86619c4bd6865811f64ab8692192c2e983924b2405251d6e0ba4143897312862f545e395532a6a04b012100d71b6000e016103250eec1288ca985bb0ade0044ca5194b109e2078a6f8004⟩,
⟨2631,0x1baacd108542300fd07c83c41c20d806082c413006102080e0022008,19,0x4ab8c9606582c9001cc61c8027022025cc25104a300226528ca58bc72aa654d42b78004⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨2631,0x37559a210a88402300fd07c83c41c20c1058826008203a01c0080022008,27,0x5628b240e35325856e495714290cb00260ad482581c92291c2510bd5179e2f1caa9953501ae36c001c056f00226528ca58004⟩,
⟨2540,0x6f5b4d99a207e83e41e20c10588260082011,62,0x3360de91ea443349e718a927b43d94c9788f713ee59204f6159b02de30e429980ef2b522764088174c0b6c291cbfb986d2fc25f80bf117de146c36c001c02420b76035c3bb056f12e6128c95c84a200223dd8ca9894317aa2f1c5e70bcd2a3e54d4aa9884f05842078a6f83253294652ccba8004⟩,
⟨2631,0xcd104001fa0f906c02f81780bb05c02dc1580a80500274132090,16,0x29244c8cae41895108428302b111c2267a3dd8ca5194b2f301790acd8004⟩,
⟨2632,0x8003f41f20f106c830417c0bc05d82e016e0b10500274132090,20,0x29224c90c9795bf2b1c5704b10962027de4a9cc9c082514184cf4a9a94df2f30566c9db93b9⟩,
⟨565,0xd3666884ce0fd07c83c41b20c10588264082011,66,0xafa992c1c845730c9c1936046a3a38b260c9419843b001a688981a4c0ea436a860d0c40378831d022a043c026c19d009730885f04bd697c72fee10cc03980d80ce21d0832c0a48278625cc2510ef412862f545e78bc7179c2f305e6951f2a6a554c42782c2064a04b040f14df00226528ca58f642f302764ad48004⟩,
⟨565,0x69b334426707e83e41e20c10588264082011,58,0xb24992c2b9864e0c9b0e8e2c9832506610ec0069a22601d4860d1bc418e8115021e01360ce804b98442f825eb4be3843300e6036033887420cb0291c11a95a912e6128877a094317aa2f3c5e38bce17982f34a8f95352aa6213c161032502582078a6f80113294652c7b20004⟩,
⟨2631,0xd3603840c204101800a403a011,17,0xd270454026cbd697c7086601cc33884a232966530ca9884f058401a8009844f⟩,
⟨565,0x1a6c07e83e41e20c10588264082011,22,0xc4a0562255c196052393c32e98392411a85e412e612887c8994c32a62f545e38bcc2aa654d440f14df⟩,
⟨2540,0x34d99a207e83e41e20c10588260082011,3,0x5f904f60a36⟩,
⟨565,0xd3603f41f20f106082c4082011,4,0x13d808d4ca61953⟩,
⟨2540,0x37817c0bc05d82b014009f04e8250120087,4,0x31484a9886693da⟩,
⟨2085,0x22506d03581a80bc05c02b0150094,3,0x5680b7a8825⟩,
⟨2614,0x6eac1fc0fc02080dc060020,3,0x5fec3681975⟩,
⟨2633,0x22406d82f01760b10500274128090,2,0x9f092a7⟩,
⟨2634,0x3755b4ed9085e01f008003b01d0070029,3,0x2a544470f2e⟩,
⟨2774,0x22d07603701b40d0067033411804c,4,0x195a5adcc7598e5⟩,
⟨2827,0x7e02000f907403941b00b8,2,0xaf5176a⟩,
⟨2934,0x1b4ed9084001f20e806c02e0052025,8,0x32542c2c7b80e7d00201e600960004⟩,
⟨3095,0x10481d007803801b0090036014,3,0x187825d84c2⟩,
⟨3198,0xda7eb1f4de0e10688244100030,13,0xc70121a30d46808cba1dc44c20988130e262834eccaf195b⟩,
⟨3231,0x6d3f58fa6f07f03c019c08002f013407c030,5,0xcbf11fe3b88680995b⟩,
⟨3232,0x4620d805b8280132091,6,0x7f1915920ea625c7ba8004⟩,
⟨3233,0x23107982f01700b205602a0138098,6,0x992149126765e28bb49709⟩,
⟨3234,0x6b233a20f007383301900a8040014006e030,19,0x3b94488984e32ea3a00bf017e432c0217c1800cb932ba30d0cac881c32a60c9ccad995e⟩,
⟨3236,0x334809c04c0184082021,3,0x1508333858c⟩,
⟨3310,0x1bd7d3767440e2068026810407403801b80c0052005,8,0x112e0d583d880590efe0a64bf2012c⟩,
⟨3311,0x4001fa0ec072834019a0c405e027412204c,6,0xc75193919525850a0f9250⟩,
⟨3418,0x6b241cc066,5,0xe8e2eb439e0bc81963⟩,
⟨3596,0x49417004001c40d006701800a404e021,7,0x1d50ba60e49124227643e707b5⟩,
⟨3597,0x12806402600d003801b80c0052026,13,0x56e329a0b581930c3506041e8c14b194a002204b03bf8004⟩,
⟨3598,0x35922670fc04001f20710338184082029,34,0x3a9092114263a683618f662ba05764706879d0f6a1e0441d087a2fc85fecc29187332ea65b04f009d91c9a2ea8bb50e7e1d02658ccb88efb2f203c20ad595a9⟩,
⟨3666,0x37ae07f03881a00ce06102080dc060021,7,0x1d484908a131d346148c398baa⟩,
⟨3598,0x1ac913387e02000f903881a00ce06102c0104060021,39,0x6240088c0f3294242c621056e186a653440e081a1dec57d0aec95d01ecc3948c06185232ea65b04ec8baa1e765da873f0e8132c665c477d97901e1056acad48e0e0b181db47268004⟩,
⟨3667,0x33e0e8072832416e0a9,7,0x3f207f698b81ee26298c528004⟩,
⟨3669,0x4620e8072832416e0a9,5,0xfed1f903dd4c5d8004⟩,
⟨3722,0x359226607c836419209d,4,0x284e5d30b5096a2⟩,
⟨3893,0xcdd836415008003c8184082005,25,0x93a0c441dfc5ea93d60bf01f3c0ab8d9510cc21f00960db4103436c07820a9c2fc8617ccba996c32c66578cad9950⟩,
⟨3894,0x19bb12582e81620a90488200082038,15,0x548c9748ab90c3a4b9c4b997fb32ea65b0cb1995e32b665402fc0bd5⟩,
⟨3895,0x19bbcd209281b20c90548218030010,24,0x2b525d309cf13b325dc15b8205194a1eec62d87b814ed2c7e5e3cca8995d32b23e44cb194fe32bc656cca80004⟩,
⟨3946,0xd9189281b20c9054827c13208603c81840b0021,18,0x3bf15a91b2c537ca20174c1dc44ecc72698cd1ee06574cac8f912c7e65a8cb60004⟩,
⟨3895,0x66ec4940d906482a410c0790308160082021,40,0x281c5a7c8f3974c29785254bb015a922ec45c87bf0f7c25dc15041eb0f6a0d2e3cdc3bd869c0cce3dc8ca5189e316c3dc0a76963f32a26570cb194fe32bc656cca803d40b183dd82278004⟩,
⟨3946,0x24a06c03241520a004c0218030010,15,0x5e3c7be995125dc65341eb056e32943dd8cae99591f2253b4b1f8004⟩,
⟨3946,0x24a06c03241520a00430070030010,21,0xf7d2f1e6544ca692ee0cae0f7c99e91511ed46528c490f7032ba65647c894ed2c7e0f507bb0004⟩,
⟨3961,0xcdd89281f00c905482180c2021,13,0x196332bc3cbccad8f3732a036c07b506670b18113c5b5877b⟩,
⟨3962,0x9281920a904c82180c2021,27,0x453c99e93690cae1a58ca68f792b525d309d993b431243dc0ca5994a0d3853b4b1f83d41eec3da8333858c089e2dac3bd8004⟩,
⟨3722,0x4940c905482180c2021,37,0x15a922f83a2878e978f32bc3de479b995125dc656cca6854107ac15802b70f7a1b603da81ea077b1eea62d87b8195d32b23e44ca6194b32943dd8b1f844f0b18199c5b58004⟩,
⟨3895,0x1b7ed91e6ec4940f905802a4110086,25,0x15f429922970ba6176013a456a4a4b94a722f845d88b90f75316c64a87b814ed2c7e546cbc7995132ba65647c88004⟩,
⟨3946,0x35920f907083641820b8058028013e09d04882180c2049,17,0x124f23ce48d4a1f143927b6515072e972018c23dc8c4f18cd1ee0505ccb18004⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨3946,0x69bf37624a07c83641520a004f82741220860400184092030,28,0x5583108763145428803da81720f371e7663347b814ed1b603c10cae12ee282e58fcbc7995132ba65647c8996a32c66578cad8004⟩,
⟨3946,0x4940d906402a414009804302000c203000f0070030010,29,0x1454287e31845ba13851ed4658ccaf141725dc30d4782195b0d2e65342a083d60ac015b8ca50f76319a63dc7b80b6b29da58fc6d80004⟩,
⟨3202,0xd3789283800f807882e01600a004f82000b0049,13,0x14542c4850fc6410b7316e83cbc5b5963f1e08658ccaf195b⟩,
⟨3961,0x66944941c006c832015209904001c004201e,20,0x2b521df8a20174c2ca44f0c64114df1dcc658ccaf0c3532b6654034b994d0ef653b4b1f8db0⟩,
⟨3962,0x13382c015209904b822010c080038016008201e,17,0x195e32b6658cca80a0b0d2c45d89b493762b522764c5b0f70329665287bb0004⟩,
⟨3946,0x4940d905482180c2021,44,0x23ce493c94f93ed227e4c7091a14541cb2397472f974c1ef4453ca0b933d25dc159032b840a1ef239347b50db00ef63dc8ca50f7631106248c4f18cd1ee01cc4227869c0b18199c3928b6b29da58fc7450004⟩,
⟨3961,0x19a406c02e01520a00430070030010,11,0x4cf48a885640cae15b8205194a1eec62487b80004⟩,
⟨3962,0x66ec4940d8054828013e0990430184038010,37,0x136f26385150a120a5c2e982748ad4936926d44c60a0b933d07be4b14a6f8ed91dcc3934c49189e316c63347b814ed2c7e6570bc7995132ba65647c8996332bc656cca80004⟩,
⟨3967,0x9281c20a904301c00c2021,43,0x579cabd8c822c9c31f83ac18cd323c64a87b807310e4a30d4745196a25dc0f587bd06970d383dd87730ed932c66578cad99502f1e6544ca68f791ed453b4b1f86670b18113c5b5877b32ba65647c88004⟩,
⟨622,0x4940a904301c00c2021,39,0x3cbc4fe026e13b25d307bf8ed91dcc6334c950f70186a3a28bc7995132ba65647c8996332bc656cca812ee07ac3de834b869c329a3de4a768f6a0cce1dec7bb058c089e2dacb1f8004⟩,
⟨622,0x24a05482180c2021,42,0xb2b15071ecc39f8492091c2c903bd87978c7012003108137197532d8658ccaf178f186a3c10cad995132a065347bc8f6a1d1453b43bd992a1ee06574cac8f910e62113c2c606670e4a58fc5b58004⟩,
⟨3722,0x6d4359224a0fc03e41d00d803881a00c2021,23,0x39484ec8f662e985958b278b0b1cfc2b905718dda1ebe5920afb87310e4a1ca8b1f8b6b30d865d4cb61963⟩,
⟨3946,0x6b244940790388184052021,7,0x1d60ba6085110aa2dac43d1963⟩,
⟨684,0x4940d804301c40c2021,39,0x1d60ba602ac13b231081630302186a5ab87450f2f1ed4658c43d178f32bc2068ca8832632b665342b0056e1c9a3dd4ca50f7632543dc0cae99591f221cc42c607252c7e2dac1370004⟩,
⟨3722,0x6c8c4940f906c02180c2021,53,0x139007be0f588f892ff2b023b00573075a2dec5d30bb8170a2c4e3c50ad4975a1ebe57a8aee95ca16165c78b2417771e4c61b0b2919751dcc65b07bb0f741ee63dd4c4f191e32543dc0cae99591f221cc4227858c0cce1ca85b582ac1e7657dcb1f8004⟩,
⟨3722,0x4940f906c02180c2021,39,0x493c2a0143726de5150b27974c2b524da498c1417267a4b3832b840a0d2c65342b0195032b66578cb18e8a2bee1decc4918cd1ee06530ca5994a1eec58fc227869c0b18199c5b58004⟩,
⟨3946,0x364424a06c02180c2021,58,0x15b8be2301432e442497e225741d603aa02992e983ad461a09d32b52466c172136922a24c60a0b933d0cae10289d20696329a20702b0195032b6657878319630ef66248c4f0f703298652cca50f7632d06580cae99591f221cc4227869c0b18199c392963f16d609b87450004⟩,
⟨3962,0xd9187802000e106c03401820bf050027c13a09703c8160082030,5,0x142912045188a1f9373⟩,
⟨3962,0x36460f107083601820a8050027413209104302000f205802080e006001e,24,0x11140a7040d19500d2c3de88cd82e4259e454498c1417267a6248c6699071ee0652cca50f762c9c4e9098a0004⟩,
⟨3202,0x364624a07c03841b00a8050026412208604001c00c205801c00c003c01c,35,0x45848cd8ecb186a3738bc78c821b686544ca80697329a195c7bd1314259c3dd4ca50f76312463347b8195d32b23e445b58ee61514617ccba996c1e5e4e90b1f8004⟩,
⟨3202,0x364624a07c03841b00a8050026410c08003801840b00380180078038010,22,0x17211510538654099e887c329a0f7c1f6040a19044e907bb18921ee058fc545185f32ea65b07978004⟩,
⟨684,0x4940e106c02180c2021,40,0x28a23d984e90a85108c21f040d141725fe65342a083d60adc320854507580ef665287bb18cd1ee01cc4227869c0b18199c39287272c7e2dac1370ee605583cbc745185f32ea65b07b50004⟩,
⟨3202,0xb7054026010c08003c80dc060018,10,0x418995e1034656cca685600adc65287bb0004⟩,
⟨3962,0x66ec16e0a804001e406e030,5,0x195e1062656c40d1950⟩,
⟨684,0x24a06c02180c2021,31,0x4c6099e93690cae1a58ca68f7a190456a8ad489d92e980ab07978f6a1d141decc490f70329665287bb07310d38163033387252c7e2dac1370004⟩,
⟨3722,0xd91e6e84940d905002180f206100f0070030010,30,0x927923423ce3974a1c943e288051506cb0ee6282e39349d212ce0cae15b82050696329a3dc8c4f18cd1ee0652cca50f762c7e36c0cb60004⟩,
⟨3722,0x6c8c4940f806c82a0140086040018407003000f0070030010,21,0x77f0f4007d853e029c0000219843e0f3510340c98ca80e8a1514617cbf219751e5e65b05b58db0⟩,
⟨3946,0xd9103841b20bc04f8274132086,9,0x13db270e4ef0c4f0f7032ba65647c88004⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨3722,0x4940f806c82a0140086040018407003000f0070030010,51,0x28c87970ee530b865d4bf097e405fc3ad461a11a6229e4da4a2a15a913b25100ba60f6a282e4cf49670657081439349d20696329a20702b0032732a0656ccaf19631d146248c668f703298652cca50f7632d26580cae99591f2258fc6d80004⟩,
⟨3946,0x34dc24a07c836414008600f0070030010,37,0x119524e448c09ed93bf229e59489b494542b52505c99e92ce28805d3032b840a27861a58ca6856032a06248c4f18cd1ee062987b9195d32b23e44ca5994a1eec57dcb1f8004⟩,
⟨3967,0x66e849410007002e01400990430078038010,15,0x5150a0b92ce2880195c2050696329a63347b8194b32943dd8b1f8004⟩,
⟨3969,0x1a6f12503e41b20a8050026410c0610180078038010,19,0xc0840d03261efe2764ba60ec627864ed07268f3b2bee58fc782179032d4658ccaf195b⟩,
⟨3598,0x49410007002180c2021,60,0x1acc3d7c572160d1c1c4f2cacd887e1dcc4bec97f94541ee46334c950f700e5436c0afb8f0432d8658c1eb1417288056a49ed96a10d2e15046ad969e2d380c084ec974c10340c98ca6856e1f0265287bb195e32b63da8745026e0e4e1c94b1f87310558199c2c6069c089e2dac3bd8004⟩,
⟨3598,0x24a07002180c2021,44,0x15c83768729087e1ebe3d9876316522caa595870709d92e981ca879d8f042f2065a8cba996c32c66578cad881a329a15b87c08f6a1d141c9c39882ac0e4a58fc333869c089e1dec2c60b6b32943dd81370004⟩,
⟨622,0x12502180c2021,34,0x181888a186a5a883aa0e0e10340c98ca6856e1f0265d4cb6196332bc656c7b50e8a1b600ab013707270e4a199c2c6069c089e1cc4b1f8b6b0ef665287bb0004⟩,
⟨625,0x1b4fd64e6ef34b97712588901f20d90608280130091040018405201e,19,0x9c476302c6169c30d497d96a10c6e513034b93d6063817e05ea8f3b2bee5e407841950⟩,
⟨625,0x369fac9cdd83e41b20c104c021810006803080a4042018,32,0x1884087076302c6169c30d497d96a10c6a509c2b486140d8209c41eb04540adc1dec7b9194a1eec4f5818e05f817aa09b879d95f72f203c20ca80004⟩,
⟨684,0x34df97712583801b6021,3,0x1de8a261427⟩,
⟨625,0x1b4fd64e6ec1f20d9060821810006803080a4042018,9,0x13c204e20ab0ca80e6304dc65287bb0004⟩,
⟨1914,0x1b23d64892c1f20da060828010c070,14,0x8f894601f0e3b187730f74319a3dc079d95f732d45e407840004⟩,
⟨3598,0x19bb12584001b40c105c0280122086,6,0x97d94601f0e63347b80004⟩,
⟨625,0xd91eb273760f9060821810006803080c0052021,50,0x7a30d3015d027645528a9a05320a7417211922d5e32e861a8cc41884376868089241ebe24647b316552cac38381eb04541c9a1de813882ac05ee656cca8077b32943dd8c6e0f701cc60c702fc026e2bee65a8bf2186c32ea65b0bc80004⟩,
⟨625,0x6c8f5920f9060821810006803080c0052021,10,0x726877a0ed83e3c138877b32943dd81370004⟩,
⟨3722,0x6c8f3740f906082180c2021,14,0xb290ee61f0e3934967076c0ecc3e3c3bd994a1eec09b8afb8004⟩,
⟨625,0x1b2307c830410c08003080c0052021,14,0x43d02710ef46578156195b32a03a283bd994a1eec398c1370004⟩,
⟨625,0x7c830410c08003080c0052021,56,0x424000015d0052188609f04ec879c05320a78c0617e418a4217c7af8f6632ea30d0772919b05c83b18b2916552cac458c7c393c01c9a4b383b60dcf0ecc3e3cca8195b32bc3c18bc7196304e21dec7b98f7532943dd8cb0195d32b23e4418e05f804dc3cecafb8004⟩,
⟨3946,0xcdd03e41b40c10430184050021,21,0x7fd32b64668caf11632f1c658c9e08e8a0ed81d983bd8f7332943dd8cae99591f2209b8afb8004⟩,
⟨3969,0xd3783f010007f0388184092030,3,0x24906210c70⟩,
⟨3973,0xcdd892c1f20da06082a414009104302000c2030,34,0xb5095e92992529cbad117622e43df88cf8c351f023d98b2a965625dc3838c5b192a1ee057dca8d0f752f1e6544cae99591f221de8cb6196332bc656cca80004⟩,
⟨625,0x7c83681820860400184060021,20,0x7b815e82bf83d61f0a1150726877a32c66578cad881a32a03da83bd994a1eec09b81388004⟩,
⟨3973,0x24b070036c10c021,6,0xca802ac1f1e65287bb0004⟩,
⟨3974,0x66ec4480fc06082a413609104001fc0e205c018808403a01b,27,0x48f8929153b197422a4a4b995619ae22c07600e7e15722b9c57186090c0c6544c36197512e61c987af996c32c66578cad9950⟩,
⟨3979,0x1a6f07403941700b0054828012208603881840b400a,11,0x8706210c7005c830d48b90f7e292e62d87b80004⟩,
⟨3980,0xcdd83f81d00c105d02e01600a9050026c12208604001f40e20610200070036018,42,0xa1594d011ce22a444b08b615c639f8bad0f8b32ac2d3c55c94170c28184436085410a6a65287bb18b6319a3dc0c648f7206385e3cca8995d32b23e44726986c32ea65b0cb18dda32bc656cca80004⟩,
⟨4080,0x6d434de1c807e03e41e40e8072036815209104001c40c2058,24,0x231259f8b50919f186a2f945fc84d72e2035406dd04e51b842b8c73f175a30d865d46ed0f5f32d8658ccaf195b⟩,
⟨3974,0x19bb07c830415209104302000c2021,46,0x6210575186a3e2c7bf0ff00b203e307c30f7231b83dc09eb031c0bf02f543bd183b32ea1c987b316561bb43d7cb2a8f8712e609c43bd8f851cc609b8afb996c32c66578cad99502a343dd4bc7995132ba65647c88004⟩,
⟨1108,0x9804802180c2021,9,0x3dc0af415fc1eb045404dc65287bb0004⟩,
⟨3974,0x66ec1f20c104302000c2021,29,0xd501ad8188831189391f0c37687af96551f0e25cc13885f827ac57dcc36197532d81150726877a1f0a398ccb1995e32b66540137077b⟩,
⟨1914,0x33760f906082180c2021,15,0x3dac7070f8608a839343bd196332bc656cca8077b1f0a398c13715f7⟩,
⟨3974,0x3645af4d63e6eb2ee24b0e006602c00fa06c03041700b0050026410007f03081700a8049,18,0xa0b8b4f280429309b495a913b2311098c0d1e267e35f86ae0d451cc62f546290dcf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨3979,0x6f5f69db21d3767440fe06802480e806e0310148028010007,11,0x235444b8a3a060c1e5873c827d052e083842297e4⟩,
⟨3974,0xdebed3b645af4d63e6eb2ee24b11007003300fa07c83601820b0050026410007f03e81a00c205c02480c4052008,32,0x26c230446f482ba1a3c57149b60c4313a627647c580002df806306b60d6d1f0c6580ca6194b1cc60c702fc15f715b2656ccaf196318a4373cc06183b⟩,
⟨625,0xf906082180c2021,64,0x25aa505c65c8d5c0cae333c6b386071f0c217c7af8f6632ea30d0772960204e2466c1720ec62ca45954b2b0f6b32bc458c7c394521b723c18bc71963278239349670f6a1d141db06e78766329a1de8afb8f3b0ef63dc47b9994a1eec6248c4f18cd1ee064c87b9196032ba65647c885f81f0a398c1370004⟩,
⟨1914,0x358e17807c03c010007003401840b4029,5,0xa8e10a03b507711960⟩,
⟨3722,0x1b4ed6385e010007903401840b4029,2,0x5470850⟩,
⟨3946,0xd9166e818208603e81840ba021,26,0x96a94171972357032b8ccf1acc181c3bd989e1ee06574cac8f910bf065343b319631b723e147318dcf04dc65287bb0004⟩,
⟨3974,0x6f5f69db21d3767444960fa04001fc0fa06803081700b005702480e8062029,19,0x39e40cb81491160000044b8f8b11a227646220d1e1afc398cbf2183b30e60b1818e05f8⟩,
⟨3974,0x37afb4ed3766e818208603f81f40d006102480c4052021,54,0x65e0c0d17c20ae815b8d1e188627647c58000031835b06a68f861ed436e4cb519603298652c56c980c30763140163031c0bf058003bd185f1ed639346e7827132ba65647c899321ee43e1c7c28e6328a44b383b3077b319a3dc09d2076c04dc65287bb0004⟩,
⟨3974,0xdd5e9bb3740c806082180fe06102480c4052021,37,0x2a710a03cb4cb80f861ebe594c3bd0eb5058c223cca6194b063817e07268f6b1f0e4b383b3077b1f0a398c9d2076c30be65d4628027132ba65647c88dcf04dc65287bb0004⟩,
⟨3980,0xdd5ed3f4dc10107c03a41820a904301c00b0040,16,0x13a62d6c51995131e5a3b88cb80f7532ba65647c8994c329665287bb0004⟩,
⟨3980,0xdd5e9b849610107f03e01820a9050026412208603081680b003a,45,0x14c725923a4855a8e9f1552515c6ca8a8e2e963b907678efb2a2e5e507858f8c1d6e2cc48cd0f75316c6508cb0195d32b23e44ca6194b32943dd89eb0e6317aa3934a2912ce319a3dc09d20f6b30be65d47b30004⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<101 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7600e801c8038006e00d801a8034006600c8403053e041800c401808fb005e00b8016802c005607b401500290050009c01300250048008c01100210040007c00f001d0038006c00d00190030005c00b00150028004c00900110020003c007000d0018002c00500090010001c0030005000600080008000 else (if page<2 then 0xf201e003b807600ea01d003980720bdc01c4038006f00dc01b4036006b00d401a4034006700cc0194032006300c40184030005f00bc017402e005b00b4016402c042c00ae015802a805400a601480288050009e0138026804c009601280248048008e01180228044008601080208040007e00f801e803c else 0x17002dc05b00b5016802cc05900b1016002bc05700ad015802ac05500a90150029c05300a50148028c05100a10140027c04f05a6013a027004d809a0132026004b8096012a0250049809201220240047808e011a0230045808a011202200438086010a021004180820102020003f807e00fa01f003d807a)) else (if page<4 then 0x1f003dc07b00f501e803cc07900f101e003bc07700ed01d803ac07500e901d0039c07300e501c8038c07100e101c0037c06f00dd01b8036c06d00d901b0035c06b00d501a8034c06900d101a0033c06700cd0198032c06500c90190031c06300c50188030c06100c1018002fc05f00bd017802ec05d00b9 else (if page<5 then 0x26c04d409a0133026404c4098012f025c04b4096012b025404a40940127024c0494092012302440484090011f023c047408e011b0234046408c0117022c045408a0113022410440888110021e0438086810c021604280848108020e041832d01050208040c0810101020003fc07f00fd01f803ec07d00f9 else 0x2e405c40b8016f02dc05b40b6016b0af805a80b4816802ce05980b2816402c605880b0816002be05780ae864a02b8056c0ad015902b0055c0ab015502a8054c0a9015102a0053c0a7014d0298052c403814a029205200a38146028a05100a181420282050009f813e027a04f009d813a19dc04e409c0137))) else (if page<9 then (if page<7 then 0x35c07e40d681ac035606a80d481a8086a069c0d301a50348068c0d1045f034206800cf819e033a06700cd819a033206600cb8196032a06500c98192032206400c7818e031a06300c5818a031206200c38186030a06100c18182030206000bf817e02fa05f00bd8f3502f405e40bc017702ec05d40ba0173 else (if page<8 then 0x3de07b00f50f8b03d207a00f381e603ca07900f181e203c207800ef81de03ba07700ed81da03b207600eb81d603aa07500e981d203a207400e781ce039a07300e581ca039207200e381c6038a07100e181c2038207000df81be037a06f00dd81ba037206e00db81b6036a06d02d201b3036406c40d801af else 0x47008dc1188230045e08b4116022b045408a41170228044e08981128224044608881108220043e087810e821c0436086810c8218042e085810a821404260848108020f041c0834105820a0412082010302050408080c1010201040007fc0ff01fd03f807ec0fd01f803ee07d80fa81f403e607c80f881f0)) else (if page<10 then 0x5020a0013f827e04fa09f013d827a04f209e013b827604ea09d0139827204d809a8134826804cc0994132026304c40984130025f04bc097412e025b04b4096412c025704ac095412a025304a40944128024f049c0934126024b049409241240247048c0914122024304840904120023f047a08f011d823a else (if page<11 then 0x5860b0816082c0057e0af815e82bb05740ae415c02b7056c0ad415a02b305640ac415802af055c0ab415582aa05520aa015382a605480a8c15102a105400a7c14f029d05380a6c14d029905300a5c14b029505280a4c149029105200a3c147028d05180a2c145028911f20a201438286050a0a101418282 else 0x6080c0c181030106000bfc17f02fd05f80bec17d02f905f00bdc17b02f505e80bcc17902f105e00bbc17702ed08700bb017582ea05d20ba023e82e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d205a00b3c16682cc05960b2816482c8058e0b1816282c4)))) else (if page<18 then (if page<15 then (if page<13 then 0x68a0d101a1834206820d0019f033d06780cec19d023206720ce019b8336066a0cd0199833206620cc0197832e065a0cb0195832a06520ca01938326064a0c90191832106400c7c18f031d06380c6c18d031906300c5c18b031506280c4c189031106200c3c187030d06180c2c185030906100c1c1830305 else (if page<14 then 0x70a0e101c1838207020e001bf837e06fa0df01bd837a06f20de01bb837506e80dcc1b9037106e00dbc1b7036d06d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a50349069010e41a38346 else 0x78a0f101e183c207820f001df83be077a0ef01dd83ba07720ee01db83b6076a0ed01d983b207620ec01d783ae075a0eb01d583aa07520ea01d383a6074a0e901d183a207420e801cf839e073a0e701cd839a07320e601cb8396072a0e501c9839207220e401c7838e071a0e301c5838a07120e201c38386)) else (if page<16 then 0x80e1018202840408061008200840007fe0ff81fe03fb07f40fe41fc03f707ec0fc81f883f007dc0fb41f603eb07d40fa41f403e707cc0f941f203e307c40f841f003df07bc0f747bf83dc07b60f6835603d907b00f5c1eb03d507a809ac1e983d207a20f407bc83ce079a0f301e583ca07920f201e383c6 else (if page<17 then 0x8b8116c22d045908b0115c22b045508a611482288450089e1138226844c089611282248448088e11182228444088611082208440087e10f821e843b0874291c2198432086210c02150427084c109421204230844107c20e841c0836106820c8418082e10542090410081e1038206840c0816102821a0408 else 0x59c1284250049f093c127424e049b0934126424c0497092c125424a049309241244248048f091c123411a848c091412242440486090a121024184820902120023f847e08f811ec23d047908f011dc23b047508e811cc239020708e211c0237846d08d811ac235046808cc1194232046308c41184230045d))) else (if page<21 then (if page<19 then 0x9be137826e84dc09b6136826c84d809ae135826a84d409a6134826884d0099e133826684cc0996132826484c8098e131826284c40986130826084c0097e12f825e84bc097612e825c84b8096e12d825a84b4096612c825884b0095e12b82568c17084012b025584aa095212a025384a6094a129025184a2 else (if page<20 then 0xa40147c28f051d0a38146c28d05190a30145c28b05150a28144c28905110a20143c287050d0a18142c28505090a10141c28305050a08140c28105010a0013fc27f04fd09f813ec27d04f909f013dc27b04f409e613c827884f009de13b827684ec09d613a827484e809ce139827284e409c6138827084e0 else 0xac0157c2af055d0ab8156c2ad05590ab0155c34185560aaa15502a985520aa215402a7854e0a9a15302a5854a04ce15242a40c820a8e15182a285440a8615082a085400a7814ec29d05390a7014dc29b05350a6814cc29905310a6014bc297052d0a5814ac29505290a50149c29305250a48148c2910521)) else (if page<23 then (if page<22 then 0xb4616882d0059f0b3c16742ce059b0b3416642cc05970b2a16502c985920b2216402c7858e0b1a16302c5858a0b1216202c385860b0a160c2c105810b0015fc2bf057d0af615e82bc85780aee15d82ba85740ae610782b905710ae015bc2b7056d0ad815ac2b505690ad0159c2b305650ac8158c2b10561 else 0x46817942f205e30bc417842f005df0bba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce0b9a17302e585ca0b9217202e385c60b8a17102e185c20b8217002df85be0b7a16f02dd85ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a5) else (if page<24 then 0xc4c189431206230c441884310061f0c3c187430e061b0c34186430c06170c2c185430a06130c241844308060f0c1c1834306060b0c14182430406070c0c181430206030c04180430005ff0bfc17f42fe05fb0bf417e42fc05f70bec17d42fa05f30be417c42f805ef0bda17b02f585ea0bd217a02f385e6 else 0xce619c833886700cde19ac33506690cd0199c33306650cc8198c33106600cba197032d86590cb0195c32b06550ca8194c327864e0c9a193032586480c8e191832286440c86190832086400c7e18f831e863c0c7418e431c06370c6c18d431a06330c6418c4318062f0c5c18b4316062b0c5418a43140627))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then 0xd6c1ad435a06b30d641ac435806af0d5c1ab435586aa0d521aa035306a50d481a8c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c34506890d101a1c34306850d081a0834086800cfe19f833e867c0cf619e833c86780cee19d833a8674 else (if page<27 then 0xde41bc437806ef0c761bb837686ec0cda1bac37506e90dd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d1146c1b4036786ce0d9a1b3036586ca0d921b2036386c60d8a0fbc36206c30d841b0436006bf0d7c1af435e06bb0d741ae435c06b7 else 0xe581cac39507290e501c9c39307250e481c8c39107211ca43e18390071f1c181c7838e871c0e361c6811b07190e301c5c38b07150e281c4c38907110e201c3c38702a50e1a1c30385870a05a21c2438407070e0c1c1438207030e041c0438006ff0dfc1bf437e06fb0df41be437c06f70dec1bd437a06f3)) else (if page<29 then 0xece1d983b287640ec61d883b087600ebe1d783ae826e04e211503ae075b0eb41d647b507580eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd865207350e681ccc39907310e601cbc397072d else (if page<30 then 0xf461e8870687a10f401e7c3cf079d0f381e6c3cd079916ec1e603cb87960f2a1e503c987920f221e403c7878e0f1a1e303c5878a0f121e203c387860f0a1e103c187820f021e003bf82ac0efc1df43be077b0ef21de02ef07770eec1dd43ba07730ee41dc03b7876e085a3e143b6876c0ed61da83b48768 else 0xfc41f843f007df0fbc1f743ee07db0fb41f643ec07d70fac1f543ea07d30fa41f443e807cf0f9c1f343e607cb0f941f243e407c70f8c1f143e207c30d4e1f083e087c00f7e1ef83de87bc0f761ee83dc87b80f6e1ed83da87b40f661ec83d887b00f5e1eb83d687ac0f561ea83d487a80f4e1e983d287a4))) else (if page<34 then (if page<32 then 0x10442084410081f103c207440e081b1034206440c0817102c205440a081310222040407880e101a2030405880a1012202040283f31008200c401080110001ffc3ff07fd08ce1ff03fd87fa0ff21fe03fb87f60fea1fd03f987f20fe21fc03f7865f0fdc10dc3f687ec0fd61fa83f487e70fcc1f943f207e3 else (if page<33 then 0x10c42184430085f10bc217442e085b10b4216442c085710ac215442a085310a42144428084f14942138426884c109621284248848108e2118422884410862104420083f107c20f441e083b107420e441c0837106c20d441a0833106420c4418082f105c20b4416082b105420a441408270ee220984120823 else 0x114010d844f889e113a227044d889a1132226044b88961128224c44908911120223c447088d1118222c44508891110221c44308851108220c4410881110021fc43f087d10f821ec43d087910f021dc43b087510e821cc439087110e021bc437086d10d821ac43508691d141de8434086710cc21944320863)) else (if page<35 then 0x11be237846e88dc11b6236846c88d811ae235846a88d411a6234846888d0119e233846688cc1196232846488c80850231c46308c51188230c46108c1118022fc45f08bd117822ec45d08b9117022dc45b08b5116822cc45908b1116022bc45708ad115822ac45508a91150229c45308a51148228c45108a1 else (if page<36 then 0x123c247448e091b1234246448c0917122c245448a091312242444488090f121c24344860f81121624284848908120e2418482890412062408480890011fe327c47f08fd11f823e047b88f611e823cc4790f7a11e2328847808ef11dc23b447608eb11d423a440908e811ce239847288e411c6238847088e0 else 0x12ae25584aa895412a625484a88950129e25384a6894c129625284a48948128e25184a2894405780dd819f841612840c881368941128024fc49f093d127824ec49d0939127024dc2098936126a24d04998932126224c0497892e125a24b063f092b125424a44940927124c2494492092312442484490091f)))) else (if page<43 then (if page<40 then (if page<38 then 0x132e26584ca8994132626484c88990131e26384c6898c131626284c48988130e26184c28984130626084c0898012fe25f84be897c12f625e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b2896412c625884b0896012be25784ae895c12b625684ac8958 else (if page<39 then 0x13ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7136c26d44da09b3136426c44d809af135c1fa04d689ac135626a84d489a8134e26984d289a4134626884d089a0133e26784ce899c133626684cc8998 else 0x142e285850a866c1428284c5090a111420283c5070a0d07fa282c5050a091410281c5030a051408280c5010a01140027fc4ff09fd13f827ec4fd09f913f027d84fa89f413e627c84f889f013de27b84f689eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d7)) else (if page<41 then 0x14b6296852c8a5814ae295852a8a5414a629485288a50149e29385268a4c149629185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d451a0a33146428c45180a2f145c28b45160584145628a85148a28144e28985128a24144628885108a20143e287850e8a1c1436286850c8a18 else (if page<42 then 0x15302a5c54b0a9515282a4c5490a9115202a3c5470a8d15182a2c5450a8915102a1c2d08a86150a2a105418a820b2c2a045400a7f14fc29f453e0a7b14f429e453c0a7714ec29d453a0a7314e429c45380a6f14dc29b45360a6b14d429a45340a6714cc29945320a6314c429845300f3614be297852e8a5c else 0x12862b5456a0ad315a42b445680acf159c2b345660acb15942b245640ac7158c2b145620ac315842b045600abf04de2af855e8abc15762ae855c8ab8156e2ad855a8ab415662ac85588f8c15602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d0a99))) else (if page<46 then (if page<44 then 0x162c2c5458a0b1316242c445880b0f161c2c345860b0a16122c205838b06160a2c105818b0216022c0057f823315fc2bf457e0afb15f42be457c0af715ec2bd457a0af315e42bc45780aef15dc2bb45760aeb15d42ba45740ae715cc2b945720ae315c42b845700adf15bc2b7456e0adb15b42b6456c0ad7 else (if page<45 then 0x16aa2d505a98b5216a22d405a78b4e169a2d305a58b4a16922d205a38b46168a2d105a18b4216822d0059f8b3e167a2cf059d8b3a16722ce059b8b36166a2cd05998b3216622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b22085c2c845900b1f163c2c7458e0b1b16342c6458c0b17 else 0x17282e4c5c90b9117202e3c5c70b8d17182e2c5c508fa17122e205c38b86170a2e105c18b8217022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad064916b22d605ab8b56)) else (if page<48 then (if page<47 then 0x17a82f4c5e90bd117a02f3c5e70bcd17982f2c5e50bc917902f1c5e30bc517882f0c5e10bc117802efc5df0bbd17782eec5dd0bb917702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b95 else 0x1828304c6090c111820303c6070c0d1818302c6050c091810301c6030c051808300c6010c0118002ffc5ff0bfd17f82fec5fd0bf917f02fdc5fb0bf517e82fcc5f90bf117e02fbc5f70bed17d82fac5f50be917d02f9c5f30be517c82f8c5f10be117c02f7c5ef0bdd17b82f6c5ed0bd917b02f5c5eb0bd5) else (if page<49 then 0x18aa31506298c5218a231406278c4e189a31306258c4a189231206238c46188a31106218c421882310061f8c3e187a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a1832306060b0c15 else 0x192e325864a8c94192632486488c90191e32386468c8c191632286448c88190e32186428c84190632046400c7f18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c56)))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then 0x19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346660ccb199433246640cc7198c33146620cc3198433046600cbf197c32f465e0cbb197432e465c0cb7196c32d465a0cb3196432c46580cef195e32b856b0cad195832ac6550ca91950329c6530ca51946327864e8c9c1936326864c8c98 else (if page<52 then 0x1a38346c68d0d191a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf519e833cc6790cf119e033b46760ceb19d433a46740ce719cc33946720ce319c433846700cdf19bc337466e0cdb else 0x1ab235606ab8d561aaa35506a98d521aa235406a78d4e1a9a35306a58d4a1a9219486a40d471a8c35146a20d431a8435046a00d3f1a7c34f469e0d3b1a7434e469c0d371a6c34d469a0d331a6434c46980d2f1a5c34b41698d2c1a5634a86948d281a4e34986928d241a4634886908d201a3e117868f0d1d)) else (if page<54 then 0x1b3436646cc0d971b2c36546ca0d931b2436446c80d8f1b1c36346c60d8b1b1436246c40d871b0c36146c20d831b0436046c00d7f1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d731ae435c46b80d6f1adc35b46b60d6b1ad435a46b40d671acc35946b20d631ac435846b00d5f1abc35746ae0d5b else (if page<55 then 0x1bb237606eb8dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d784f51b5c36b46d60dab1b5436a46d40da71b4c36946d20da31b4436846d00d9f1b3c36746ce0d9b else 0x1c32386070b8e161c2a38507098e121c2238407078e0b1c1419447048e081c0e38187028e041c0638087008e001bfe37f82178dfd1bf819b86fd8dfa1bf237e06fb8df61bea37d06f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dda))) else (if page<59 then (if page<57 then 0x1cb2396072b8e56079e39507288e501c9e39387268e4c1c9639287248e481c8e39187228e441c8639087208e401c7e38f871e8e3c1c7638e871c8e381c6e38d871a8e341c6638c87188e301c5e38b87168e2c1c5638a87148e281c4e389871288951c48388c47a8e221c42388070f8e1e1c3a387070d8e1a else (if page<58 then 0x1d323a6074b8e961d2a3a507498e921ab43a447480e8f1d1c3a347460e8b1d123a207438e861d0a3a107418e821d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e661cca39907318e621cc2398072f8e5e1cba397072d8e5a else 0x1db03b5c76b0ed51da83b4c7690ed11da03b3c7670ecd1d983b2c7650ec91d903b1c7630ec51d883b0c7610ec11d803afc75f0ebd1d783aec75d0eb91d703adc75b0eb51d683acc7590eb11d603abc7570ead1d583aac7550ea91d503a9c7530ea51d483a8c751048b1d423a8074f8e9e1d3a3a7074d8e9a)) else (if page<60 then 0x1e2e3c5878a8f141e263c487888f101e1e3c387868f0c1e163c287848f081e0e3c187828f041e063c087808f001dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee81dce3b987728ee41dc63b887708ee01dbe3b7876e84291db83b6c76d0ed9 else (if page<61 then 0x1eb23d607ab8f561eaa3d507a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f421e823d0079f8f3e1e7a3cf079d8f3a1e723ce079a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f271e4c3c947920f2304723c887908f201e3e3c7878e8f1c1e363c6878c8f18 else 0x1f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f911f203e3c7c70f8d1f143e247c40f871f083e0c7c10f801c1c3df87be8f7c1ef63de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db079b8f6b1ed23da07b38f661eca3d907b18f621ec23d807af8f5e1eba3d707ad8f5a)))) else (if page<68 then (if page<65 then (if page<63 then 0x1fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd11fa03f3c7e70fcd1f983f2c7e50fc91f903f1c7e30fc51f883f0c7e10fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb11f603ebc7d70fad1f583eac7d50fa91f503e9c7d30fa51f483e8c7d10fa1 else (if page<64 then 0x2040407c80f101d2038406c80d10192030405c80b10152028404c80910112020403c807100d2018402c805100913d840208039006200a40108019002200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fbc7f70fed1fd83fac7f50fe91fd03f9c7f30fe51fc83f8c7f10fe1 else 0x20ba417082d905a20b2416082b905620aa4150829905220a24140328104f209c4134138104c209641288249048208e41188229044208641088209040207e40f881e903c207640e881c9038206e40d881a903420660fd08191031206040bc817102d205840ac81510292050409c81310252048408c8111021)) else (if page<66 then 0x213a427084d909a2132426084b9096212a4250849909221224240847908e211a4230845908a211242208439086210a421084190822102420083f907e20fa41f083d907a20f241e083b907620ea41d0839907220e241c0837906e20da41b0835906a20d241a0833906620ca4190831906220c2418082f905e else (if page<67 then 0x21b8436c86d10d921b0435c86b10d521a8434c86910d121a0433c8670487219a433086590ca2192432086390c6218a431086190c22182430085f90be217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae215a42b085590aa215242a085390a6214a429085190a22142428084f909e else 0x2234446488c1117222c445488a111322244444888110f221c4434886110b221444248841107220c441488211032204440488010ff21fc43f487e10fb21f443e487c10f721ec43d487a01ee21e643c887890f021de43b887690ec21d643a887490e821ce439887290e40a7e438c87110e121c0437c86f10dd))) else (if page<71 then (if page<69 then 0x22b445648ac115722ac45548aa115322a445448a8114f229c45348a6114b229445248a41147228c45148a21143228445048a0113f227c44f489e113b227444e489c1137226c44d489a1133226444c4898112f225c44b4896112b225444a48941127224c4494892112322444484890111f223c447488e111b else (if page<70 then 0x2338466c8cd11992330465c8cb1194232646488c89190231e46388c6918c231646288c49188230e46188c29184230646088c0117f042245f88be917c22f645e88bc917822ee45d88ba917322e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f22bc45748ae115b else 0x23ba47708ed91da23b247608eb91d623aa47508e991d223a247408e791ce239a47308e591ca239247208e391c6238a47108e191c2238247008df91be237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d791ae235a46b08d591aa235246a08d391a6234a46908d111a12340467c8cf119d)) else (if page<73 then (if page<72 then 0x24a44944928124f249c4934926124b249449249241247248c4914922124324844904920123f247c48f491e123b247448e491c1237246c48d491a1233246448c4918122f245c48b4916122b245400108f991f223e247c08f791ee23da47b08f591ea23d247a08f391e623ca47908f191e223c247808ef91de else 0x25244a44948128f251c4a34946128b25144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b24d449a4934126724cc4994932126324c44984930125f24bc497492e125b24b4496492c125724ac495492a1253) else (if page<74 then 0x259c4b3096592ca25924b2096392c619404b1496212c325844b0496012bf257c4af495e12bb2574102495c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac14904aac95512a92550292450612a7254c4a9495212a325444a84950129f253c4a7494e129b25344a6494c1297252c4a5494a1293 else 0x261a4c30985930a26124c209839306260a4c10981930226024c0097f92fe25fa4bf097d92fa25f24be097b92f625ea4bd097992f225e24bc097792ee25da4bb097592ea25d24ba097392e625ca4b9097192e225c24b8096f92de25ba4b7096d841425b44b6496c12d725ac4b5496a12d325a44b4496812cf))))) else (if page<88 then (if page<81 then (if page<78 then (if page<76 then 0x26944d249a41347268c4d149a2134326824d0099f933e267a07ac99e133b26744ce499c1337266c4cd499a065e26664cc89989330265e4cb8996932c26564ca89949328264e4c98412932526484c8c991132126404c7c98f131d26384c6c421131a26324c6098b9316262a4c50989931226224c40987930e else (if page<77 then 0x27164e289c49388270e4e189c2938427064e089c093800a7a32849bf937e26fa4df09bd937a26f24de09bb937626e84dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b2936426c64d889b0936026be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6134b else 0x27944f249e413c7278c4f149e213c327844f049e013bf277c4ef49de13bb27744ee49dc13b7276c4ed49da13b327644ec49d813af275c4eb49d613ab27544ea49d413a7274c4e949d213a327444e849d0139f273c4e749ce139b27344e649cc1397272c4e549ca042b27264e489c89390271e4e389c6938c)) else (if page<79 then 0x28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb843c27ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c44f849f013df27bc4f749ee13db27b44f649ec13d727ac4f549ea13d327a44f449e813cf279c4f349e613cb else (if page<80 then 0x28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a else 0x29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a))) else (if page<84 then (if page<82 then 0x29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148e291a5230a45948a else (if page<83 then 0x2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c08d194ef29dc53b4a7614eb29d453a472a8e5329d0539ca7294e329c45384a7014df29bc5374a6e14db29b45364a6c14d608d25354a6a14d329a45344a6814cf299c5334a6614cb else 0x2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a)) else (if page<86 then (if page<85 then 0x2b0e5618ac295842b0656084fb95812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559c21095662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a else 0x2b8c5714ae215c32b845704ae0023e2b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac49588) else (if page<87 then 0x2c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af38b0b2bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c7 else 0x2c865908b20964007ea58fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d046e2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b039606)))) else (if page<94 then (if page<91 then (if page<89 then 0x2d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b229644 else (if page<90 then 0x2d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b429684 else 0x2e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c4)) else (if page<92 then 0x2e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b829704 else (if page<93 then 0x2f085e0cbc117802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba29744 else 0x2f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc31785))) else (if page<97 then (if page<95 then 0x3008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c5 else (if page<96 then 0x3088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc031805 else 0x3108620cc411881310061fcc3f187d30f861ecc3d187930f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc231845)) else (if page<99 then (if page<98 then 0x3188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc4518893110621cc431885 else 0x3208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c5) else (if page<100 then 0x328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b99153228644cc8919113220643cc87190d3218642cc8519093210641cc831905 else 0x197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651c3309946))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 49, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6449) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6518, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57056) j)) : ∀ i<6449, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
