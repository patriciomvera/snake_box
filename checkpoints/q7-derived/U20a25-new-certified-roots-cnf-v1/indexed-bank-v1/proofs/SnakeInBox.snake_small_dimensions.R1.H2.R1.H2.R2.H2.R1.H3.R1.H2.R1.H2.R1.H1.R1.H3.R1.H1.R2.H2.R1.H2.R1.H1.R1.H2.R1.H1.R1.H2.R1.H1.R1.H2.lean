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
    let pair : Nat × Nat := if page<101 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x1404081d0705032eab028b30027e4f0908100904019d0c40030d0315070201c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c190403019d2f32a90b0c04442114090303c8041c09100c060201b331a101fc0321204311100807380c03328e0b01f119020411070917101b0f16101907092713032f8501eb04400c307f090107201f0c031c0f140d040401f630e601c0160a09070f080336f21c25030503c520020518031d0704042a03061201020c07031b02a201d920010f040b080336fb18240309030907025b33a10401a4040c030306090203b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d060330f948496f09010211080301b55b34ed1112130b0d080302bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d11b010209040c080101c0201c0309050101c02010080705060137a401025b200183051305020402040300,555) else (if page<2 then (0x8010233e5091728030185060331c6041721070f79070333e50642030e7706033c01031c01030c01032f8502b301e11e08040602019d2f86039001aa020208070103db2fb103a3105420180702110e050c140b0d070230a40482120e150806021b02bb1601b119100f070330fa01b60c36070901060809030a09080305039b3a080715030507080106010102a101a9480107100313080233fb01b6014107100f05080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c046007095007025a025832f71d137848080232d357204039050532d3774029040601bd01cf020f10010e070301872f34bb0264071110080501cf140d0305018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e003071b028301ce1210010707080301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf051c010e11300b0236d7032404282506023484671040392f060304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f1805032eea1b02bb166a402010180902070a022a0a0903090803378a0425071503050700,516) else (0x1cf210b0420050334a601b730030401c0271803035b019d329b7c11050332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040401c03008030401c1300707040336f22d0b04180502018732ff38019f09110e082109032f8502bb01c1030636ff0108061910060333b62f091728034620080502bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f1111080301af11200110050301c1061910010e0602019f1c440303019f300c24040334e825020431b4733815201f060303c51b020437241b0a0e0c060301c0201c03040301e11c02041c0e1b010205033a03d61a02010c060201fc030309040204b52ebc1c03a90188050301c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301b632f5306e3a0504019f2138030401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803378a010603c0010603bc042510040331863b040801991c0c030c090101c020100304019f2127090f05030c25110709030c0309090101e02f32a5570801910843080201e01008073c050238010220200202180102300103101008050400,497))) else (if page<4 then (0x18e1130030533b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18040436e3380505120106070204872f8503ea0c38050336f60c142404032d3488716c020a070c04090237820c2c0202050236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a04075b33ae1b027c0f10230204010902180e020f038507211c050509150902623707071a1a02040121020f0c010201f72f8502b320600187070230871b028301804e12100146090233fe090e030501a70a0707020f060334b30198020535b219010e040301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a01818030433ef0f190f083006025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0a100f11270a023192743b18040432c51b03cd0214100807191f0a0236da0c44030336e605300f1c050233fb300801c7040301af0848030301e333c620205009112e180c050b00,586) else (if page<5 then (0x1c01f19030430fc0190085808070321080101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e13080236da28020636fa081904060e1f07012d01f931866f1c042c251c0902318a018008391f1806024330df7a064021060331850185241802021c0401170a02019d5b30e672020c2f180f0a100b02318a018040200f05035c02fd31d9780f19170a0e0903328a0e180e0c171107091b0a01318a01801f2216221a070136de180c0c2c050236e313090314050301bb140c240402000636eb3c03100402038c0441060e07060236da250335040301c708111c03180601039538040612030315080132fe7c04600748060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e12030333c6112f0a0707031e08100f081b0204011e110236d70711112e05032d33fb01b7030533fb42025a19050533f9300186013018060301c00120030410570a4f270a0e070334b3774903042d35ae45030401c038020436a05f210707050301c039020401f1070106040301b22317030401c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a20170714050700,547) else (0x31ef40412536050104872f8602e940412806022fac028c183f18110e321808330b0131b87a060859050201f92f8503b3372a05023293441b1204025a31952020210f30070331b87a0640170a060231b86f0b0e1f3109070204872f8602e940040431b83720206901320701038c0c090329050436f2010603a410020510038c1c09031904062d090101f730cf018010313706022f853f02fc03053192740c2f04040c0c041804032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231936020670403028e019d31f701310f3f1911090231f320700804024331d9021c1f061a0a072b0a0101805b150c030917070236da301d0328050103ad30ce3017100801a0070230a502f160123e050232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c20060234f10807051b05021f01402830050332f003a64107142406032f8502b30180030531b87a064017050331b80180400116050301b728020414040b0d0818060234970807110f050201c11e02042e33e77c041705042d33f901af0508150e070401ef010701bd2001b61a0807120e080230a402f1017930050302a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030432fd28580827050433df01f8020501c01f0811040302850804032d050403860d01021906071108090302e9019d32e0091b0c07020107070b0231a93001873a080624070101af302003032d33f901df120e0321050800,575)))) else (if page<9 then (if page<7 then (0x35d5404504080f5c07012ed8028a28018008130c115b090102b343020402db1b3d41040201b632fc20401822060232df02db16422819060202f63d380952050101b42d5a2f338c08403d06510a01338e08085428050202ba33bd1453245006012e2d30fc03b33806064f080133a31812025a18040849090132f3041d137b050236da15020433af01fc0c181b4d0c070436de08020536e303090318050236e313090308050207080309150306022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012806022d34b2042054111f070236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f10150338060333a34f0c10180502028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de010503941d07030336e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c010304040202349511020240050136e3080403040333d9770d060121060203a4180403113f06012ebb02a7287c0408100f30090231e23128071820060231865b20083d1b0602318a0180083817050232b20608380801020c080201f92f8502b301804f050331bc02ec202049012807032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f300537050b00,557) else (if page<8 then (0x33fb42027c30080721080202ff1f2c030121060402ff4020100806060201892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e04061001d01707010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101c02010080703060101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120c030201de020e020d0504080210260201c601090608030d0f0b1024020206110004872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e1042d0403048931a6600c2f0502318601800c1304032ef1029544201807030c0d1c0a0235a90838510f5c050700,583) else (0x1c0011f030532dc01c0160a10010e070202eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a0907010a290609060516070201c020100f0306060101ac29040803041d070230e60180402010050303d730dd2702601e11340d140a0204e12fcc0c5f153b410f100506020408070908100903081502019f28082104042d31fd018e11411e010925410a055b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080330e601c020110e050301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f06030501348707070a073f060234b37e3a0107071f070201c0011f18040401c02117070403018e3217220404018e32201801060f020809001e01030e0103060240030102a301c11e190722060120010201da01ff09011e190907023e01030e0103060220030102b201c30c111f05021001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d060101c0200717010e06020180311106080a06013801021801020801023e01031e01030e020803010401013e01021e0102300103101002020e0102380103180103080802070400,451))) else (if page<10 then (0x180703020c0807070333d47a4a030401b93709030401e70a080605050201c0300f030401c038020501f0080703021c060130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb0180402010060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a0134880180570a18170601328a183f0a071102150801019d5a30df58683f060232d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060233d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e001170102041107012d32eb018e2f3b077f0807050d0f0c01338d03944f1e120e13070201b22c040e050e060201c0201807040301e0180304030e060131bc03ee112c040f06045a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a10080e0220190b04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060131d903ca07210f38060201d7190f030233060230e002cb20510f0729070230a102bb01c00f210503019d5a2eac02bb01c0160a1008030199040b21041d06046001900f091f1a0f0f09080a00,599) else (if page<11 then (0x38010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090133fe10090f040301e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d70711020c020807122f0a0131c3113f78040235a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b0602029033cb7c07210f110f0802039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c0030533ef071130040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c0300807031e060132934030080c05022d33a95001a807210f20080333ae297738040433ae29018827040401b70a2618040335ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a70e23030501af30020607051c0f081106044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027110807051c080900,505) else (0x187339f3801a70811060336ef1008071108060333a7019102042d33f901df0305339f3801a7030535b129020501c01f020536ef1008071207071f080101af121e120e050330bd02b81e01402841070401af30081107051a070101e0130507052b060233ef0f1908071917070230a403e3380710050201c0012e030432f004b7020536ef380709040301c0330507040235af722909040536fb041724040f060102bf01af30200a080d07012f8602b277094044060201c12e0907050a060133ef0f190f191f060233fe3a020401c0270a030401b70930010e050334a601af1127110718070201f00807030213060235901d04387f0702180f090201b70c1e1e040336fb1b0a1a040807070106090302041806070131b87a06612602050a08000180010103ad02040847050210100202180103080840030120023e030138082003012d31f11302b4110f121806080a5e0c03400103041c0240203e060308021e030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e03010838020220180202301002023001031008080301400103200206030120100f077d0502020204030131b108473f0402201f0202300103100f01090400,450))))) else (if page<18 then (if page<15 then (if page<13 then (0x33fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090135f6018023021d02070206090201c020100f03020c070036c6010134e3010133b0010132bd010104a601010492010136b867020130010124010122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020032dc50301f283f060103860d0102023330070131f3120e7826050103c80104032119040f24060103df010403da010403d7010403d2010403cf010403cb01040c02225004040385012120040c06030403050222050134a601b7280818050201c11e020f0f050201b728080a0e1f0a0700,442) else (if page<14 then (0x1800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e070133d1600b120b0502027e6010020d0603018060100c03050302bd60120306028e01801f020a020109080232d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b02403641009020405170a0236e60c241421050103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad010603a5010603a00106039d01060398300c0309050202fd31d3018104081a1d110203180b01542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060130e11c02d2019f031a1c03040d0c0b00,424) else (0x7e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a0108010201bd4101180401201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a010180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010907022f864503c7041a010306080201e01e010504080601021e021c0102030606090130b801c020100906030e0800,450))) else (if page<16 then (0x31d3250b151b040f7a080131ad3f017904012f8501bb01af141d280602318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb0196193128017709012eef03aa08137605012eef02ea404604022eef03aa083e4b050101e0100f03023c060101e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a27050132ae01801f08194808200801038a10086f0c050301c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd09681804023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070130a20390030710046e060a0e0a0131e1010431c320200185040231ad0c7403020c0a6a030231f920018303032eef03aa087b04032ef002ca2028180713070403bb0a68030301c0201f03020c06011731c2202066200b070131e110019903022eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331cc200f091a6a060301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a0500201602002021010400f0400,513) else (if page<17 then (0x1c0300b030304041803010f0919110f050336f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030132bd61020c09085a061f0504380c0232bb7010124e1f090137090233946d13601f03150703018060071805132907025b5b02a52ebb02e640290e29081b06180d026e2f8502bb6858050402a13220071701153a20100a0233fe21020536ef180f18040302e9019d5b3285091816110803309f01a90f300a0e060330b61801a83f0a0806090f090132dc01af180f0a11060240010320020e030132d05c643e0d050101c00f020601c10e3003061b0602338b01802011040430df03d10408070c060236eb3c03090705024001032004020232d001db10120403379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010340010320080202019f300206120e0a18040302060202040408030101bd12111f0905060101bb14111f090311070030a302da40080199050131ef400191030132af010331d94002032eef038a20080189050131e601025b31b902022dfe03ad020c018005012f851a0380081f7a100700,487) else (0x2ed41c038a5060050104892fd901c91f0c05070f1a19274f0c011b02d1018903031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080132ac245b2008194926080133c401032e3380061277050233cd010333ae4f02033398010432911802040612370303019d2f8603ad022b40060233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050101f00f05051e19060202a73086019d06090807200907110837110f1110024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e06025b30a302d2081603176038090233fe102018040234e90103400103100103019d339702043381010432910186020408783e09080502020618110400,421)))) else (if page<21 then (if page<19 then (0x4020603013288127103023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0132ef01020c212010160412140803410e0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c042407011d01893209040336e4010534d4010503a10105039137020432fc7d033404045e019101f807050c2c070407061b1c040401c30402180414060236e33903011305020395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a090510080132ac245c5f081a070107100c0b01038c0441060e07060250741c1f030e20100f0a27241c0d0336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080301e00b0218041405070333af01fc020a14247e031b0102090c0136e339031404030395380402120907070131860180041b221a0522080201c0201c030306060113038c0502160204122b0902328f201030061d02051e090231a769772010050201e32d34c7071148060360019b042216210707024028170505180605080101be1d021c010207070201c02018070302140700368f01010180110200,508) else (if page<20 then (0x8100202040c10030101ef3801c007110f181108032f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f090301b630e102b038060601b4030301210b014331c7018040380606070235901b7e07071a1a07080301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280a050108080232f11b03d21230070713080101804038030401804137030401a907030e2a07060301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040336fc010701be0107241d030912050301bd12110f0f0109070101bd061d1e010207070101c0201e030403aa1d030912010504080132f901b221030334e807221807031607000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e01011001013808150300,450) else (0x33d6126e030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a307700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f1907012f85028b43250b370e083f0306080c020f1012060742060330fa5f202021050530b765202003183f0a07180a01018a31d502d2380199050230a303a317086110060131e120018503023288010431db047c030201f7319f38060e7006022eac02eb48572005060231df40037a0403401073030301c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c038070190040202b308360603091077080201800103401010170400,474))) else (if page<23 then (if page<22 then (0x2be32ce2e10511f32070301f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f3104025001a807121e20060201872d31bc03a6483818070210010235bc03072a040330fe03d2410807050232c401e70a08061006010830481f07120f070132ef01032eef03905a030331d9023b400402083802022f850104432eac048a03032eef03bb4f030320200202201808030101e00f1003021329070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f111008022f8602a3101c018b1d2b0907090101804f260a05130602028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d011907002f851a02d0091b01a506012f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef02f043030230a3038a02022505022eef03902303022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a201004022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f180800,516) else (0x34c9033f02011b03031a090033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070130a502d2083f50050201fb0411074805010232cf01f807110e06025a33d77908100741070134af1301870302028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e030333e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040234c2087803030851271f040232f70187161a0402590e20030302ea33bc1f310718060234b377221628050132be0e03773927060132c40180402707050232ac01b0103f030202210801329118020333ae06126f0402400102082002012f8602b201c10e111f0601348818103060050334ab08701f2a050201ff050d1e12050201a0070a07200a1e190800,446)) else (if page<24 then (0x1fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e30050230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c0303200c020e02011b070004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603921c02011130060134d4350321040136dd0105039f010503920105038f0105038b3c03091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e031b03031a0800,417) else (0x38c0b060605202407014001020420020133cd7c010b08301f070136d703221d031e0601028b01c718201113060131ce01bd0a4651121107011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f1468040230e203ee11074205020180601f060b310602338f6030072a0502038d0242030436d8023f030418060236d7251d0e1105022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090101e01c03030638060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271021c070003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140201b0300,454)))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then (0x8083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d23070201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d0401328c084f0303202002030132bd6f20044d1f093808020180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101c03f020501fe0105040810060134b1100f0301039023084f20031e07000180010134e801032d33ad01fc0c03444c07031c0440030103f0010220010304023e030134d66b0407390501200103040838030120010304100202020e0202080830030133ef0140441127060133a12b40121a24241d0800,486) else (if page<27 then (0x33b301ff21213610300505170a0135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230a3028b4838053b1040080230a102bb01802f18050330e60180063d0419060235af3c473804032d34e347030530060301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f3009050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030601c31c20030605030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c5738200a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c070235f76001020c1012110709020c0c0132d40180180711102f070201c10e3005050e090701308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c301f0400,529) else (0x180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c0202080810030136d80e090106200a070f090102bd01b431f2073b071e181808080b01133810700402338408470908471907080101da01f00f090137070206210a0032e002da10176940060102860180600f10063b070101b5328d01800f401107203909015f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f0901370901328f6f110f044d1f0507350a010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f0309053007010180601f03060b06020180601f060c05032f8501eb01e01f090906032d2e32a93e01801f0a1f070a071f0b0601022d110101b543319742021c3007032d33e960220e0706020180601f0a080629070132d903fe0f030d06030909260a01018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c070130c0743b141d07180a4c090235f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f0602432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e050517200800,608))) else (if page<29 then (0x2f850104712dfe03bb03032eef03900204052b0203328a01042eef03b3020430a402f043030428082f030231e40718050c2d060231f0054a0a040340031518030726070203c40103383b0203080a2540040101b55b30a402d11e321111273f0a010180023e03010180010320010302e831f93b091c043c070101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040231ef200a1b0312060304080f200a1b03080a090332b80908460402404002022f850104432eac03ea030330a3039a0848040332880105020437030332880105020c0204328c082f0303202020030102b1261909080503019d309101c046030770070234e70b0769040233862d0b0721481f210800,385) else (if page<30 then (0x32c601903030040401c0032d080403603030300107070326090001800101500101080102044002011801011401010e010132936e0c090401400802012d34a107111020018f07023c01023808020204042503002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060202cd3e050330050401b70a260a0e050201af12020501b70a300707050235aa1237010605060101c0300807030224070001f82eac02eb0501ba050101c03f0307040302ca4302043f03010607018f06010180010101f82fdd01ba261c02017a080102d0182a0678050132fd40080b020c06022ef01902b12821071709080232b801037131b102032eef02f04303032eef039023086f050102f310020d0207086d0801018b01c0182718050427041418096706014302a50915202202090d0902270414180a66060102eb055565040132b80103432eac03b303032eef02f043030333ae2802032eef0390230303028f31c1180b2d113740210900,456) else (0x3384101a25630e060131fe01c828010e090315160a080b0132cf30100183040233977902026f32aa20590605012f31e030100185050232d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301028a01df081d04010403090901041ad00202041acf02024001020180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f05027032a0043b0408074904140a0230100202300e0202380802023801030801f702051a082707030806020301030c212001270600432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a260700,398)))) else (if page<34 then (if page<32 then (0x30a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e70502041607056c0a0133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080132ec3f0604170f02670801339001c00f210f0366070130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a096009013288380401050203190c015f0b0133c6225e03012ef002cb1f200a1e181049090101e15b7131f01008081031070809400d01329010043d093f060101f008020506020703023c06015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f02050609020501f80703021c20060132fa310a1307045819080132fd4071030232911868030201b433c30c04590502019e01052e70329f205105022ed4038620072a0a4618080131fa1076030232a302046d040232ec3f050507100103025f130b0133b209710303370920510612060107051c170a1e080a500f0a0130c702b30130070184060233ad0704057b050233b80104329b0e720e280500,511) else (if page<33 then (0x1e334de020334860103358c010433d70187020310010335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee0830040233d41f180303308803ee08102005022d33a901f807051c060335aa08091017180601400102081002015c2d33a90180780a023c080201b632f134480721060333cb04086a061018200f090130ce018f100216093107022d33a901f80721050301f807120f040334d231780e0e0c21070201f80106210f12060234a57e0721040435a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e7070841050230a402a301af301905022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030133d9018a2e0b04024001031004020236eb042711030429070035b1102001a1040130a102da400302018731fa100189280500,459) else (0x32fa02080b040131fb430c3a07040601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e3584080187040233a7010302be32f408285f050235b2721d030235d3010334d001035c018734ce030333f6010334b301045d34b1020433d701040377020301b633a54f10040234b3010433cf087e030335aa070903022d35b0020334d8010333fe010331d90187020334dd0182020308010335b1010434a901860108040201e334ce09030333a102913056020740070110010308023e030110010308043c030132ac0180471838050132ee103060040332bb0718030332c20810030333ef0106018732cf01f80711050432cf01800870100807073109012d31d701d201f90621060234af020c6407070218080235a307070c0e2f060135a30721012e050135e301032d35b82020290500,417))) else (if page<35 then (0x1ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00f020401fe01091820050132be02087d040231d76b3f030232c2142b0c0401338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d50478081205142008011b01d12c047c5010010f040a0109190e01400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d339002080b2c0600,404) else (if page<36 then (0x1f106080a040301f00f050517050235af7c020631a101fc03091320410f0903150b0232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0232ee080188030535ad7e0f030535ad0185080918011f070135af7c0f030535ab027c020d050535a3010d010918060301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d07012ef102a138080f21070f29090332f37c010e1018060231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201e332d701f00f0a1806070201f00f0c18041906011b01db762b4f0f030621090231ff01f00f0918030617080132a2100246040201811e213f040234a5021b682117060201ff030607110f060202e833f60810180811070132f10e224e220e12070201885832f10e224e22110f0e0a0101f730e1019f0838110f092e090231c211102f221602020716160a0c012f86028a019f08191f29070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607021c028a01c12e1305040180403f03020408070132840f280742050232e15201ff212136103a080201f731e1091b0420283019090235aa080801b0040335ad023c7f04034330b701a2021c050431907f20081905042f9f01f1651d071e080a080530b85868170a1e1101073f0a03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a77c07080918180107300a00018001010e02400301100103020838030110010302200202081820030101f00c03211d2f0600,589) else (0x81820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070235d608300818180a260803018933994003050188339a330d501020070201bb440908101b060234ac350505174817070235a90811100f0818180a260a0434a10811100f0818180a16100b15100e0118181f310f0501018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050101800103400808030134a220204838050301f9328f0302050e031509281f0a06310e0031f3120e780401018858338e104011500701339f1d1040110f09070201f00f03020438060132ac0180471831050132e102d10711090404301f1011300c015b33b301f00708050433b301f00906031e060201f00f03021c050232f37c010e04042d33b101f1020c05040192020b0109050301f00f0306040301f00f05030401ff0302041820300700,494))))) else (if page<43 then (if page<40 then (if page<38 then (0x1f807020401fe01111020050133019501b709172828083b160a0133d01818080a0e1f490b0901338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb018d02200e3b07080201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a302f04b030330a303902b1f0402019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e0202041c20310400,429) else (if page<39 then (0x32cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060231b601f80303120d060232f94307090763060101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f51506010f060231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f060102b2232005110603070a560a016b01f50a0e03010f0c54090102e707070703100603101a070707030d070408102b07110607030e520a0101c0380601052b0602018701a60f08200a07070a180a0201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f0707100503019d2f8703810e0a0b0d070302b803152a040501cb38071704043c01071e21070704053f070304090712070201b7182603057a01b71b230a050401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22360a00,597) else (0x71308901a2020c100f30080232f3018308102005023396401918081f060201fe0105041805032d33a50601f9060813070301ff0e0a091d050201ff0e0a0c040333ef01021f02011a070231b8220e270307050207222f0b0301b4339501401928060334a20f31482105032d33a901ff080404348821780e0119060334ba4029101805035c2d33a901807818060434a24048030535a3010633ab01072d33a901f807110504019907070a040433ab01ff020633d801857a080910060334a57e07130e050333cd01831809040301e332cf018078180e0217080234a50185180a1605023485018006731e0c14070232f102047837050335aa1818030333e76007190611060335a307020535a406210f040301ff081a0e080a0601400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d0702420180360710020f1a080201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a30201960265020c080335901b027c0e050435a4020b0136050235aa4048030436d70106030436d703041e2005025c33c6211f51171e07020404020130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c060020634881810030534a20f013069200137080004b1010133b6010233880180360300,513))) else (if page<41 then (0x18733c82020018a050103af01023808020201e107110707021a070180090140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c2705050710690b013801c705132005050717620a0140010308200202041c600301029f06012e1207071b07090202a6202029060150070134b30f0840040334b3171030194906012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030132f102047818050235ad020183030335aa103048040335ad018104113105010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b072106022d35a4060819050201b530bd1302ab0940291018090201fb04080910050208105a06200806025b33cf0f2020292607035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a02041d07012f8a02b81103356706022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f12060132f95506570402338c42061f380a370700,505) else (if page<42 then (0x2c01b531f501970840190741090131bf0450280a3e060131f501882848071031070101f80703020c050231d9780d030301f807060b30050133a748071f040233ef07031504035a34c9020633ef0106018732cf01f80711050434c907050c070722070134a20e032f4821060201f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030435a30106110403339e3111710e050301f80705030401ff03020c040301ff060b0303018831bd1b02ce2c08381808090a0333ab01f8070a0710060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a307080b0e050201ff030e030d050235a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07110e02200a0131b80180080633050201e332cf01807b04081a070235aa20204811050301f807050c040335802d0183030501fb04080911050234a24048030401f9020421040318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073005020199071020040233ef071f030301e332cf7a027c07110e110902019d07031e040301ff03110d0f05022e3484018008701018010e110a0132a4200180410f0f050c08010230fd02cc0608571907032ef00391090818113f070201b632cf018601084048070415090b015b33ae22132d37280703010605060709061a06380a002e2d34a22020018a370700,555) else (0x32fb40760301328d0271030130a301042eac03ad026104012eef02ea401056050131b001d9070907030c0a4c09017c040202020240030135d52020460b35060101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206014c0311110b01020909090101fe011110031a0607016a02140504013c01023e0204030135aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b030801023b0200338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050102bd30a302ca030637180907080b2507021e0f0132ca02022013050101b4019e31d00818395f080709013381067a030232fb40710302019d309101c0490710055b080231e03709180851063a080001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e30030108200202021e20030101ff0c1014140501329b0e67030202f033105704024040020238080201018002060301040101019d31de7a3f01390600,491)))) else (if page<46 then (if page<44 then (0x3f001020404380301040c02020808300301041c20030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060132e15201f70811102f48080335aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c11070134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005015b31d902c9018803390601380101020e30030132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0303011d050201fc03030618050201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050231d17c7c071110172819240a0301fc01020918011f070101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a0030101803b0200,498) else (if page<45 then (0x1fd0f3005020218070201c03f030e04032d3001c00f050427070502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040230f301f92620040501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae1810085005015d01c0011a24070a0b1b09025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c3f28080a0a021f031d0a071111070802019d31d1180e200a07091809031f05020a0f070a110e0901470c01061220112a460601019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012ed44302b34828202107010f090703020c0f090810400b0233d0110d0317071a02033b0a0233c93f1113043906020110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c3f0400,610) else (0x34a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a0710070201990711020e050233cd7c0715040334a77c07070e0c17070101fb0411030301ff05030911050201a011070a040234b3010501e332cf01860277210116080103880c11030d050201a0070a07070613070135af018912030335af0197020401ff180414040201ff0903150f050234e04b027c071e0e0c08012d32ab335301ff0513095710250b0c0134a506780718050333d85101930418050233ef070204019e32a929061f050333d10197071104022f8502b301800e32050334a506780e040434a70183071a040301ff0503190f050203d930d90180030531a831080199040301f90611110e08060134b21001800303104828101807060133ef0711101106410700048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a03014302a403043811060204111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40080302019d31d10e290b020c076909012ed402e70f410704650701030108151b071a070201c03f03020405030c0c091b07021860400900,510))) else (if page<48 then (if page<47 then (0x40027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a937290707092749080101b534a504770402028f33c90e030301e333cf086f040235b205135f040203060a09372840070133d90f0810493f06015b34b60864023e060103105f04040202023c030102060202040438030135d806185f0937060131d240330233050135ab027b030334a50477030333d018061a0a36060335b2050c101d031d0713100a02020e0202040c0202080802022d33e0450183030506022d35aa0302033006012f33ff018a7503010d2b080135d80677200402021e0202041c0202081802021010020201ff03020c0720060134b2101769040201b630a102db180f3039070201b630a102db2750191f070101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040234c901020418061a07012e33fb081006591116080234d00105018732cf01ff11070719070130850386202048050234cc0c0c0c040235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e17410800,452) else (0x18a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800103200103100404030110100202100e0202180103080802022d328402a708064257070318010308010302060247040033b507090f19100f0a16030d06150d01018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010f0c0411040131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006021d11050210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180410300,368)) else (if page<49 then (0x33e7671f030335bf010434e801045b34e60204348e010433cf0197070110050101f801061111050201f80712060a050220010308020e03013680361c0d040120010308040c03011b02cc02018c04031b02d1018903031b03cc020c200502081802021b02d1019903031b03cc021c0403101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07015c34af0a403905023384403703034031060228050101f008020506020703021c06013393014039090f060133964045030201e0180703040612060103020c0701338620403906050132b601e0031c03063c04480900,416) else (0x30b71b02ea105705022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b04000180010101e333d7020303d931e101870302019d31d9503f04025b01b333c6030434aa50221d040235d301032d35a8020333f6010331e17710030233cf06027e040335aa0104038c010433d50277030432fd284f0709050235db01032d35b0020333fe010333cf010432f50187020334dd0182020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820060110010308021e030110010308041c030134a220018018040130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f0110490600,389))))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then (0x4400202083840030101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070120010304020e03015b34e60407090501200103040808030131d501e0100f410116200802600103041c020210100202700103100c04030170010915031d050517200f090315030f01018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270703031107150309081f0c450a012d31cf4001a01c0606181c090202b510020d0918100c44090102c110020a020141070201e0100c03033e060202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201f1030c15080403050c300a025b33c7030c090c0606030c1124400d0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d10302180386662e4c0500,510) else (if page<52 then (0x101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b09350340080131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e030120010310010304087803012001031040404d0400,391) else (0x187328101e007090b0441340901038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a3103e060701359c01022d34f102022f33d4019d0302349901850202349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c02329401e01f0908032d013f0a0a0235c601035b34ed020303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030333cd025b0303020457030331d501e0100f4117060330f7019401c20d070a100f0901160b03100103038666091010050104a001020180010320020e0301018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f03020418060130a402d2190710310810240c0a010180601f0302040850080003af01804f0300,413))) else (if page<54 then (0x5b34ce020433f6010433d47a1807015906002d2ec50180030132e102c9107821050101f807030e10050101ff03050907090601442eab01eb01d0100f10030609012f2ec1047c0458060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722070106022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135cd69020235c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f3020180540400,385) else (if page<55 then (0x1f931e1280305090b0703041c0403011c03eb0202018001032001032eea03e7051902025d070035af7c06030301fc03030e105c06002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e050131d940103604012eef1a02e120100f09012c09017c04020202022003011801013282042502861a17490815090135af7c0f0c0a050130ff02c9206107180607011c0102319f01fe070833075607031e020403011e01021c04020202025b0300349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f070108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d0180701590500,407) else (0x5b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f0702080907064002083108011f03020c121e0109082e0a0101a91f060b33112c070132ef0102150e0208072009162a0c011f0302043807030e2809015b33c7180a0202030a0420220b020711070c050711181909021f050c03071f0908010e0a1818080231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f0803011e0a0737080a0702011e05020b150a10050a0901270d0134c20103135a020230a402cf1b060a10041d0515260b0118039a4d021d050135ab0d12090803111c24090235ab0e1109081401041701090810021c0f0130e31b6b01e003250830261a0a0130fc02d31868040233950161030201e333ed01035e050235c109373118050134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060135ca67070108090601045a20030335ca6e0c020460060001800101040418030108081003016020025f040001fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e1003016020020234cc1c045d0400,538)))) else (if page<59 then (if page<57 then (0x808700301043c020208380202103040030120230e07090109050a260a0101b534a5047720050102021c030135ab027b080402020602020404180301280102020e0202040c02020808106104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e001270404300702018601ff06030f29060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080201020b1109080f0a0710400b0131e901e028030602b00e1109040430070302b00e011009040b29013f0a010201fd050705020529023e0a0102ad0c130903080c24080231e901e01f0908012f070301e00f10090b2d060302b00e011009020d070401e01f090b042906030f02a10e030905070208220e030c0231e901e0280831023d070101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0133ef014039600500,507) else (if page<58 then (0xe0102080802020602020131a101fc01021804021e410f0901670d0001e333d4018d030134e601022d34bd02022d34bb020233e3018002015b34b2082063050134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d02025b34bf020334bd01042f34bb027e04022f34b0082063050233ce1f014033050231d90180020334ba403112040235b1010303a6010303a20103039f0103039b010303970103039301030c02720c04025d34b10c740a026407000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c70610400,360) else (0x359301045d34b8202039050135ba60020201e333de401920050134a9087803025b34ba71030235a920020432eb0e122049050235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d040033d1010301e333cf08018704010180010101e32b33a408285f0601019d31d93003032e01e033ac28203f060133d70277030233a7010332fa2b4f10040108020e03010804020202020c030101e333cf0187030233cf050182030232fa2b57030201e32b33d44f04030808020234ab0186020335aa010403940701080401100402020202046904006f2ee50202592ee30180030101e130a41b02cf07020f110f0b0215070f0968100001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e0208670400,418))) else (if page<60 then (0x34ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f1026104010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f6204028040135ad01042d35ab027b10050102020c030135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d502018004015b34aa020301e333ce1079040130ff01f001132319013f08013591010335b1010433ce10020334b1094039700500,377) else (if page<61 then (0x35d8010435ab027e030235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050103852d133f040102ff330d103505011b02da20401705011b01b201bf110f0a100f0a0d7a0b00018001011c03c9020232e1038b3e030232e1018a01c00f58081008080102020479040035b00102358701022d358502022f3583020234ab0102018934a9020203ac31d90180030101b633cf067a040101e333e60701035e060130fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b11044009015c2d5a33ca0c040527070307380c0134a60a031817090c34080135bf01032d34ba0203018934af0940040235c1010431e82020030231d101f80e1802200f31080133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e10780900,493) else (0x1c00f120f0f050301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f38070504180805090902580801d8080305080304082c0d0c030f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a020b0c2f0703041d040101870a0033e6010133b801012eef02f055030101d719020401e01008074105012eef039d0226040101c0300807040201c038060121050102cb26190908101a07013f050507110613070101c0201807040201c0201e0111050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f070201e9070907080b060101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e01008070305015b02e82ef102d1490721020186090001800181020030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c7c0a00,496))))) else (if page<68 then (if page<65 then (if page<63 then (0x1b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f019907110406019907070a100f11300802010e0a0f08071907035b34a1030903150c07050a0a280c027501af020f31050401c0032e03045001af110709170a0e08030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a06042d32fb020732a101c00206018801b60207019f0a30030502890107019d30a902087901c02e020807060301f10703042105020804030d090204251c09020a350505070709011709020f0402b70a040305072c150a022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c00137030401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108022eea1b516a018f10303008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f0908100f090101870a00,528) else (if page<64 then (0x31d0281703071e060301af121f03041802170304281703070717060302ac2237030402d9082010040402e120070305308a01c02804030907070302ca20410304100f39030402ca46030711050412200706040308019f102024050402ca49020501d70a1a04040302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a0906330503038902081a040305070201ac1029081705030a08010a080602080709081a0203090c022002010f0c01020904090a0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af181910040422070818090f060332fa29080a0e10080703200b0507030503070801019f1031030501c020020501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a0040d100f410101870800,442) else (0x2a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d191f090202aa0e3a080403029e18290e011e0602081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030401913f0a03050707310307050504060e030407090f1907090f070201c31a020501bd0a160a180503019f1038030401af1120070a050301c0200717040401a101b21224030403050909010e0c02028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0201b70a3e030302d1121e030402b7071107110504510291100f300503018d0401cb0424080a01870800,515))) else (if page<66 then (0x1b70107019801a618022f050402c9010602bd3102050f3003070e050402b30141030502c901061001b038030501e901061001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e050401c2272103052101fd020903130220051701060c0201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a070703029d08081512020902010301210c0201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f030f080107070a1f121e0603210707050b05030185019f07183a0504019f2237030401b201bf1029040401c02018030401e10e0907040301d007021e021d02050d01870a00,428) else (if page<67 then (0x5b31f8087901b73304020906031f0c0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c050302af2d11010907060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f010417011807010c10030503042c070232f002070509110703130a130b020804215401a801020b1120070307070c16100101c020020501d7091e010513060101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602019f180c142805021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e05032d32fb020632a101c038030402c9070829040432a101df19030401c031020502d9210205073012030501cd01db02060e10019f3b070707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c0010633c907210f0405100801061205041e01a20137040502b00106071a1a0717080301b0071831040401cf18022f09071201870800,500) else (0x6024003015a33951102023e060101e0100807053d06012d34a10714041404113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060201b531d101ff1818050401f709190f0818060232ae01c3020631f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07025001a807210f05044f01b0220e12050301b728080a040302b1070831040402b8081021090e060231a402a50106050c38070301a80705020a020e28080302bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c110304030c0c09200406043198080802a206112e02080903070402a5030701c107073b04042d32f901df03050a0e02080712060401c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e0103060220030102ba0503071e2306020105190a190601050c0902080d100f2005030117020807081807032d32f901df030501af300205061b0f030502ab1802080a0e0208071907031f01870a00,483)))) else (if page<71 then (if page<69 then (0x1a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f0702308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a010401ab020208291b0703019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c030903030204090101a7013711031c060202c9102f09070f0602318e0d1a0a0e0a0e0703018d0401bc04120a04100b070a0201980401a403101904060207090f03040201881000018419d40201018419d3020101e0070c080442060110100202180103080802021e01030e024001870400,529) else (if page<70 then (0x10100202300103100808030102b30806011f2018070201c020100807050140010320040401890400328101d10f100405040309040305070702328101e01009020441070102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a040307070a030d0f110704019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f291207072106012d32d901e007090b0422080201a71a0807031f1f070101b7280818040301c0010507060b38040403110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a08060906020830030213050402b13f030e0703060702182703020c07050418090101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908032f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6290605019801a60a0e0208071118090301bf1001b0102f050402b401071001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c9102f030d030e01880800,533) else (0x7240c030402bd01070289100807040401fc031503090f041908030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c0806032d31f202b8030e2a0707071f0a0102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102b20241050902121008010711200a0e050302c9100f190710060202bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c9270304080403210318060301e130be02e80f020f06037901e702080e180602029107090f191006030e2908030213090f080202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b000201f72f8502d32f0502080840030108023e030108043c0301380820030108021e03010804020202021c0301103002022010020238081003014004020202020c0301083802022001030818020230100801890400,470))) else (if page<73 then (if page<72 then (0x201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e0110b0309060201e0100c03030638070102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301bb0c020501c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b020401bb0c1424040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401db21020501e01c03030608060101c020010f010e05070101c020100f040301cf1810080302018c0700018b010031a502a50e02023330070102a6070315021902082d090102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c02220401318e01f90e020807200702030c18090318060201e130f602b0080711060202b1070831090e060202bb37020402e3070908040202be1e19071f018a0600,462) else (0x201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e202204030183019f0d1e1321060401c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c0202202004018d0400,414)) else (if page<74 then (0x1018020230bc02be12030732fa0a0806020f2007032f8502f3270810050201fb04030d040240010320010301c0201908040202d9211703031001b01028070907070202060202019f3030030304010301ae0201db120f0104070202ed060a0303050202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e03130702328302ec12020705060101bb14111f04032d018101c2200c0e0201090301910b003698010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050102a70c103003020c030d090101c0201f03020c060130873602c910100b0d100709020304081818030201030106110304090f0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe01091b040240010320010302040c030120080202040408030102e23e0202202002018f0400,463) else (0x2023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c030101ff090310251b060132c503020c102f06022fd81b4f01fd020903090c20130b02400103019d31f62a0303100103019d32970908040233c90718180404018901b532fa11090f19070331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f85038a0203202002022001031010020202a40f05042c0f09031009012f8502e3100305071910080201c03f0505080f0f070140010320020e0301050407200a1a0602030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f300302230801910800,428)))))) else (if page<88 then (if page<81 then (if page<78 then (if page<76 then (0x8010204400201103002012801012401011e01011001013808020140010304020603013c0102380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d5201807040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e030120010310043c01910400,385) else (if page<77 then (0x1b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d710181107290601351001ec030301090f2005040606030d0f0202be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f030204019807002001020801020240020110300201380820030140041c030103c00102081010030133b501032018080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a0106110a060111052b08010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090201b70c1d180403100f1907030607070202cb281703210403019608006001950200,480) else (0x2a7010602a33c0205029e241d020109180701221d030608110203019a090001f80703021348060131d101f807050c050301a907070a0e4106011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030102b003040729050220010308010333ef010401b53393020402af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232812001c7110719060332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020202a8021e1d0a0e0308080102a807111019070117070901400103200206030134a6041844040201bb061f011e0502018b0201c03d07040602110902400103200404030131d708100c1b1f0201990800,417))) else (if page<79 then (0x1e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050131cd0401fb04111f0826080101e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa3c02010918019a0700,406) else (if page<80 then (0x200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02030102cf031d031b01019f070001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c06010303220311050202b41c0308092706014001020420020101f90309020c0c04290802100102030c0918031d0310080102c3101904060e060202a4301d0309070601202004030160019c03211d041b070260019c0328280d060201bb06200304018101c11d03160503070102b23c0201041806020202019d030001e01c03030638019c0700,423) else (0x2ad080403180425070102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090101c0012f0107070602010e09181908060301c03107010605060101b7092718040301c030020501df110807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f03020408300701018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e200505071007014e01fd3f05130502018b01c31c2011050304070928030e070901a009001e0240030102f0010220010302043c019f0400,462)))) else (if page<84 then (if page<82 then (0x1c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e040434a30e01050616180807090201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102bc09040330050120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102bf010302b445020202c03d020302cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c18042501a40700,355) else (if page<83 then (0x1ff060b10040201fd07130e040201f807140d04020f04029d071f050331f302b0070718050331d101f807110e022f070131d101f80721012e060102b007071107042d07012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb0708171120080102a80c0c030302bc080403211b060101ff06023004025001af08090106091718090133b301024001020810020102b007070a070702200f090101990721030302b0010632ab01f807071a21060202c9010501b7031c12040202b106050231050302b70819170a0502020e0201291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007090805015001a8070a083706022e308d02c91f04032e32cc1804020b06030f0c180419050231c401b60a1f1205032d32aa028011270a0707080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00f020501f80703021c200601019907091604020c101001a80a00,445) else (0x6f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f803042106020191071011040201ff03020c102f01a90700,404))) else (if page<86 then (if page<85 then (0x40020e030102020c03010201fd020403053302010a0a01019d31e0020431ca300709040102060803010204080927030201040601b10b0001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e080206080a0f0820060101f00f03061b0502030309090c0c03070232b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c09070c0805030c091305030c11070132ef0f050718040c0d08010303090309150603030c0903090c140702030c09030414110c080131cc01fd0708091008180801b00a000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04016f32c30c030101c03e0105040801ae0700,474) else (0x80103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060101fb04030e27050201ff05011b1d05020204110d0403020418061a050232ab01ff070a07050401ff11010609050301e404180504170a0701083802023e0208030101fe0105011b05030501050c070320070201fe01061c021d060201fe01051c0719060201f901050107110d16080201fe0105012a1107070101c40408090c200507014001030204020232a701fd02060635010408014c0401fb030b0a2d030801400102080201b7030003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca020310301001b10400,412)) else (if page<87 then (0x4e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d0502042501f8030601e1010601c1010601a90702055b31cf01f80106110e070330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021811060202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b110701328801c206030513200601b8090006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e022101b70800,504) else (0x1ff0301180c14060101ff04081014050201ff0c1c080c050101ff081c0c08050101f50a161a0601c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc03140409050201ff040d0b0520060101fc030c0c0a1f060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850390020102024003010401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f060201fc01022107190101bb0800,454))))) else (if page<94 then (if page<91 then (if page<89 then (0x101002021e01030e02080301100404030110100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff03062c01f808090e0217070131cd01ff040d0b0b1501c10800,350) else (if page<90 then (0x1f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b70718030333e8070110040120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021001c70300,339) else (0x40402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120010304020e03012001030408020202a103180d03080601041c020210100202100103040c0401cd0400,326))) else (if page<92 then (0x1f8060111070501021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f8060111100501040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080401d50400,369) else (if page<93 then (0x404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c03010208020204041803010390010202100202040c020208081001df0400,308) else (0x1fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c030102080801ef0400,289)))) else (if page<97 then (if page<95 then (0x1ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d0200,278) else (if page<96 then (0x19f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d102c70200,280) else (0x195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a40101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a402ed0200,280))) else (if page<99 then (if page<98 then (0x6e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a038f0200,262) else (0x4501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017103b70200,218)) else (if page<100 then (0x2f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014903df0200,216) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701015901012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902002b2ff10200152df702001804e702002d712f8504cb04003504ca0200,227)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6449 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6449, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1778,0x3757a6ecdd03f81900c10430184092021,55,0x158000192b043c3c5813d082d0eee0adc17f0c2e2b74270842302980de40b0874e07dc15303d30c760f58320e641818b85d1158438d4a0418881eac3d407b4127f0e7c1d503a30e4926b21d10bcf97c7303464c061d0733323064507b80db50e6864147ae11d6⟩,
⟨1778,0xdd5ea733740c806082180c2021,45,0x12710ff24e304238c642a044f3475d8eca165258403790c1e30aa3d60c8d991832283dc0c83990627162f003998db51c6a5020c440f561ea03da093f873e0ea81d1872493590e881cd0c828f5c322c6068c9811d6⟩,
⟨1778,0x6eaf5399ba06082180c2021,45,0x85b0fb829a454c0efb2c203628ba70a801dd63b3878c1147162c45f8379181a32603d647ad991832283dc0c83990617801ccc5610da01b6a38d47a80f6824fe1cf83aa07461c924d643a20734320a3d70c8b11d6⟩,
⟨3835,0xd9169b81920a004c824410c040,7,0x2c588bf0f701eb264147ae11d6⟩,
⟨4680,0x12586401f40f1070030417e0b0050027c122088,5,0x12c82ac244909f91248⟩,
⟨4721,0x1a40cfe892c2fc16007d030417e08003f81e40c205e02e0160092031,11,0x22dc4568af02a16289cab089c2185c34047248b02⟩,
⟨6449,0x369daf40a404a010c07f03401840be05802480e0052021,16,0x1cbe2f401808d33056e0ad06b1872632366460c8a0f7005840c5c2e88734⟩,
⟨1837,0x6a733740c10430184052021,76,0x111e2b3c4410ae0167249c4c98829d05841cb477d17f42f885e70c1118281e883d2cc0c1817302a6050c0d0a5b10ce20b4c919924321a641cc8303170ba23d405500ac22e92367cb0796102b743b3471a98ec1eb03da03a30e49281049fcc440f5626b264acc8e0d7f1e2e646c3999918322836d460f0efb324e1bc8c8b0744320a1cf87ae0bc00e681d507b811d6⟩,
⟨1778,0x35399ba06082180c2021,31,0x2c6ca66917d0ff21cb4c95991c1d9a1bc8c8b187132366460c8a0f70320e64185e00e35281049fc39f075431103d589ac87440e6864147ae11d6⟩,
⟨1837,0xdd5e9b849610107f03e01820a004c824410c06102d0160074028,7,0x1fe454c1907320c64147ae11d6⟩,
⟨2712,0xdebe9bf37597712588c045019807902e014009904b022010007f03e81e40c2055,11,0x2f4825b8d7a09963a6460f9134228e36d46a3181a⟩,
⟨3835,0x69bc4cc24b04c824411207f03e81e40c205a,8,0x45030b474c8c1f22fc0b7418b85d1⟩,
⟨2712,0x1bd7d37e6eb2ee26612588c0450198079035c1700a004c824410007f03e81e40c2055,5,0x132c1530452077d8db5⟩,
⟨1778,0x19ba06082180c2021,45,0xa5c10b620b43968a981e983d144e116102c1e2870c980d461d9c3c60c9396cc1a6c3bc0ba5991e32321bc87a80f681c6a4d646d0127f15841d106da873e0ea83d647ad99051eb861347ab07461c921cd039991d6⟩,
⟨1837,0x66ec4960f806d030414009904882180c2029,43,0x451873b117e183e31106cb0f2314d63a144e10dab1e983d1453f0a2410965840b078f501ec63d6cc268f56322e5d28c86191832283dc0c93886e105a216c7760f1826b23b3871a991e32326458c8591d6⟩,
⟨2712,0x66ec49609004301e40b6029,13,0x2a208860af81ec05fb0bda192c9c583170ba26464c8b190b⟩,
⟨1837,0x337624b07c03681820a004c82180c2029,18,0x8e994161ed0212c54c072d1d9c38d49ac8f5a31103d5878c191e32326458c8591d6⟩,
⟨2121,0x66ec4960da060828012208603c81840b4029,33,0x128a29fc47249c6151127444fd459f145325623d307b18f451d9c38dc7a80d99109236687ad18881eac61547ac138b1780649cc8f1919322c642c43711d6⟩,
⟨1837,0xc10430184052021,57,0x128a29fc47249c6151127ea514c59f140f2c1e3b387a60f4512381be44ad8a5e0b6e0bc82b705140bf617b432588490e641cb442d882d10dc1d507ad19051eb862207ab18551eb04e2c18b85d10e8c39245e007341dd83c60399981a3260649cc8f1919322c642c37911d6⟩,
⟨2121,0xcdd84041e20c1054828012208603c81840b0019,16,0x1d323d802db89bb1e8a2870b07990c303464c0c93991e32326458c8592a0⟩,
⟨2121,0x18209804301840b6021,36,0x1384343c50e8ece109215542b705140c1817b432599051eb817449c58f180e665fd8c981927323c6464c8b190b1ea03d8c39907461c9252883fb872d0de41cd03aa11d6⟩,
⟨2123,0x3d81ae0c105c02dc1600a004f8218080036,10,0xaab09af16724c949f918881eac61f87ab91d6⟩,
⟨2123,0x1e00c104c02180c2021,72,0x29ee4a28a250c9f23925c1c656950b2bd6340459c85e8279a19889c6084b1858307c7b00efe0a9a26ec6bc85b51d4028747670f5a320a3d70c7e18551eb017449c58bc02e946430c8c19141ee05fd8c0d1930324e502095018881eac3d407b1873229441fdc39687541a6c360078c191e0e665b306d008490e8c392439a1919322c642c37911d6⟩,
⟨1842,0xc104c02180c2021,47,0x8a061682dd1d32307c8b00f60137627087a60f4514385840b0794c9109636004248f6325401cc83aa0f5b30e23d5818b85d10e8c392439a174a32186460c8a0f70324e3c60c8f1919322c642c39994a20fee1cb437911d6⟩,
⟨2121,0xcdd892c4601a808083c81820a904c81e40c2058,31,0x8a03030c2d05ba3a6460f916026a626ec4e10a1c1c920c5c2e897f63260528876014941ea03d14b078f4c2c203b3871a9927323c6464c8b190b⟩,
⟨1778,0x6082180c2021,36,0x230e307c8a18c441b2c21247b414941d803b3871a873229441fdc3968f18323c6464ba519163218642c37907330ea83d6cc2698711eac6460c8a0f700e8c392439a11d6⟩,
⟨1837,0x19bb11806a03300f206d02a414009904882000e0041,13,0x9bb13ec36588b0114325443b008be8ece323c6464c8b190b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1842,0x69bf4da24b0f803c41d00da06c82c01320910400160082029,16,0x259254d441509c21e302d7c60d136713ec4ddc7761917323c6464c8b082c⟩,
⟨2123,0xd6486601b40d805b8280132088,6,0x97a96b6226c4c809ab113e⟩,
⟨3702,0x69b737624b11407e03e019807883a01b40b005002641220880400160082029,22,0x99716b22b464bd4980113626b43c6041109bb109644f83990eec2e946430c8c1914323c6464c8b190b⟩,
⟨3835,0x337624b11803c81d20c005402000e0061,20,0x123a20402fd8c1f10903abcb328e9e0ba24e2c7760ece2f3e64c0c93991e32326458c8587f7⟩,
⟨1842,0x33760b004301840b0021,66,0x6a885fc1e8a5d08acb135a0e4a5b305b082281a6c36802fd8917053821a460f917e05ba39d83990f5931b063909c583170ba23b38bcf98273260649cc8f1919322c642c41607f71df61cb41ec04330cce1d18c38984d1eac1d5071a851b0c6c3924c828f5c0ad41c105a8974a32186460c8a0f700de41cd07ad91d6⟩,
⟨3702,0x32ee0bb04d807803801b,4,0xc5419883070610⟩,
⟨4721,0x19bb12582a013209104481840b2041,19,0x245c2fd829c187621a460f917e05ba17449c5979f3260649cc8f1919322c642c41607f7⟩,
⟨1875,0x19bb04f02180c2021,58,0x60f89e322643c60995935a1ecc44d89798753312e6154c250f571df644f84dd884b24e21cb4382174a32186460c8a0f7030e23d6c6cb0732233639d89c585d107b010cc3338f581d9c38d4c8f1919322c642c28d8636320a3d702b50b510de41d187248734309a3d583aa11d6⟩,
⟨1837,0xcdd82180c2021,52,0xc183c8c6d011242d98490898f07532ac2212c89f12711b2c1cc88cd8e760e5a3b38c8f0e3507b0646428d86360ad4199c21987042e9464585a8990c32161d507ac0f5b320a3d70c21984d30e23d58c8c19141ee017449c587461c921cd037911d6⟩,
⟨1601,0xd37e6e84960f106d02c014009f04c8244110086,28,0x1ed647fc91d111522444b0464f8bcc1834190489f05d7263c1a28c21984d1eac17449c58d362d986464c8b0da01b6a64147ae11d6⟩,
⟨1601,0xd904402180c2021,53,0x22805841c9c3fc0a7426aa2a446a811341d323c609960c1a26ce4ddcc268f56320e641818b85d132202a545610d362d9836806da92f3277019048cd8f58169e3b38c8f1919322c38d45a9870b1ede1bc839f07461c921d503a2072d0e6864147ae11d6⟩,
⟨1601,0x4402180c2021,74,0x92395e722485cac9648e771e8a28847a60e361ea029a052f0a741aa0351842d87f81e3026f4ab0932e265a4d549ad0a91109644f88a406410ea83d64c21984d1eac6210c7c190d320e64189c58eec32202a54561174b1a6c5b306d00db50e8c39248cd8ece1c6a1d1039f0f58169e6068c981927323c6464c8b0b530e161cb4c828f5c0e683dbc37911d6⟩,
⟨1601,0x2180c2021,63,0x4c00965157b264055846168f452e843d30acb15a826b44dd475d0f1810901c9c114083a0ff0307c8be917e05ba190476719272d985d2cc8f19193220645c77619161c6a2a545a98b4f1b402b083a2070b1b6a1cf839686f20e8c0c5c72485d10e68641cc8318e4309a64147ad8f561eb83dbc3aa11d6⟩,
⟨1538,0x36479d1cd265dc1f20d706402e813209503901c00aa0400120084010005,35,0x2ca8756943b2d1a327ca9e06021cc8307860f8194031e06445f2001c06dc18a8b6819253260649cc9600e226004be49798f212e6e3b8cb6b0ece321c17449c58b56⟩,
⟨1778,0x1b23d6483e41e80d806b83041740b804c81c0080021,17,0x11c729d65424c72070326f4565875696d0324a3c84b9b8ee31de05b5876711d6⟩,
⟨1538,0xd91eb273a39ba07c83601ae0b804c82541120680308168048021,24,0x450307c5a986f2086e100c301073d16ac1c1cc84006f001e38d416e8fc21f9219047780d3626004bccc87990d⟩,
⟨1837,0x37afa6f06401a00c205a02a80a4042008,17,0xe5d0602353854602b1096a1c940c782281876307c037979f2f8e03880078641⟩,
⟨1538,0x3647ac907c83601ae0b804c82541120680308168052021,17,0xb560e7e1c1c301190832161cb416e8fc21f9264c0c938d3625e604d40078641⟩,
⟨1842,0x1b23d64e9b81f20f406c035c17009c04c82400c2021,9,0x6f216a41cf439f8b560e0e6420c858e35⟩,
⟨1538,0x1b23d6483e41b00d705c026412a0890308168052021,8,0x10d218087e4873225e64c007e10641⟩,
⟨1538,0xd91eb241f20d806b82e013209504481840b4021,15,0x1bc83e7073d0e7e2d5838399080fee180871a8fc21f90190498012f3⟩,
⟨1862,0x37afac9d3783e01900790308168042008,8,0xe4a08a00d08e99183e01bc0078641⟩,
⟨1875,0xd91eb243300d806b82e013208904001840b4021,25,0xa74105a3a703fc87460e7e2d5838399081b34354078c060225e64b283aa02dd1f8e3f087e48fc80c8264c0c938d36⟩,
⟨1875,0x6c8f59219806c035c13208904001840b4021,19,0x3a7052e07461a8c1cfc78c15fa26b44d6454887531a6c0b747e10fc91f901904c981927⟩,
⟨2676,0x6c8c17209904481840b6021,25,0x44201761f385a90433080636d454f05fb0e7e4e2c2e88f182bf44d589ad1359001e3f087e48fc80c825e7cc981927⟩,
⟨3835,0x6f5c4960a804802000f206102d8130092021,19,0x5843fb8c810bae33982018c28086e18182f6860c0c9639249c585d1001e1904bfb0c44⟩,
⟨4721,0x125032015009c04801e40c2021,9,0x16732101be054187072bf42d580078641⟩,
⟨3835,0xdebe9bc4960c80540240100079030816c042008,8,0xa03bec6220e99183e003c32097c7⟩,
⟨4901,0x1ac9d3767444960a803c80e8022008,3,0x111015107f9⟩,
⟨4967,0xdebeb241900a804e0240100079030816c042008,10,0x39f9325080636d4c858efb0bf64e2c2e89271⟩,
⟨6449,0x3647ac9d37e7441f20f407403601ae0c805d02e01640a8053026412c08003d01c00bc04001d0084022008,15,0x6208c7489812af626f414c044210d22a543e706f22f3e64c0c93990d⟩,
⟨6449,0x3647ac9d37e7441e80d806b82f01700b204d826411208003d01e00c205e02a00e8042011,23,0x56745a08ead27442c0cc9884330ea80b747e38fcb1f923f2032096d01aea649478c0eba1dc63bc0b6b0e35⟩,
⟨6450,0x1b23d64892c1f20f406c035c1820ba05c02640e0021,2,0x3790bc0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨6449,0xd91eb274de24b07a03601ae0bc059026411208003c01840b6021,23,0x239048e8b51326439d82eb8403326217ec2f6860a0c18192c39f938b0ba238d47e10fc80c82352853a0f18⟩,
⟨1875,0x3647ac90cc03601ae09904482000c2021,28,0x2ce642037d06f80e0e57e85ab19310e643c609b392f325f84c0097d12ca14e81d4c3aa000f05ba3f1c7e10fc91f901904c981927⟩,
⟨1778,0xd91eb242000f907a03601ae0c104c81c0080021,12,0x282c1bc83aa0b562b3a4d68b6817371dc63bc0b6b0ece⟩,
⟨1538,0x3647ac90cc03e41b00d704c82240c2021,44,0x135455f84de882102a82a543e7073c0de4307c2fd873231041808979930025f45658822135a2e6e1d500078fc71f963f247e40ece1c6a3b8c77816d61ea01cac39385d12716643439f8b560e081d4c7e10641⟩,
⟨1778,0x19d1064030015007902c0140080005,5,0x154183e20b45a907ce⟩,
⟨1842,0xdebeb274de10007f83e01b009904a82240f206102c0140080021,35,0x2d0483193f52ac236c464087f719cc05045f487a81cba183015b805000ae1d1874c8c1f0ea80b74bcf97c70ba21bc839f8b561f843f207e4800f0c824bec97e12f3⟩,
⟨1842,0x6c8f59210007f83e01b00d704c825411206102c0140080021,36,0x2718489cc29985f3112622059d953c0e7a642c39912f325f84bec3aa0fc71f825af8b6816d61d9c38d4c9819272716643cc8686f21e301cfc5ab0fc21f903f240078641⟩,
⟨1538,0x1b23d6486601b00d704c82240c2021,22,0x82113590e641bc87a60e371e30180839f8b560e4e1c103958f500ea61d500078fc21f923f203209927⟩,
⟨1842,0x364619807c03601ae0c104c82240c2021,44,0x2718489cc29985f31126220a0596101e982978622082d183c54f074e07f9321c1cf4724873f271649c497992fc25944d643aa0fc71f823f087e48fc80c825af8b6816d6324e3b3871a990b322c64643010f18⟩,
⟨1842,0x1b230cc03e01b00d704c82240c2021,21,0x819029a30785a907f9321c1cfcafd07321e30003c7e10fc91f901904bcf9930324e6458c8c8602⟩,
⟨1538,0xd9186601b00d704c82240c2021,26,0xacb07032c1c54f05a9073d0e7e2d5838392f320885ccc9ad07323210642cc8b19190c043b383aa0e351f841904b6816d6⟩,
⟨1842,0x1a6ece884001f20f207883681b00bc05d02e0080021,9,0x17322b3a1c0c59d953c0ea82d48c87990d⟩,
⟨1875,0x369da6ece884a02000f907a03601ae0bc058028013206802000a4048008,19,0xa3473c09bc2e544d5cad498e62b3a2cf059d96d026b42d48c87990d32366460c8a190e⟩,
⟨1842,0x34dd9d108003e41e80d806b82f01740b2053026412c09003801240800290120084014008,22,0xc4118e913544d5cabf09bc05f6256c3a9979f326020f07650ebd0e641d50b6816d626b46460c8a190e⟩,
⟨1875,0x1b4ed916b1c49617c0a404a01e008003f81f40c204901800a4010005,13,0x56187818046168a8c1502270814e82fb00de1744c8d883c⟩,
⟨4721,0x1a6ece883e41b00d706302f01740b805902c014c0a004e0258080036,16,0x16724e749c6188826306150c3e988130fc26a8abf09bc2da04e2c5ab0b52⟩,
⟨1842,0xcc03e41b00d704c82240c2021,68,0x10ea223c24681a51ce21e6072f8140051a2084938895b0ea6609cbe3979f326020f07a28f4c03483ab4b0716112c243d403990eee3236646009a8c1e32282d483fc990e0e7a1cfc2e88b560e0e4bcc97e130025f4132c822135a1e421d50037800f1c6a0b747e38fcb1f9a3f087e48fc80c825b58c84190b322c6464c8f0602⟩,
⟨4164,0x36420f807903c0100070030812406e029,4,0x1040311075d8821⟩,
⟨4721,0x6b1c2020f807883040f207203401840ac04901b80a4010005,12,0x1cbe0a34c958825323805785120c44026a648cc8d8f50⟩,
⟨4164,0x69bb3a210107c03c818207203801a00c205602480dc06202900d8050010005,24,0x10ea223c24681a51ce21e6072f8045051a5e7c7a299301d5a3c5c938960f20883d4009a991b32306450c870821⟩,
⟨4967,0x6690138090018808403600d,4,0xc54100c1b70369⟩,
⟨6449,0x37afb22ce8892c0d0056024810006e031014808403c01800a0030010005,22,0x22203c60bf6192cbc70d2a1c9c06400c7828d00385e7cc8b1919323c17449c581351ddc6460c8a190e⟩,
⟨4164,0x364424b07c03c81b40d405e02c013809904481840ac04001b80c4042014,57,0x28d1cbe20940af0c44325638dc78b991c1e9664c0c989367244e1a289c6185330be6224c440b3b20881d502de8e3505ba3f1c7e09269321017449c5873d32163a70c87990d183c3f2409a87f91f90003c777192332366460c8a190e26b22d48c8b1919323c1cfc7e10641⟩,
⟨4164,0x1b2212583e01e40da06a02f016009c04c82240c205602000dc042014,55,0x489c6d8985f1e960158c4498881c6e1c9c59d8a0724e23110c958f1732383b34c0b97c532605e70bce979f050a411041087541c6a0b747e38fc124d2642c74e190f321a30787e481350ff23f20007991b1ddc6460c8a190e26b22d48c8b1919323c1cfc7e10641⟩,
⟨6449,0x6082f81780b805b82c81600a60500258080036,4,0x30fe62284d48b39⟩,
⟨1051,0x66e849609e04e02400c2021,6,0x31586610836108c20193b8⟩,
⟨6450,0xd3767444960f806082e81620900380124052005,11,0x5e7c0a699301d763af4a9e095b32366460c8a190e⟩,
⟨6451,0x6082f01700b705902c014c0a004f8258080036,2,0xc9893f2⟩,
⟨1842,0x24b0cc03601ae0990448184080021,36,0x137864cc822193208364bcc97e12fa09964b289ac8b520ea8003c71a8fc71f965af8b680d752dac1cc839e990b0ff23f20c8b0c1e321c1cfc7e10fc90c826464c8f0602⟩,
⟨1842,0x12586601b00d704c82240c2021,11,0x100c38584330e643f08320990b322c6464c8f0602⟩,
⟨1538,0x6601b00d704c82240c2021,17,0x12ca25e64d6438395fa16ac1cc8c84190b322c6464c8f06020ea83f1c7e10641⟩,
⟨1842,0x9283300d804c82240c2021,13,0x70725e6642096508e426b21be0afd0b560ea83f1c7e10641⟩,
⟨4164,0x337424b0480184082021,3,0x100c3858433⟩,
⟨6452,0xcdd65dc3300d804c82240c2021,53,0x19331378054c729819000385e7ca9e19301d9c649c1b70ee82d6a18a820d92f525e64bf097d04cb25944d6409a8b520ff23078c8b19192d983680b780db50ea8003c71a82dd1f8e3f2c7e48fc80c041744c8c1914321c1cfcc84073d20881cc87e10641⟩,
⟨6453,0xda06b03501820bc05c02dc1600a6050027c12c040,4,0x31104c3459c93f2⟩,
⟨4967,0x3647ac7cd203cc13809002480dc05202100d8050010005,12,0x384d9c0c802fa1cb63bac037813502a65e7cc981927⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨2499,0xcdd06601b00c104c82240c2021,48,0x18883c604e1960e0e065ad09b38821137864d43fc953c183c645876719192d6a5ad820d92f525e64bf026592ca26b21d500078e3505ba3f1c7e58fc91f9018082e899183228643839f99080e7a411021d040332683f083208732⟩,
⟨1842,0x66e83300d804c82240c2021,30,0x96512f514e85ad8c8f0228323221a460f99160f9c2d484e1843a086e100cc9a10440ea801bc00782dd1f8e3f247e406020e7e1cc87e10641⟩,
⟨2499,0x33760b904c82240c2021,15,0x2e1c78c0b5114e84d689ac88690fee3f207e48641323c6464c8b190b⟩,
⟨1538,0x3300d804c82240c2021,23,0x1cb46da0d402d6c4bd496509c33260649cc8f191910d264583fb990b0e6418083aa02dd1f8e3f247e40641⟩,
⟨1842,0x69bc19006102d00a4042008,8,0x1a6c1cb44349930324e6478c8c9916⟩,
⟨2499,0x33760d904c82240c2021,29,0x7ac108635e83938154028220b478c13771b681cc8c0d179f3260649cc8f191910d2307c77619160fee642c00782dd1f923f203208d96⟩,
⟨4967,0x1ac9d3781e40d006102c0124052021,15,0x1eb04218d7a0e4e05500a0882d001e1904778179f303464c0c93991e⟩,
⟨2550,0x6c8f4de0e006c826411208003c81840b6021,14,0x4e109f62e102d5877d82dd1f843f247e406411b2c64c0c938db4⟩,
⟨2550,0x1ac9d37836413208903401840b6021,62,0xc468b41315a4fd466e041b2d305a78b3f13d527603390aef8b4017d21f387320e5d0e7a1cfc9c58f4c1e8a015c15b8b561c6e38d839387041ea027d89b3805d183e64583aa000f05ba3f347e08fc21f923f203208d9613863b3871a992c1dc63bc0ba597c73260649c53a13721e304ddc6da191e⟩,
⟨6452,0x6b274dd9ba12582a0120079030816c042008,7,0x4c9420185fb1b6a1cfc9c585d1⟩,
⟨2550,0xd64836413208903401840b6021,18,0x4e109ef0e085c205ab193413ec0b747e10fc80c8236584e193721e304ddc6da191e⟩,
⟨2550,0x6b241b209904481840b6021,19,0x100cc830433320e2d5874e19341d3227d878c13771b680b747e10fc91f9019044e1991e⟩,
⟨6453,0x3593a6e06402a01200790308168082021,7,0x641cc830e9c08062e1c2198f21⟩,
⟨6453,0x6b274dc0c805402400f206102d0160042008,25,0x194096a397839707ac14d02970022882d0ff23a7039f8b56326a3540790979f303464c0c93991e01c434d80078641⟩,
⟨6454,0x337424b06d82400c2021,3,0x106ca0113dd⟩,
⟨6455,0x6b274dc0d904c82240c2021,36,0x2e61e8c72f0279050804d43fc9907320c100c37d06fd0df010ccb8415fa16ac64d89bc13771e3064d400782dd1f843f247e406411b2c270cbcf9930324e647869b09f6⟩,
⟨4699,0x6b241b20990448184082021,50,0x5d8925b28144fd8ab40661320e4f70ab099062e845cdc9bb935a2e1057e89e7134508062d8482207070cce10cc3aa0fc23210270c7670e351dc63bc0ba5979f1e8a12dc0c78c1f326e3f24071000f0c8264c069b09f61b2c649cc8f11d6⟩,
⟨2550,0x35920d904c82240c2021,16,0xe8c3c609bb993616ac496cc9b89f63260649cc8f02dd1f843f2432089c3⟩,
⟨4699,0xff07883041600af053028011c040,6,0xc458b3e24605444a8c1610⟩,
⟨6455,0xd91e9bb3740f8053024011c07003401840b004902000a4042008,35,0x394c1808057056e10dc2018ac2154022b492d8798029a3d30533827b30345f1cbcf8a5e105a64c078c0ece324e1d50037990d026a64c85a9073f0e7a2d580078641⟩,
⟨212,0xdd5ec8b37424b0fe03e01e20cd064030412006803081680b004901d80a4042008,27,0x38d87a281612bfa035078b0d411a5464ac0c78056056810dc20186001584003c32085d132306450c87073f1b3e64d8be39930⟩,
⟨6456,0x92c25007902480bc052005,3,0x1e600a68141⟩,
⟨212,0x1babd916b233740ff07c03c41900b8058029812008e03401840b405802000a4042008,38,0xb4f0ce32a6c30a0690005632563c58c9c087501a853d845098f531ba5350381925b2c201d5039e993616a46458c8c179f193c0140be39930001e190460f19193228643839f8b56⟩,
⟨6457,0xdebed3b5e9ac711804001f00f107603401900c105e02e01600ad054028010007f034017809204001780a4010005,26,0x6b40af0003a22c8262027a04f60dfc3c791f01cf0520875618892a5c54c4a9b0b3a026a646cc1719382f3e2d58c6698dd⟩,
⟨6458,0xda76c8425004901b80bc052005,2,0xa0078d⟩,
⟨6457,0x3757af4d3767441f00f106d03341900ba05c02c015007f03081680b004902000bc042008,34,0xc9c87032c1e3d1461689c232741c983938d2000ac64aca7b0f1629a82208c9c08c7111822f03aa000f0c822d583fc8b5232366460c8a190e18d05e7cbe39930⟩,
⟨6459,0x3f41e20ee06d034019a0c105c02c0080021,5,0x18dd2a6c1c0cb47960f⟩,
⟨6460,0x6eaf69dac8cdd03c41700b004801fc0d006102d016009204001700a4042008,39,0x69472f888f02a60a604e10c2d1e8a64eca8a08ad10ea2a805610ce3080630a021b8d2000ac1cf4c9b190d16a46458c8c991b32305e7c64f00502f8e64c000786413228643839f8b56⟩,
⟨212,0x6eaf645ac8cdd03e01e20c805c02c01500a604802380c205a02c0100042008,31,0x34a85270c391c6e20b478b192b327864e47a600d40e7a1fe4c8c0d9f326c606864f00502f8e64c0007864118d0645860f19193228643839f8b56⟩,
⟨212,0x1babd6466e81f00c805c02a014c09004701c00c205a02c0100042008,24,0xe4e01584230eca01a86068be3993032306450c990b520e7a003c320993718d03078c8707f90e7e2d58c8b1919⟩,
⟨6457,0x10481700b00550248030010005,2,0x13818f⟩,
⟨6460,0x1ba9da76bd34dd9d107c03c41b40d905d02e01600a604702040f207003401840b404902000a4042008,37,0x16072d7e5b046a0993906d20fb0a7f08a129a864e00a6925b2f4a5e7871d0f4b2f8c5f08be398f500ac1c0c71b87270e5c3d403aa000f0c8236585ab0b5232366460c8a190e⟩,
⟨6460,0xd6466e81f00d906402e01500a604802380e006102d0100042008,57,0xacf1df43d10c9d951429a8223c44688a119c60fb06140725086e348064f005600a064e00a697a32f885e70c111817302a6068423993c32563c5cc8e0ecd01a8367c93499363246646cc990b520e7a003c3209749326e31a060f07f9322c64646cb19183228643839f8b56⟩,
⟨6461,0xd90892c2c20f802480c0052005,6,0xa68f172f3664c0bf917f6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1051,0x6eab5919ba12587f01f00f206082e012c09004702040e006803081600920300148084022008,41,0x41b244e4f58afe985f1cc63278c44988800ae0140a0797c51e963d10bce82fe1c6e38d805c082d32563c5cc8e0ecd0ea801bc934991b32306450c871932322c646439f873d001e190421b8f50⟩,
⟨1051,0xd6466e81f00d906402e01500a604b024011c0700308100042008,47,0x397cc9581900f503c5815b82b4027e0534be3979f3260106cc7a87031ea01818c9e8444086e100c2fd8db532785d24c9b993218d0003c3208d960ba24e2c724873d326c1fe45a91916183c6464c8d99183228643839f8b56⟩,
⟨4647,0x1a6ece886d81ec0b8059029812c036,2,0x4d509bc⟩,
⟨1051,0x3300990448184080021,68,0x115a542c550130c158455842018c2e086e0ad00c807981cac09ec0a982fa1042489c41d15582e8e5d1877597c72f3e5ac4c3f99301678649ca9e160e26ec4dd09b71091083664609ac8135183c64505a907f9321c6434c9b073d0e7e2d583aa006f001e38d416e8fc71f963f047e10fc91f9019046cb09c3322c64644fb0602⟩,
⟨6460,0x69bb3a224a09403641500a004f827413209604a024011c04901c00c0048008,24,0x29d65028929988c30be618c90f93f6272058389bc0e56107831a041b0284050a4d649e695fa0ff26460c8a190e⟩,
⟨360,0x33009904481980c2021,76,0x30b24b38a348ec52720561853501682ac22fdc6b1169c2e1007b8671872805640ac415a01901cf0397c0098fcb1f9a4f34bdd97991d9a38d4c8d992b32383278028083f32605e7cc8c0d962f8a5e74c9e01350ff2003c33086670df41be0afd10440e0e64204e19916230a3f207e08fc705ba1d5060f0fc9323227d83011914321c641cc8304030866106c7e10641⟩,
⟨6462,0x1b22d6389281f20d9066828013e09d04c825812808e,10,0xc2d1860259c487c9c813f626ec4de09e695fa⟩,
⟨360,0x19804c82240c2021,60,0x2e10270853f88251e2e64f87338168193c0140c95883f32383bbcc9398172f8a64c0bce179d2f3e64f0c91991b323004d460f19140ff2643833099070df41be0c8315fa08064110383866708661c1020d9916323227d8c8409c3230a36583010754001e0b747e38fc11f843f247e40641⟩,
⟨1051,0xdd56ea73a21fc07c03201820a804e82000e006102080c0010005,30,0x64f13d62c1e01407a20e632f8a3be0738179d2f3e0a1c144013518883a703fc8c1e322c6464c95991e1e2e6470766992732366460c8a190e⟩,
⟨1538,0x1a9cce884a01f00c80540104060005,6,0xa30e9c0ff23078c8b190e⟩,
⟨6462,0x364624a0cf03e013e09604702000c2049,8,0x2e1048a04e10b6513c62d58afd0f18⟩,
⟨1051,0x6ea73a224a0fe06781f00c8054027c13a09604702000e006101c00c0010005,14,0x14281351d381fe460f993e323c6464301179f3260106c5ab15fa⟩,
⟨6462,0x359224a04c82240c2021,49,0x1708267655849c815832c043ab47578ece324a27d8778174b323c6168c741851279a3c8420d8707321019844720667320e641820184330df41be0afd070416ac63c4c27185f309a05a09348fc21f903f247e08fc705ba38d40078641⟩,
⟨6460,0x3647ac8ce8892844221d0fc03e41500a004f827413209604802380c204901c00c0048008,25,0x12ce193c4e405b596042c0420e874f193c050a5e7cc980ece324e38d4c2d0b5625e64f34afd1914321c1fe4c8b1919⟩,
⟨6463,0x24a0cc83e41e40f106c027c13a099,20,0x2e104cecab093902b0c5c4cb0116da2b406134c2d184e31d061449ac93cd2c1c57e8b991852⟩,
⟨6464,0xd916b1c49419e07c836414009f04e826412c08e,5,0x121f27204fd89bb1378⟩,
⟨1051,0x24a04c82240c2021,48,0x10780520c9f99402e9264f009a87f9183c6458c8c993e08366460c8a190e0e0e1984c839908320c239020186fa0df0199c21987042bf42d583aa000f1c6a0b747e38fc11f923f209348fc20c82617cc2698f1309c63a0c288168⟩,
⟨6460,0x3757b4ed9167444961c00db03e41e00b8053028013e096040018409204001800a4010005,25,0x161116823d14aab075313523d309f909ad13780bec0379918322864385a9990f321a6458c8c991e2f3e5f1cc139930⟩,
⟨6462,0x6f5f69da6ece8892c43a1c005f02e014c0a004f825811c08003f81f40d004902000c4052005,28,0x1cbe06940a9888f12ee21d42fe8eac245a231ca8115561b9e2ce4913185f30fa1744c8d9918322864385a9990f321a5e7cc17095b⟩,
⟨6460,0x1babda76c8b3a224b11208743800f907803681740b8053028013e09604702000c204902000a4010005,38,0x2b0c3c0bf621d4c9d0c2e114226f0ab093ed27e464f87a295bc1e985844b090b3c12b664f0c3e98ea0ba24e2cc8d8b53321e6434c8b1919323c20f0c8c1914321c5e7cbe39930⟩,
⟨6460,0x6c8849622410e87001f20f005c029813e09604802380e006102480a4042008,36,0xf50397c09f819012b60adc15a0b380e4e1cac7a8193c2f8e5e7cc98083c1d943af43aa000f0c82646cc8c1914321c1cf4c9b0b532088642cc87990d0e7e6458c8c991e⟩,
⟨6462,0x6641f20f207883681b00c1,7,0x5808b99184d309c6148c741851⟩,
⟨6464,0x369dac70b005201c008003401840b0050024806c010005,2,0x2b0606⟩,
⟨1499,0x369da6e12584a017e09003f81f40c205102480a404201c,24,0x115a542cc9d05db158455844e10403185a10dc00786410ba24e2cc8d9918322864385a990443216643cc86873f⟩,
⟨6465,0x1babda76c8849622110e87e03800f907803a01b00bc05c02400c20490148084038008,41,0x444080617ec6da8c3c3280176c59c895b0ea63d307a28f502c065810acf8754001e19042e8938b1c9264d85a990443216643cc8699163232647841e19183228643839f979f2f8e5fd8c139930⟩,
⟨6466,0x3757ac8ce8892c3f81fa0db03e41e00da06082e814c09d04b024010005b02480a4010005,33,0x13d52c123d1464f0f270c0202344d68a8c1502131014f828505f6111020185fb0c1836d403785d12716642cc8b1919026a20f0c8c1914321c5e7cc139930⟩,
⟨6467,0x19907e83e41e40e906c033418209d,11,0x5c4cb9515d42c0a4f54b0898f1309c63a0c2893cd⟩,
⟨1499,0x1b4ed91092c38017c0a404a01e00bc05c024010007f03e81840a20490148084038008,19,0x2ce44ad85db0ea61d50007864132306450c870b532088642cc87990d0e7e6458c8c991e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨1499,0x6c881f209904482000c2021,77,0x29f2ade256c9808b292c243d302ed8f4532862b082018437193c65000280c3c32841d50007987d31d463c42e88e4910785e7cbe397f6304e64c0ca093cd0c9e4e30c9e184f1f823f2c7e3938b0e7a614c7650ebd1c6a64f85a99044321e6434ba49376326c642cc8c19140ff264587e40c1e323264787e4990e0e7e4d6820d988c31d06144c27184d02d03f0832082dd⟩,
⟨1499,0x36440f904c82240c2021,50,0x3d40e5f027e06404ad82b705682ce0393872b1ea0176cbe3979f326020f07650ebd327c4dd85a9993620881cf43fc990b183c6458c8c9749323c1d500078e3505ba3f247e4184f02d0643cc86991b32306450c87073f08363f08320935a⟩,
⟨1875,0x3e41820990448184080021,25,0x15a413865cccaf119362ddc503059e11d3282c58383aa0fc20c82613cc74188c30a205a020d935a1d9c176c71a91d6⟩,
⟨1499,0x1f20990448184080021,48,0xc022a305408f45050a5d087a804420806567c4fb05fb1b6a3b18c8c873210d204d4c8b9916326c1f385a90b510ea6003c16e8fc91f906134c2718e830a205a02e8938b0e7e106c7e1064126b43b3871a979f304e64c0c9385db⟩,
⟨1875,0x990448184082021,15,0x17ec48b873211c81fdcc85904405ba3f087e48fc80c8217449c5841b⟩,
⟨2276,0xd64e9bc0f20680308124052021,2,0x6221367⟩,
⟨2499,0x33760f806402a00c2021,9,0x8e41e306478c8c8869183e64583fb990b⟩,
⟨1862,0x1a6f04c82240c2021,35,0x474c59c07ce1ea0239077d8a741d321d18c980f181d9c649cc8f1919183e64583aa0e3505ba6144c2781680e7e1cf4c9b09c30bb61d4c7e40fc908363f0832091d6⟩,
⟨2276,0x3593a6e12583e01900a80480184042008,6,0xc9a8d8032683c60c8f09c3⟩,
⟨337,0x359024b0fd04041f00f206403041700a8053024011c07903801a00c205a02000a4042008,43,0x544938888f13840fb0617043700ac64e00a697a32f885e7077d18171e882928152992b2b745840b07991c1d9a0350007864124d2648cc8d991832281cf4c9b09c318883078c8c990e14f620b47a8073f⟩,
⟨337,0x1a6e12587e82020f806402e01500a604802380f20700308100042008,31,0x64f43030444086e100c2fd8db502a25d24c9b8c44001e19042e8938b1c92646cc8c191413861fe474e0b53321e643460f191911c8643839f8f50⟩,
⟨2550,0x34dd9d1cdd092c2f812804802000fa06802d80a4048008,10,0x3008a8c15020a1422204030bf636d42e8938b⟩,
⟨212,0x4c82240c2021,51,0x30f006a09f61e8a609cbcf960f32603aec78c0f1702a23d4059e1932183c64644721359026a2d4c74e07f90e8c64d839e89c30bb61d4cc8d99183228643cc87190d0e7e106cc75184f309a05a07e40fc91f843f047e582dd0ea8003c3208e35⟩,
⟨337,0x6f5c0f205c02c0154088014,2,0x6a804b5⟩,
⟨360,0xdebeb241f005c02d0160088014,5,0xd50096a3c6069b191e⟩,
⟨1499,0x7f02000fd07603641aa0c1,3,0x581cb5f96c1⟩,
⟨1862,0x1ac707c03c010007003401840b4029,5,0x181a32602118766991b⟩,
⟨1875,0x33a026612586642020f10608244110087,5,0xf86308c63a8c28184d⟩,
⟨2118,0xd9182000f20720340160052027,6,0x3d60d7a10866068c981927⟩,
⟨2276,0x2f008003c81c80d006102d01600a8037,7,0x39c06910a69144228344e50d7a⟩,
⟨2676,0x10481700b0055026808003a005,6,0x56e84b00242064406f9781⟩,
⟨3782,0x33a024b04c01d00b805802a80e001a005,4,0x2ef006281bb8084⟩,
⟨3835,0x23011088742000f907403681920b8,4,0x2cb856b4acf98e9⟩,
⟨4967,0x375424b11804041f20da06803241820a904381840a2005,8,0x2ac234545a3174703803ee45e00fcc⟩,
⟨2129,0x6ea84120f806401c00d2029,6,0x41d8c211e2e3bcc7790851⟩,
⟨6452,0x1b2207903a01b40d006482e014009904381680ac054,5,0xd3026c84d888458d9f⟩,
⟨6453,0x1e20e806c03241700b00500264122087,11,0x44f8c27905d308a44c8812189c23283f2495d91d6⟩,
⟨6455,0x26708003841b60d80680324140099,6,0xc638e1b234e3928ab091d6⟩,
⟨6460,0x1bd704001c40d00490178080022008,3,0x900c06976c⟩,
⟨6465,0x21104001c40d00490178080022008,3,0x900bb4980a⟩,
⟨6466,0x8801340920300100044010005,3,0x8c4235007b⟩,
⟨6468,0x1a6e12588c42000e806082f01600a901700b0038018,7,0x21e828f93f1235c6234a5111d6⟩,
⟨6469,0x11804001e40f1074033c19a0b0,6,0xb4e17142a645494c6e967e⟩,
⟨6468,0xd37092c46210007403041600a901700b0038018,5,0x10e0328861d87ad91d6⟩,
⟨6470,0x1ac7ce8092c3300c905c0280132073,13,0xee826c442348a50da02de436d87e48f5c320a6418c8391d6⟩,
⟨6471,0x19907903c41d00ba05c02a4110087,6,0x7ce987429246148c28184d⟩,
⟨6472,0x6f5c0fa06102c0154092005,3,0x12dc0c780e2⟩,
⟨6473,0xa003000f206102080ec04001b,3,0x17bc5cb0a83⟩,
⟨3994,0x19d10d403a01740b805802a4110087,5,0x10cb2e2e437c8ad0f9a⟩,
⟨6474,0x69bc3f41f80fb072033410107c83a01b40ba050826412e087,28,0x182630b86900e2b0be23c9c99f860a0c184e2c2e896d92ab85d54ad196c61b405ad8b66156120b0415c9ad1377323264583aa0f50⟩,
⟨6474,0x34de24b0d483e41d00da05d02a4132087,68,0xbe233c46170ce6183e3284b0f8cbe23ee46dcade11ea29f45d08a4911b41d9c07c071a92441c564e3099f938b0ba2004c007983830e41d5093c0f5025f84be497996421e985d54c93991e2e2e5b50ad195612af65abc97a9300226a6528c4d98ea31bc614cc38937921025d2cc2898751f904d68c73987426ee6464c8b11d6⟩,
⟨6474,0x1a6f0d483e41d00da05d02a4132087,9,0xbb62bf42d58ca5137921025d2cc8c9916⟩,
⟨6475,0x69bc2020f907403801b40ba054826410e020,33,0xc3b0dca1b846168dc02ac2304c7a60f452142625cba195452e84651ca490ece1c6a38acba597f63260649cc8f135a26ee3f207a8154b213e6528c8c9916⟩,
⟨6475,0x34de10107c83a01b40ba0548284132087,33,0x8fb18603168ade1561183e63b88510f4c1e8a43bcc2b98551d9c5094b86970c267e3924b84994b0ea8649cc8f135a26ee256c9c5954b213e6528c8c9916⟩,
⟨6476,0x1a6f133092c1f808003f81c4092030,8,0x120a30c062d0f45324e6478c8c9916⟩,
⟨6477,0x34de26612587201f80fa074036813208704001fc0e2030,6,0xb2a0c13183e65307158e35⟩,
⟨6475,0x1a6f08083e41d00da05d02a4132087,36,0x28b8568c8ab0fa821945584ca68f4c2b785c34b860e2b1c6a3b38ca3984d20fc63bcc74989c267a652c9c5954b1ea05d2cc93991e26b44ddc7e4095b213e6528c8c9916⟩,
⟨6474,0x69bc1b40ba054826410e078,28,0x267e38ac9c58e352bf43b388e0949222166160c7318e429763c10ca5909f32944d689bb8f181dbc5d2c776191e323264587e411d6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨6475,0x1a6f08003e41e00e106d02c4152099,20,0x24c649e89a594f02a20442cca50fc81eb661f0a5d8ede1dd86478ba59919322c3c849bc11d6⟩,
⟨6478,0x6f81fc0c005f82e816c0b1,2,0xa841500⟩,
⟨6479,0x33760c805400dc06000a,3,0xbf43fb990b⟩,
⟨6480,0x10481f40e203c01800b403a005,4,0x113c0d1c09b0080⟩,
⟨6481,0x24b11203e41c20da06082e8160099,4,0x1654582c5e0138b⟩,
⟨6482,0x3300d80528280132087,3,0x410897c9453⟩,
⟨6483,0x22506c02f4140099,6,0x82112fc2b60613c7ac11d6⟩,
⟨6484,0xd3783e00c80550248110070008,17,0xbfb14d00ac4c0d17c71aa064c06300f18324e310cc8f19191cba64586a78d4a⟩,
⟨6485,0x3c20ee07083781b40d8068033c18c0ba04d826412c04e,11,0x3f0489f0cdc267e62a07ad985830a46308c6391d6⟩,
⟨6486,0x3539a6ece884a01f00c806002a0060005,2,0x5a90602⟩,
⟨6487,0x35921e008003841b40d80678334140060,6,0xb5b16852d2e387470f167d⟩,
⟨6488,0x7f02000fd072838419a0bc,2,0xae7168a⟩,
⟨6489,0xa401a00ce04f0268124088008,3,0xac05f48c25⟩,
⟨6490,0xd3788941e20e106d0360192099,6,0x85516672ca662647ac11d6⟩,
⟨6491,0xd37e5d83900f206c032418c08803901c00b804a,22,0x3d8358193e2f9069004031f5c45b48b891321d643b38bea1930324e6478c8c991600203d70c8291d6⟩,
⟨6492,0x6a744cc24b06883240f404c,4,0x2c985a4864f8c81⟩,
⟨6493,0x6b240e202900c8044014005,7,0x11180368ef02f3e64c0c93991e⟩,
⟨6494,0x6bdf3a024b,3,0x36806db16f2⟩,
⟨6495,0xcdd65d84cc24b088036c0f40710180080022008,14,0x11f8ce60bac320403c807b046e11f02e8938b0020641424011d6⟩,
⟨6493,0x35939d1cbb092c1b60a804c01e80e205c02a8064022008,25,0x2a17b4175811280911384657c22b074d15821fdccae938b062e1744bb617793260649cc8f048001c40040c8291d6⟩,
⟨6496,0x66ef2ec11003881400740290138080022008,10,0x43a007a076408dc0440010320a120022311d6⟩,
⟨6496,0xd91e6ef2ec24b06d832413007102800a4022008,37,0x165e161438b439c875432c02a54296827a017a01b4c8c88581dd86458c88190b32140c5c30905d127165008bb60480026a1118b3580c20020641476e179f3260649cb7711d6⟩,
⟨6496,0xd91e5d84cc24b06d832413007a03880a4022008,9,0x195f0e9a6580223176c3260649c240047c⟩,
⟨6496,0x1b23ce8e5d84cc24b06d832415009803d01c4022008,10,0xcaf84560e9a2b043fb99602ed864c0c938480⟩,
⟨6493,0x65d84960db05402600f407101b80a0022008,21,0x3c2ef23514c98195d324e34d8c8f19190afa64582a6074d0ff21fdc6da16f20020641424011d6⟩,
⟨6493,0x32ec267125836c15009803d01c4022008,40,0x1462f682eb0d2a0122024811297772f3a5e6814e886c32566470c93993005e015303a6990b05ce2084223195d13844e2c18b85d11b686480b79991832286438b790edc0020641424011d6⟩,
⟨6493,0x65d84960db06482240f4071,32,0x50a2134bcd82822ed015d8caf81350a981d3440d87f932166458c8c8eee323c6580cae8fcc1f9212007ae001007fc6414c8c1914321c5bc816e91d6⟩,
⟨6495,0x34de24b07800c0052019,8,0x5e4217418b85d11dd86478c8c9916⟩,
⟨6496,0x32ee09e04e0084032011,4,0xcc418a8206040b⟩,
⟨6497,0x92c1920a904f0270112010,5,0x4011eb846087e611d6⟩,
⟨6498,0xd6487801bc0dc0648264122071,6,0x70e127a26d04ae87168e35⟩,
⟨6499,0xcdd88c443a0f207083601920ba0548280122019,14,0xa51859216a2466080c1032295e6430c8c9916321661d87ad91d6⟩,
⟨6500,0x337624b05401c4074019,5,0x195f12381fdc76e190b⟩,
⟨6499,0x19bb07903841b60d806482e81520a004d82440c0019,5,0x19633184631c70312ba⟩,
⟨6499,0x66ef2ee24b070836c1b00c905482440e2019,32,0x1c4e5b6035486af0b0a165049b0b5125281d50cb192ba1c92649ca59191e32326458c85974a32186460c8a190e320e641830905d127644ecc9db138b⟩,
⟨6501,0x353a24b11803e81f20f206c03441920a904881840b0020,12,0xdd632d8a4f8c9f2ac24ae095e17f63260649cc8f1919⟩,
⟨6499,0x32ee24b06d836019209e04e02440e2019,54,0x44988830d441acc2c289361e983d405a89757298458107a284b717c845b8cb298e931384660a518f180b4c16d43ac0e2d32c65ed8c981927097a34d86d814b2323c6464c8b190b2e946430c8c1914321c641cc83118232c82af09dc06120ba24ed89c591d6⟩,
⟨6501,0x32ee24b070036c13c09c04001c4082019,21,0x6620c5413e4266055b0d66161449b0bc00ba236c0bdb1930324e64787169919322c1d60c8593b8⟩,
⟨6502,0x32ee24b11803801b60d0064827813808804001c40b0019,54,0xc3a8f5a22c043fcab08ce422d834546750be40dc212dc6e00f452c121ff054a996532206428bfb1930324e12f469b086e2964659055e06120ba24ec89db138b0eb03c602da8e2d1b605d28c86191832286438c839906323c6464c8b190b27706270c7a91d6⟩,
⟨6503,0x6eaf4821fc07d03e41b80ba04081c40c203a,5,0x16091e8a2a547198b95⟩,
⟨1880,0x32ee24b070036c19209e04e02440e2019,45,0xdc01e8a1b84b048d20152a6598cb2996731ea4660a518f180b6a1d607168db032206428ba5190c32306450c871907320c5fd8c981927323c6464c8b190b2304659055e13b80c2417449d913b627163658cb191d6⟩,
⟨1880,0x1977125836c19209e04e02440e2019,43,0x631c710119a25283d4054a85b60b283a3c78c165e257439243ac196327664ec830905d1271636c0c88190a1dd86068c9819272964659055e191e32326458c85974a32184ee0c8c1914321c641cc8311d6⟩,
⟨6499,0x12583c81d00e106d03601920c10548278138091,11,0x4e30a041855237046f894a12a029444e2c95d11d6⟩,
⟨6499,0x1977125838419209e04e0260122071,39,0x3ed8c4d0f5b31ce52eca5c86af0e3216142ca091416a2658cb2c92ba324e52c8c8f174a32186460c8a190e320e64188c1196415785ad83ac05481aa434d86d81919322c642c9dc11d6⟩,
⟨6501,0xcbb892c13c09c0388184082019,22,0x33104f90c541acc2ad84cc172a161448a0bc00ba236c055e17b63260649cc8f1919322c642c9dc056f⟩,
⟨1880,0xcbb892c19209e04e0260122071,45,0xdc01e8a1b847a816041a2452ecc74989c23342d44cb2965a1e3015bc2d305b51c5a658cb5b0758230452c8cb2054815785d28c86191832286438c8399061aa434d86d817f63260649cc8f1919322c642c9dc11d6⟩,
⟨6499,0xd3788c01e40e806d03601a00c905c0280132088,7,0x61407ac9146182631acc4e11d6⟩,
⟨6502,0x24b06d03041700b00500278138086,8,0x27185020c2a98881eb03d589c591d6⟩,
⟨6502,0x6b244960f206a032418209e04e0264122060,23,0x472491c9408309e3dfc8920f9020083e3ccb316b61c0c631c8ca127f26b24e2c8bf12ba26d049e871691d6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨6504,0xcdd892c1e40da0648278138099048821c0e2055,44,0x35e328473208321aa058c09d20e8f1e301fdc8b5938c2d243ed480110f43134614c7f5985230a0613482c10042200003c9c5990c1dd864c0c93991e22fc4ae89b40e2d16a2659871a96b61aa46464c8b190b⟩,
⟨6504,0xcdd892c1e40da064827813809904881c40aa03a,42,0x3c6877e114e39903fb8f182c6052d0b350e9e139245ac89889bb2656212c89f1897309a3d6c7ab19682d6c6430bcf9930324e64788bf12ba26d049e8716891416a2659871a8d5232326458c8591d6⟩,
⟨1880,0x65dc4960c904f0270122071,52,0x114e3c60b1808c72cd645aca6c914b20ba4838ab0913e31323fe87e811a71eb66148c6218c7154238189db13b327641848cb4127a26d04ae8716917e1c6a1d602e8938b15785d28c86191832286438c839906323c34d8c8c991632164ee06d811d6⟩,
⟨6504,0xce8e6ec4620e9072036019209904381c4074005,34,0x97d11a21354415c9ab09bb02845ca8453971731041eb83ac813512383a78bcf9930324e20b478c166b2e946430c8c1914321c64783fb94b432326458c8591d6⟩,
⟨6504,0xce8e6ec4620e907083241320870388154074005,34,0x9a58b51210c2e6c4dd87ac0eb6397873999680eb220b46a801351e3024703fb966b29683a78ba5190c32306450c87179f3260649cc8f1919322c642c9b41852⟩,
⟨6505,0x66ec4620e8070832416e09904381e40e8071034019c074005,21,0x7ac0eb22e6c416813516a224703fb934b21464218c86179f3260649cc8f1919322c642c9b41852⟩,
⟨6505,0xcdd892c4620e8070836c19209904381e40e8071034019c074005,20,0x16a22e749a58a20229626ecab09969303464c0c93991e32326458c858fc927644ecc9db138b⟩,
⟨6505,0x66ec49623107c03a01c20db06803241320870388154074005,55,0x22f4359891c1e982d4484f87542e1c58307a8120e1c0c4ed464818c531e2628c7a2989a31303a9c3b688881f6606bc0c6013b0328227445301c51ca665a46a80e8f1e303bb0bdb1930324e6478c8c9916321639247e4936827644eb8c888aa10c2417449c59876⟩,
⟨6506,0x1fa0fa07c83a01c20de06e03601a0060,3,0x389cb6c170c⟩,
⟨6507,0xcdd892c1f80e8070836c1b00a104c824010e071,20,0x133026ec47185f413922e78354893016a24d2c3aa05d12f6c64c07a29927323c6464c8b190b⟩,
⟨6505,0x674737624b11883841b60d006482641200870388154074005,15,0x55848a591a732d665a8cb499681c923f249b413b227664ed89c591d6⟩,
⟨6508,0x337624b0e404041d00e106d83401920a104c824010e071,25,0x8ff1e983c606560e792e1c5c3064f910132d63ecc8b8990c301a64c0c93991e32326458c858fc926d024c05a8934b⟩,
⟨6505,0x33a39bb12583841b60d006482641200870388154074005,42,0x43a079a11261d6409a86b115061fdc78c14b42cd43a78cb606b312602d447a8134b0ea8389c70318c7313865a4ba5190c32306450c87179f2f6c64c0c93991e32326458c858e4926d04ec89d9938b⟩,
⟨6508,0x337623007903a41980c903880e806e005,16,0xeb804d40e2891c0fee3c60a5a166a1d3c5e7cc981927323c6464c8b190b⟩,
⟨6509,0x33761e007c03841b60d8066026c132071030015406e005,18,0x9a58b511c0e2e747a80a20038a35407478f181dd86068c981927323c6464c8b190b⟩,
⟨6508,0x19bb12588c01e40e106d83301920b704c82400e205502780e806e005,18,0x49808f116a2560cab9996d32d863a4c63938b324e6478c8c8e4926d0327cc8b190b⟩,
⟨6505,0x19d1cdd892c1c20db06482641200870388154074005,41,0x158331cc3c60c7908322bb22d443fb92fc260065aca12934b214246888d3996830ec6148cb60ce42ac22708b26964f2ca865a49db13b227165d28c86191832286438c8f1919322c642c9b411d6⟩,
⟨4255,0x674737624b118838419209e04e02641200870388154074005,55,0x1abcacf935a1e301adc77f18e82150626cc4c1897215248e00fa87ae0eb220b009a885d0fee427c5a89264127a54409a5875427184234cb4187c308461d8c2c185227163b70c860eec2f3e64c0c93991e18d6004c7e4936822004160b5b19691aa46464c8b190b⟩,
⟨6477,0xd37892c4600f907903841b40d7064826410e071,26,0xca693a4127a55847a615bb2e183d40abf16d72b1c42b0acd0fb92cd64d689c59927323c6464c8b0c6b1f924da0c4e18ef⟩,
⟨6504,0x66ef29024b11804041e40e807083681920c604c81c40d003a,22,0x8d2893d1238256c4770ce4193e509469010a91f5a3ed4c8c9916321631ac7e48f5c26d062707a811d6⟩,
⟨6504,0x358f9bbca4092c46010107083681ae0c904c81d00e203a,63,0x26d89d2188330fa58304dd8ca1309a3d144638a292d2444f83b681af114c5b447d8142b038a394c98c87ac1dfc1eb853e006b0eb22044416828a026a24703fb94b432d03d409c58edc322e6498bcf981a3260649c0080fc926d0440082c189c1e303a3cca68f5c2e946430776191e32326458c8591d6⟩,
⟨6508,0x19bb070828413207903880e8060027,16,0x10e81e6844986b30d622e745a8934b0ea85ed8c981927323c6464c8b190b⟩,
⟨6508,0xcdd87802000e106d035c1920a804f0270136099048021c0f20710340180074005,30,0x70f164f2d2e48e0a88138c03e0614cc1e984d227c65b03d70759105a04d448e07f72f3e64c0c93991e32326458c8580131f924da08801058⟩,
⟨2011,0x19d1cdde5204960e1064827813809904801c40aa03a,43,0x1f6cab08b511dac2e74b490e8821523eb49aa94b210dc65b0cb40d501d1e3c60ca698c73138427c88016b632d24da07e4938b1dd85d28c86191832286438c93991e32326458c858d5200203d7072491d6⟩,
⟨6504,0x6b244600ff07e83d81c20d706482a410e060,9,0x156120b8388c98c90f32da0596488016d1⟩,
⟨6509,0x359224b08003fc1fa0f6070835c1920c1054827813808702c00e0032014,22,0x24105130ea84c44a0b13a427444e30c46985832d05b4488016592da04e2cbbc9930324e647872494a2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨6509,0x358f9bb12583e01c20c905482781380870388168032005,54,0x3b5806b1cc83a9c01e02ee2c0c4ed43aa18f5280a46e08dc87fc276c4ec830916b632da52885a88f451e983bf85ce8ed41daa3d402d08d500b6c16182d60e8f1e304e2c18b85d11dd85d28c860d522ef26068c981927323c038869b1919322c642c43711d6⟩,
⟨6510,0xcbb892c3f00f9070836c19209e04e026010e071,21,0x14c20d521abc38c858512602d44878990c322e649cc8f1919322c642c3ac19640a902af09dc165e⟩,
⟨6510,0x65dc4960f9070836c19209e04e026010e071,32,0xd5e381c38c858512b649605a898c6237261a88e218e831d265b830905d127166430c93991e32326458c8587581c92528ccb2054815784ee0b2f11d6⟩,
⟨6511,0x36a1a6f11883e41e00e807083681a80c9054827813809b04c0240110087,23,0x3ed87dd189a311e639cc7292db21e24e809d09264271846e4978187c30b0645ca51965e2d6c6464c8b11d6⟩,
⟨2011,0xcbb892c1c20c904f02700e2010,43,0x1abc38c858512282d44878959a31d265bccb7165e294665b4cb094b232c815203ed938b1db82af0c8b974a32186460c8a190e320e6418c93991e1aa434d8c8c991632164ee06d800101eb810043ac11d6⟩,
⟨1391,0xd64e5dc1c009e04e01f40e205802a806c032005,17,0x662049818a803586ea024412dc6e00e332ef25fd8c981927323c03882b78e2d⟩,
⟨6509,0x6d434de24b08003e41e40e006d03241820a904f0270130090,14,0xa0b1259238861a8ace94ba29765974a59191e32326458a5191d6⟩,
⟨1391,0x65dc4960c904f02700e2010,44,0x237263d43fe13a50c2465b4aef96111e8a15bca518b511e3021b8cb285a60b6a65902a40e351c5a1f6c00804010eb017449c58abc2e946430c8c1914321c641cc830d361b60649cc8f1919322c642c9dc11d6⟩,
⟨1880,0x69bc0e206102d0124014008,3,0x30b01140c5a⟩,
⟨2011,0x65dc49609e04e012406e019,23,0x3b431500000cc4085012782490afa5de4c981927323c12f416083170ba2165869b1919322c642c9dc0db0⟩,
⟨2011,0xcbb892c13c09c0388144092019,62,0x98915bc2c183c1076f0f181bbe2d4401d82240cc418a8076905c2204003cc770f5831cc615cc2a969727185ad89d213b618623390614938b1dd85d28c86191832286438c8399061aa45de4c981927323c165869b0e2d0eb00b046d803170ba26464c8b190b138452644dd87db32c82af09dc11d6⟩,
⟨2011,0x65dc49609e04e01c4092019,23,0x3978111000017a00adc02a82b50fb6165816083170ba234d86d817c73260649cc8f1919322c3168c8593b8⟩,
⟨6501,0xd3781c40b00550280124010007,12,0x1cbc08885e802b7056a5f1cc981927323c6464c8b0c5a⟩,
⟨6510,0x19a07d827813809b,3,0x4e309d213b6⟩,
⟨6511,0x66ec1900a803880e806e00a,2,0xca7891c⟩,
⟨6512,0xd6486601b40b70500264110060,2,0x4258e00⟩,
⟨6513,0x66ec4961e00cc03e819009904881c40a203a,25,0xf501458388070313b3276465c08be996f2ac227086188d2027160c5c2e88edc323c307c93d0e2d1c6a6464c8b190b⟩,
⟨6514,0xcdd892c19009e04e02640e205a01d0040010004,50,0x56c8b51159a3d14b05970c1ea03878b4b96b61c0c4b08672022004440ac06218bda0c103658cb2997132dc49e8c2a98c2309a10047ac0f5600000040007938b062e17446a90d362f8e64c0c93991e18b4307c7168e3532326458c8591d6⟩,
⟨6515,0xcdd84041f20e103881a00a003a,13,0x90512283d305a8970d2c165c307a81927323c6464c8b190b⟩,
⟨6516,0x66ec496198079036819009e04e026412207102d00e8010005,38,0x54f157c29763d8ccb981aa26b4310c02a997132dc6154c7218c21eb63d607ab10042716643077617c73260649cc8f0c5a183e49e871696b61aa434d87001919322c642c71a91d6⟩,
⟨6517,0x19bb12588c03f01c007903681900bb05002640e205a02800e8010005,26,0x54f157c282c52eccb981aa26b4310c02a990c1dd85f1cc981927323c316860f8e2d2d6c354869b0e0032326458c858e35⟩,
⟨6516,0x337624b079036819009e04e026412207102d00e8010005,39,0x7cc865196f22043f7cab089c219c830c4614997520b03f089c6196e311863a07ab185330a46144c28184d32e85ad89c583170ba2354869b0c1f002649e87168e3532326458c8591d6⟩,
⟨6517,0x364624b0f003841b60a004c81c40a2049,13,0xf50145827087100e061862348076e0e3527644ecc9db138b⟩,
⟨6518,0x1ac7cdd892c3c00db064028013207102d00e8010005,18,0x70399731b2c017002a997527165f1cc981927323c316860f8e2d1c6a6464c8b190b⟩,
⟨92,0x358f9bb0f0836c19009904881c40b405001d0028010005,28,0x32de3b784dd91a924ee65cc61a0d9600b80154776174a321834d8be39930324e647862d0c1f24f438b471a9919322c642cc6391d6⟩,
⟨92,0x1ac7cdd892c19009e04e026412207102d00e8010005,32,0x29b24a6c94c996f1f0627086720c31185201707e10f5b3090631ccbb0aa1276c1848cba127a27160c5c2e8974a3218307c7168e3532326458c8591d6⟩,
⟨6516,0x6b1f37624b06d832016e0a004c821c0e205a01d00dc010005,29,0xb5113d636583fe0ede234c41cc83e98c732ec3bb0ba5190c303464c0c93991e3232645862d0c1f321618489c5886e32de0c5c2e891d6⟩,
⟨6518,0xd9181e40e206802a8124082037,5,0x9eb18686068c981927⟩,
⟨6516,0x358f9bb125836c190099048021c0e205a02880e8010005,36,0x32d43b7878c19760d5227244980b5126964d343aa197432de55844e10c31276c4ecc9d9138b062e1744776174a321834d8c93991e18b4307c7168e3532326458c858d20⟩,
⟨6519,0x36460f206f03601ae0c605b82a414c09904b02200f0072,5,0x1305228055f876f0f18⟩,
⟨6520,0x1a6f03c81c40aa05102480dc010005,17,0x18b1a3a65504e50a02143030d06a80f211db86068c981927323c6464c8b018f⟩,
⟨6519,0x337624b079036819009904381c40aa05101d00dc010005,28,0x32ee4328ab08c3127486528cbc0fc832de4e2c18b85d11dd8647870010582d2e38b471a91022d6c3548c8c8ce41852307cc8b190b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨6516,0x358f9bb125832013c09c04c821c0e205a02880e8010005,40,0x1af43b546218f181e9855f8abf8efe262c6154cb70c3113762708cbb91022d2e416070016b632e83390614938b2e9464306a90d36303464c0c93991e18b4307c7168e3532326458c85805c⟩,
⟨6519,0x2000f907a03781b00d706302dc132096,4,0x26286390abf1357⟩,
⟨6520,0x66ec49610007c83d81e40db06c032013209004381c406c005,26,0xa6890a102d224c05a8934b132a61d8c2918e92b525e7cc9819271c5a38d49ad01aa183e3bb0c8f1919322c642cc8609bb⟩,
⟨6520,0x19bb12584001f20f206f03601a80c804c824010e071028011c06c005,41,0xd0319783b687a293b11c4e59f4650967b19c833985f48e801cf23d30ac3158932f04ed89d916b632ee4e2cc069930324e31687168e3517f806a860f8eec323c6464c8b190b3218270882b89bb⟩,
⟨6520,0xcdd892c2000f907903601a80c804c824010e071028011c06c005,24,0x267e266c4ca9858310463a4abf13572d6c4ecccbc09bb271638b471a935a0354307c776191e32326458c85990c⟩,
⟨92,0xd63e6ec4960c804f027013207102d00e8020008,57,0x115623685150a7613a532d64ec8932194b26963e78c78910b30f861d8c7298e431d25690a688fc832de65e0cb981aa26b4310c6cb02b000aa65d07ae040100b8063ccb9138b062e174476e0eec2e9464306a90d362f8e64c0c93991e18b4307c7168e3532326458c8591d6⟩,
⟨6514,0x337624b07c83c81b00a904c822010e0710280124074005,36,0x22ac46d0a2a14ec274a65ac9d91264329649e89a58f9e31e2442cc3e187631ca6390c7495a429a265cc0d5138b1db86430776191e18b438b471a9919322c642c9aa91d6⟩,
⟨6516,0x66ec4960f206c02a413208804381c40b405002480e806e005,52,0x26325b4482c11aa2d6c57609da94062bbe4d2c77f0ea717f82d447a28a680316394c7a60dc81ea02f04cbb0a141394280850b0d50034228746218f1832e44e2c76e190c1dd83548be3981a3260649cc8f0c5a1c5a38d40c78d3632326458c8591d6⟩,
⟨6521,0xd6487f01f40f807a02f00e206802d012406e005,14,0xaec8f451b903d4050a01a1143a310c78c0edc303464c0c93991e⟩,
⟨6516,0x19bb12583c81b00a904f027013208803881680a004901d00dc020005,29,0xe07297665cccbc92fc260065b889b127a30aa63c0c61184d08023d6c7ac0f561eb865d09c5991e18b438b471a9919322c642c9aa91d6⟩,
⟨6521,0x92c4620e806c02a413c09c04c81c40a2049,8,0x18625584cb710a31eb661609c591d6⟩,
⟨6521,0x66ec4960f9079036015209e04e02640e205102480e806e005,21,0x91411a02d44b86960b2e185690c74997929a206a8c860eec324e64787168e3532326458c859355⟩,
⟨729,0x66ec4960f206c0278138099038816809203a01b8040012005,26,0xc58e531a3a28086a80a1d1e3065e416c9974031e3b707760d36303464c0c93991e32326458c8582dd0fee0b0818b85d1⟩,
⟨6516,0x1ac907c01c80d005a028012408c037,13,0xbd01ca62f045010d5018863c6069b17c7303464c0c93991e⟩,
⟨729,0x337624b079036019009e04e02640e205a01d00dc020009,38,0xad214d132e665d0cb8930032dc44d893d185531c86308c26820708023d607ab00000020003c16c938b1dd8647862d0e2d1c6a6464c8b02dd26aa1fdc1610c1f32160c5c2e891d6⟩,
⟨729,0x19bb12583c819009e04e02640e205a01d00dc020009,47,0x3c0c58f561d4e62209da8bd0280a2cc8aef8e5310002d447a28a021aa02a845ce8ed41ea03c60309134d14584de09b90d9605b24e2c76e0eec1a6c6068c981927323c38b471a9919322c1fdc1610c1f32160c5c2e891d6⟩,
⟨2048,0x6d4353a26612583c81820b7054827813809903881a00b00550248040012004,40,0x192e5c8064f8e6417982f405f212c717824580cb7197532e049fcc2a98c2314461c4c26820708023d6c7ac0f5600000040007938b062e1744be39930324e647816e934b1c5a38d4c8c91d6⟩,
⟨6513,0x359224b06082dc15209e04e026411008603c81c40d00580248110020005,26,0x5fd8d7a1cbc3b500d40f4517825014cba997024fe6308c44184d08023d587ae17c7303464c0c93991e269638b471a91d6⟩,
⟨6516,0x337624b10e030416e099044021c0c0028,13,0x6120ff865c0838984d0ba24e2c3fb934b1c5a6464c8b190b⟩,
⟨6521,0x36c17806082dc1600a9050026410e0790340160080036,14,0x6bd0efe1ea026a859d12fa31144104839106920d84d5482b90ca⟩,
⟨2048,0x19bb12583e01e409e04e02640e205a02480d8020009,39,0x26a49d013a20ff865e4c3e99742194415ccb8818f10004d2c5a88b5d1aa0310c78c138b321834d8c0d1930324e647862d0e2d1c6a6464c8b190b05ba4d543fb82c2062e17444e109bb⟩,
⟨6513,0xcdd89984960f907902dc15209e04e02641100870388124074005,12,0x32dc615461890a232e44e2c76d94d1323c6464c8b190b⟩,
⟨6514,0x66ec4960f907902dc15209e04e02641100860388124074010,20,0x32ea65cccb8127a293e6308c2684011eb63d587ae191e18b438b471a9919322c3b6cc8591d6⟩,
⟨92,0x32ee24b04f02700e2010,28,0x32e2003ccb908001376270816c87f705840b7402e05480fb6307c2b7974a3218642c55e0db027700c5c2e8991832286438c839906⟩,
⟨729,0xcdde5dc4960c005401c40d0008,12,0x53820b04a90b512f3e64c0c93991e32326458c8587f7⟩,
⟨2011,0xcdde5dc4960a804c01c40b601c,6,0x28a19640bda17ec2e8938b⟩,
⟨2048,0x6b241c007d03881600aa049,12,0xc82003c37099481b8038ccbfb1930324e64786160e2d⟩,
⟨6513,0x1600a4038010006803081600aa0500248028012004,7,0x2f6c5e086e1040e1904000000f⟩,
⟨6514,0x12584001820b705802a414c0a004e8258110036,15,0x45544d0987330fe622459c140c27ba18389c585d129322f009e691d6⟩,
⟨6516,0x32ee24b0b00380130080030816c0a001c,5,0x5140aaa17b42e8938b⟩,
⟨6522,0x69bc0e205a028012403200a,13,0x32ca01542cb02c118b45f1cc981927323c34d8c8c9916⟩,
⟨6523,0xd3781c40b40580280124014008,11,0xcb2805518b45f1cc981927323c34d8c8c9916⟩,
⟨6524,0x4cc24b03d01c40a2049,4,0x190233986138c29⟩,
⟨6525,0x6d3b645ac70a401a00b40580280124014008,10,0x5e80d2a1cbe0884111000000ac0adc15a191b⟩,
⟨6526,0x364610107083040f407903b81d00e203c,11,0x394c7428e6c1e982b507a2960d2c183d40c938ee6⟩,
⟨6527,0x4600aa04901c006402c005,2,0x2cb00e5⟩,
⟨6528,0x3645ac703c81680b2019,3,0x34a82d005a3⟩,
⟨6529,0x1b22d63892c1b409802d01640a8019,7,0x365c6b885a21a8234a8c8d0d9f⟩,
⟨6530,0x8743e010007883bc1da0e8073834019a0ba,3,0x55248e811d6⟩,
⟨6531,0x24b0e004001b40d806082c0140099,5,0x1953167850309ac8bc0⟩,
⟨6532,0xe605702a014e086,4,0x30d83da47ab91d6⟩,
⟨6533,0x6f5c0e2068032815409a005,2,0xd78d4e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨3242,0x5c010007103701a009a030,3,0x32a84858902⟩,
⟨6534,0x1ac711284001fa0f90708324182078,8,0x2e225990ac78f0f2c0856c4b2f18e6⟩,
⟨6535,0x358e2250fe04001c20da06b035013a07c,4,0x324e3d04b5a96b1⟩,
⟨6536,0x8941fe0f1074039c18c0b7,6,0xa3595872e5643387ac11d6⟩,
⟨6537,0x34dd9d112584a0150098034016c082005,8,0x216246029d85fb0ba24e2cc8587f9⟩,
⟨6538,0xd916b1c4960da05402600b4054,2,0x69a8d9f⟩,
⟨6539,0xdebe9bb3a20c00540260100020,23,0x9e4160079a0a2a1ad033208751230224c31e87780bde1b38bcf97b632160c842e8938b2bf420b05a907f9⟩,
⟨6540,0x375610007883681b00c905d02c014009b04c824410e07c,13,0x16262e4a5b147a1908c32a640f0c7a98931ef83fe895d8fc2⟩,
⟨6540,0x6eaf4da10007f83c41b40ba0580280136099048821c0f807903001680b2054,18,0xb618e1d1a5e3dec6f492c6187e30dc60f198c323064507e10da01b2c646469b0f45⟩,
⟨6540,0xdd5e9b41b40ba0580280136099048821c10207902d01640a8041,27,0x3dec70e92ba2d8630786a08c401b3e2e20767198c1e983d14c8d191b323064507a80f21174c2e9c5ce8b961f843658c8c8d36⟩,
⟨4100,0x3755ac7d37092c1740b0050026412208704081e408203b,24,0x27ae2af4b5c0f8d2008613c70e8f7c1ef64b1855a0e2c1b3e2eb8c938f501e422e587e105fb0ba24e2c560990b⟩,
⟨6541,0x1af4d6384001fe0fd07083681b00d005d02c014009b04c824410e060,6,0xb6196b81c3a37a47bd8fc2⟩,
⟨6541,0xd9169bb3a224b0a404001fe0fd07c02e81600a004c824410e0700300160076029,25,0x5605843b2860f0e9c258c4ae8690198d32322ad07160d9f323c0c84c8c1914321c21b800785fb0ba24e2c560990b⟩,
⟨6542,0xdebec8f4db9ba12583c41a209103c81800b003c01d80e0048005,16,0x32212d40990d5001c432786998e2d156a4b040dd92c6323064502fb85d1⟩,
⟨6543,0xdeb81e40aa03b01c0090036005,3,0x12346a800e2⟩,
⟨6544,0x66016e0a004c8250110087,3,0x44d082b9356⟩,
⟨6545,0xd91e9bb3a224b0cc05e026c0e0050026411008703c81800b005401f00ec070029,21,0xe6014be207c50789bc33204bd46a08d333258216c7718ddb1c522ad4c859918322864382fb85d1⟩,
⟨6540,0xd37674449619806a82c0140099048821c1020790380104076029,37,0xe1d1ef65b0c9b5998e33223b38cc6981a2f8e5eb0cc60f4c1e8a64c08020b96174e2e987a81918322864384160ac015442b04c8585fa0bf64e2c2e88135001e3f086a91091⟩,
⟨6541,0x34dc24b0f006602000e106a8340140099044021c0c003b,5,0x13d7157a38747c6936b⟩,
⟨6542,0x1a6d07883801b40d506802c0140099048821c1000790300168082037,12,0x1ff440f06028c1e1a422788c8c19142d8a646469b0d52⟩,
⟨1255,0xdbee9bb4da24b0cc04d81e20d5058028013209104382000f206002080ec070037,25,0x4e70a265c2c89f198d26d66638c8c19140bf417ecb6290911ef63c8c30005d12ac2664097a938b15803f08560990b⟩,
⟨1255,0x3647a6ed36892c3300d5058028013209104382000f207002080ec070037,26,0x81e0ffa26c430784f184e72f583c8cc980ece324e6498560990b0c005b14c8c8d361aa417ec9c585d12ac2664097a8fc2⟩,
⟨4100,0xd37674449619807883601aa0a804c8184082031,56,0x2008279c78b981832605f14be38050193c4a18c2d184418740b088920c1e1d382af47f0103c1f1a44f8ca98ffa0642646cc8c1914321c003cb6299191a6c35482fd909113783df079186000ba25584cc812f515800fc8222895b27163f0840c87f912722b04c858918⟩,
⟨6541,0x69bb3a224b0cc03541600a004c824410e07903801a00c20580248104076029,34,0x15881900a1c3934271081f2f885e98c0b9814141e28446950a7b13c66630c8c1914321c20b02fb85fa0bf64e2c2e8800f1aa442444de199025ea3f081610321⟩,
⟨6541,0x69bb3a224b0cc03641aa0a804c8184082031,43,0x33986140c8100a20140be399301a543c5c78c198d0584307874e13621b2c0c84c8d9918322864384ad88170c00003cc8c8d361aa417ec9c585d121225584cc812f51f84206449c83f21230642c22287f9⟩,
⟨4100,0x34dd9d112586601aa0a804c8184082031,24,0xe8c2e204300ebb20086634724991a32366460c8a190e102e2b042fd938b0ba2424449c83f21230642c22287f9⟩,
⟨6541,0x34dd9d112586601aa0b004c824410e079038018008203b01600a402c010,32,0xd1e0f1cbd817912f4c5ea82710a0f1a54139ccc61918322864384160aa2178017dc2f505fa0bc417ec9c585d10b7a35484de199025ea3f081f9190b⟩,
⟨6541,0x1a6ece8892c3300d806a82c013209104381c00c004101d80b0052010,42,0x5080f4c09c45c2cbd60e1d1ef664c07918d2a27ae3c5c75d8f181bc0663455e85131f1a44f8c8d9918322864384160ac0158217dc30005fa0bf64e2c2e88d52212255844de199025ea3f081f9190b⟩,
⟨1255,0x1a6ece8892c3300d50540264082031,26,0xcc604e71bc02ad09b5998d200826f0cc8109132306450c87082c12b6205c40203f21230642c2228fc210321fe449c92f5⟩,
⟨4100,0xd91e9bb3a224b06a83441400880308104062029,45,0xcf113f83d3077f17431ea03e2484816c626d85ccc78c052b13c6046060f0ce313844aec9618f23322864385e0093c2d845b1440c8600001e24e4c8c8d360bf6246043705d12716354876708172ef260b8c981927⟩,
⟨4100,0x6c8f4dd9d112583541400880308104062029,40,0x309040907dc96660b4816946cb003c05801d0829704e73132613c7be100432160c84c8c1914321c256c5e0093c2d845b1441608190bf624602e8938b001e24e44370ece102e5de4c981927⟩,
⟨4100,0x3647a6ece8892c1aa0a00308104062029,22,0x8c052e183c3f087e210042ef264c0c93990b321c20640078939323234d82fd891810dc17449c58d52⟩,
⟨6540,0x353614806882440b005702480a4010005,4,0x1078016c02d1918⟩,
⟨6540,0xd916b2353624b06882440f407003081680ae04901c00a4014005,23,0x13ac5f40ced19c614103d692c31e4609ec765979e107264c0be317c22f825f1ccc60c3c058404d47771918⟩,
⟨6541,0x1babd6388c01e00d506482e014009904381e80e4069030815c07c029,14,0x7a60ae82eaa3bf8ac70f502d8c424042e0e9e2d845b14c171930⟩,
⟨1255,0x1a6ece8892c1aa0a00308104062029,57,0xf4c15d05d5477f158e1ea05b188470f15170c6634c17181a26ac64c0ab08ecd1d983b2879112bb18323078cc60f7c30a4613c2738fc21a543bb8cc510040642646cc8c1914321c256c49e16c22d8a20b040b88190c0017e80078939323234d82fd891810dc17449c58d52⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1255,0xd3767444960d50308104062029,53,0x17161ce640dc69b85a40b4a365877e0b971ea0652401e048d33165ed8bbc8d24326012a8767192701bc0b00cc50d6e0a580fc83aa04e7026a003c2fd8aa21272246040c8817088a20b0437190b06426460c8a190e12b617449c58bc01aa45af8b6116c5⟩,
⟨4100,0x6eac4fc26612583300fc07c,3,0x59f07a28f4c⟩,
⟨6540,0x33210007f83c41c00d106703041700b70500274128090,20,0x2da44f94af515e8271e4e9092b154423a64950ab7940b279a613cc5e98f6309a6230c2891d6⟩,
⟨6541,0x6eab643ac707c0380102041,4,0x172c38b078b9927⟩,
⟨6542,0x1a9b08e03300c204101e0074022005,3,0x32780528126⟩,
⟨6545,0xd9184001e40d805b82a414c09904b02200f0072,4,0x293e450078c0ede⟩,
⟨6546,0x6b1f3440980280104078038018008003a011,23,0x181c363818606640274c9397752f0264c0bb417672ed808c415e854e09000c7c06f807900206414c8311d6⟩,
⟨6547,0x7701c00dd06a033013809b,2,0x9de13b2⟩,
⟨6548,0x6eaf59024b0cc03f81f80d806602d8132088038813c060020,14,0x34b89c1162e6438c8a0c9e11e033d476d0f4c1e8a5ed8c069930⟩,
⟨6548,0xd91892c2000fc07d03d01e00ee07283801bc0d80660324152099048021c0f004f,33,0x125d28344e68af4199425e644d482d98f60ea845584ad98e42216428cc3518761c5a458cad2158d1f5638d478c0ece324e4d548c39725289852b09c591d6⟩,
⟨6549,0xd0038017e0b10508270136090,3,0x4974a0d139a⟩,
⟨6550,0xd9103c01c00c005482640e2048,8,0xa5e2d485ac8e350b7a6458c8c991e⟩,
⟨6551,0x1b220cc03c01c00d804c82200c0048,5,0x191432302c5c7160b59⟩,
⟨6550,0xd9103f81f80f0070030016c0a904e026412006102400c0040005,15,0x1a704de19071c720708bdb17861e983d14c980ebd332c6458c8c991e⟩,
⟨6548,0x92c2000fa07c83941c00d80688324152099,78,0x36d8d41323033c471c97f61b3e64507a60f45326036c43090b171d7a4d188e08bc01c6a6658ccb990b322c6464c8f15e833286654aed165025e64bf0b5716a62d24339889a962c2c62587482d916d25261d50ab09173001e4558c4d18f62216428c8520f5b30d461d8c29095b31cc639cc7218e922c65c98a5e94be1e4231ac9aa91871a405c7cb92944c295817449c591d6⟩,
⟨6549,0x3640090,8,0x320e6438c83191408066460240991b⟩,
⟨6550,0x1bd7cdd092c12007d02f81600aa0450100064028010,12,0xbae0930091006b0020100c20105d127165de4c8411d6⟩,
⟨6551,0x69b049611804c02400b0038,6,0x20199060190641c009190e⟩,
⟨6552,0x1ac7d2166ec1f20e806d03341820610288124080021,18,0x38199452a8233907568ec7185030b0776174a32186494c8f1919322c642c79095b1⟩,
⟨6552,0x34859bb07c83a01b40c80308144080021,7,0x666068c0c1f32306454c858b51⟩,
⟨6553,0x34859bb07c83681740a90308144080021,16,0x21c45974ccc07fc1dbc21b87908eec323c5d2cc8c9916321619046900b51⟩,
⟨5441,0xcdde5dc4960f906d02600c205101d008403c01c,31,0x5658ac995fc2cb863a4ccc07032a823abc7568ec732c86664ad88b510ad42a8428a0e760ba24e2c7908eec32306454ba59925323c6464c8b190b⟩,
⟨5441,0x19bb12583e41b40c906082e80c205101d008403c01c,21,0x18991f6c3df095683fe08065504b35965d20bc6478ba59919322c642c69007540c8210dc9c591d6⟩,
⟨5441,0xcdd83e41b40c105d01840a204001d008403c01c,13,0xeba1858666060f954115423c84c8b991e32326458c858b56⟩,
⟨6552,0x69bc1b40c806082e01220780308144080021,19,0x651438192b119c83abc7568ec7185030b068c0c1f1dd86460c8a974b324a6478c8c9916⟩,
⟨3497,0xcdd83e418206102d8144080021,40,0x31d036a4cb2189b3130625c8cd051e1f6c3ee484583fe2cd65974ccc04030cc439d8308060e2a8217b42fd864b271617445ab0f21323c5d2cc8c9916321636d0ad88d200ea8190421b91d6⟩,
⟨5441,0x66ec4940f907003681a00c9060828010e07000f0070030010,38,0xa9d940a271e4f3490f93f60a3a19881ff03ce1f823f1c7db189a30c8639cac095802b3a3ab47638f211dd86460c8a99252ac25c20845965d2cd66478ad8974b32326458c8591d6⟩,
⟨6552,0xf907403601aa0d0066832413a087,2,0x85916c6⟩,
⟨6552,0xd64e5dc4940f907003681a00cf06683241400980438078038018,20,0x30c8489898c93f92afc5ad8ccc0fe220b24fd8331051d0a9a5584b84165d2cd66478ba590ff⟩,
⟨5441,0x66ec4940f907003681920c1050021c0c205100f0070030010,25,0x18e82b3e552cc4d9898312e408881d84033330327c6720ca919d45504845966b2cba6478ba59919322c642cad88d20⟩,
⟨3497,0x66ec1f20c1030816c0a2021,48,0x28b846bc519948b0eac651486b149419c83ab47638ede185030b068c0169183e5504ab089c22e1018d8333856a0df02f000078da9086e1ca032087541e4264307761918322a5d2cc92979f3260649cc8f1919322c642c6da11d6⟩,
⟨5441,0x66ec4ce10007c83c41d00cf06682c010e049,17,0x169c28d2440c86717162b0a2820c6c19452a4e6478ba59919322c642c4e11561⟩,
⟨6552,0x66ec1e20c806082c4082005,10,0xb4949412b65e7cc981927323c6464c8b190b⟩,
⟨6553,0xcdd84001f20f1074036819e0cd064030410e041,15,0x5b6cb00970831b05504a93999817806478ba59919322c307cc85800f⟩,
⟨6554,0x337627e08003e41e20e806783341900c104381840b604c,15,0x653ca4a095b2a822708640060c1c9217445ab1999064036d060f990b⟩,
⟨6554,0x66ec1f20c806081840b6051,40,0x7a20bbc9ac0869121c1fdc958949412b665147ad8f5c333433906730eaf1d5a3b1c6130c2808d830b068c0c1f1e420c807761918322a5d2cc929930324e6478c8c9916321636d06d491d6⟩,
⟨6555,0x69bc1f20da064830410c070,21,0x16b62b2c57f07568ec71e423bb0c8c1915324a56c4b2e966b323c5d2cc8c99161eb663907ab11d6⟩,
⟨6556,0x66ec1f20c104301840b6051,33,0xdc91b5636907a60efe2c24568cad017261cba39906d40d1033363d14b0218e41eac6430c171930324e56c4b2e8db42cd66668c8f174b32326458c8591d6⟩,
⟨6557,0x1a6f08083e418208003881840b6020,20,0x1b9236ac6d20a221cba27087a60da81e8a1bb4b0916112c165fd8c171930324e6478c8c9916⟩,
⟨6558,0x2000f907403941b00d00668324170087,5,0x189a31ce43f4ad0161f⟩,
⟨6559,0x99c2fc08003f81e80dc05e,3,0x2bfc6e58af1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨6560,0x66ec1f20c103881840b6051,59,0x247014c0ab31384667c3768eac1e985a5c6e7946920aa4c60b6a08592d6c1fdcb0f0fcb1f8e3f3016e90fd1f626268c7418e731c858106d40e642e2c6678cce90ff193e33906548cea1a206430bcf97f6305c64c0c9395b11a4036a4b2e8db42cd66668c8f174b32326458c85999c⟩,
⟨6561,0xd9184001fa0fa07c83c41d00d80680324182087,15,0x43f4b13989a311e576cb0498e731ca3c3878616042ea6577c79095b1⟩,
⟨6562,0x33760f9068032418208704001ec0e005b,48,0x171e39a073507a9050a09e44160135122e1fdc7e602dd1f6c6268c7395a61e982ac86d58f4533423ce05ab05d11b461830bcf98273260649cad88c6b2cba36d0b35800f1d8e6460c8a8ead1e426494c8f0eec2e966464c8b190b⟩,
⟨6563,0xd3781f40f4078038018409004101800a4048008,15,0x1ea47388279050a2e304160eec2f3e609cc981927323c3700c8c9916⟩,
⟨6564,0xcdd87c03801a007403401820b804c024010007d03d01e00e006102400a4048008,29,0x12590c1c1840a0b0e49271617445ab19a32a76256ca988ea71b703700c139930324e3b1cc8c19151d5a6494c8f0eec2e966464c8b190b⟩,
⟨6565,0xcdd88a43f40fd07d83c41d00da068030417407a,7,0x54d0793953b2e966464c8b190b⟩,
⟨6565,0x19bb0fc83e41b40d0064830410e08003d01c00c2020,58,0x44988740d4009f04ee09bb101e20b048b8b561e984e2cae495552b884e9056019a533423d14cd201350fee3f307e202dd1f6c304cc4d160131d461a8c7398e431d26430bcf97b63260649c635800f1d8e6460c8a959d1d5a3c84c928eec2b6259acc8f174b2cba6464c8b190b⟩,
⟨5628,0xd6487e02000f907883681920c1,11,0x5ad8b6a17162bf85b68ad015b12cba59acc8f174b⟩,
⟨6566,0xcdd87f03e010007c83dc1e20e807383801b40d00628304102061,21,0x138b27463d14a9d97082c5c5b1871c95322ac25ad87a6172c2b0c5b50b971927323c6464c8b190b⟩,
⟨6566,0x19bb08003e41e20e406d032418208704081e80c2051,41,0x13a42a764e2ccd08b4d16ac3d146400b981c72328c7a60ce42d245c78b4e1469334c5c58c9398e62c026390c7898e521fa3f347e58fb63134639cafe0d202cd66478ba5965d32326458c858d16⟩,
⟨6567,0x19bb0f807383941b608003c41d00e506d032418c0c506082e011c0870308144052008,32,0x2716266c4dd8b562da420844160cd805083390a9d895b19465ad8a98966f193e3974b1116312c3e39ccbcf9930324e6478c8c99163216348009a800f⟩,
⟨6566,0x66ec1f20da064830410e07a03801840a2020,35,0x6698cd299a70fee3f307e08fcd05ba3ed887e989a31ce3480b00965d31506274c72188231d257f07568f211dd83b1cc8c1915324a59acc8f174b32326458c8595b1⟩,
⟨3497,0x33760f906081840b6051,30,0x7a299a1172e3ce05ab05d133441830cd30ead1d8e6680cce166b2cba66686d48d201e423bb0c8c19152e966494c93991e32326458c858db4⟩,
⟨6554,0x19bb07c83401920c103d81c00c205b,25,0xf45172e6684cd119271d8e6460c8a8ead324a3abcba5991e1dd83c845ab0f380ba21830b2e9919322c666c6da190b⟩,
⟨6556,0x359221d0fe04001f40f907883241820b704382040c2041,12,0x21f45c58b8f15db2bbe3d307a28b98172e5d2cc93991e⟩,
⟨6554,0xcdd83e41920c103d81c00c205b,62,0x9c1938f2aa654ec3ab93f6279a198828e870508064224333856a08661d50373199c2ac20498b840c9f2ca64aecb27199a31e26394c7218e9001e5674c9f15fc33365974bc317f63260649c6da15b11b523b1cc8c19151d5a6494757974b323c6464c8b0eec32163c846d18da616ac3ce02e8860c⟩,
⟨6555,0x66ec3f20f906082a010007b03801840b6005,41,0x16fc2bb6577cb5d95ff1e983d143730ab315641be048b81692f3e5fd8c9819271b523b1cc8c19151d5a3c84c92991e1dd85d2cc8c99163216368c6d30b561e701744306199a31ec6390c7898e5⟩,
⟨6556,0x6a743f810007e83e81e80f106c02f017007802e0140094044,10,0x7538bc3193e577078617d43260649cc8f1919⟩,
⟨6555,0x33761f907c830410e08003d81c00c205b,54,0xb8f0f4c2a5236ac5c58f4533385b6c0c817081cc85584a2e10df291643808d7999b31b663c4c3b18e731ca6390c74990c324e36d0ad88da91d5a3abc7760f211b4631d079c0c1f3330003cccd0ec732306454ba59925323c6464c8b190b16ac174430611d6⟩,
⟨6556,0x1ac90fc04001f20e806c03040f605b,8,0x1b563d307a295a62c08649cc8f15b1⟩,
⟨6555,0x19bb07c830410e08003d81c00c205b,22,0x68096dc1b2c6670ccd97f63260649c6da0da91d5a6494757974b323c6464c8b0eec32163c846d18da6⟩,
⟨6554,0xcdd83e418208703d81c00c205b,51,0x2f0c64f81902d063a9c73215dc2bb654d4c7918da21ca5d4caef81691e983d1449c0b98172e666cccc000f3218645cbcf97d43260649c6d48ec73230645475699251d5e5d2cc8f1919322c3bb07908da318e82d5879c05d10c18307cccd190b⟩,
⟨6554,0x66ec1f20c103d81c00c205b,26,0x37016dc1b2c6670c7207331eac66686d30da32fec64c0c938db41b523ab4c928eaf2e966478c8c99161dd8642c79091d6⟩,
⟨6555,0x353a1fe08003e41e20e006081840be05b,11,0x55bc6d295612e103d302e88da40c14649cc8f1919⟩,
⟨6560,0xd6384001f20e806d0360170086,9,0xf0d2d8c5658ad20f211eb663907ab11d6⟩,
⟨6562,0xd3783e418208603801840b6050,35,0x5a3c64f96081e8a32c06e406e20dc0666cb6e0d96334063e0c7807331eb03d58bfb1930324e36d0ad88ec73230645475699251d5e5d2cc8f1919322c3bb079091d6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨6566,0x19bb07c836418207003081740b6058,46,0xac218f029164364b0381692ac26660ba995df2d1e24f8b840b561e8a327c2e88da2196018246e4190c2f3e5fd8c9819272b623b1cc8c19151d5a6494757974b323c3bb0790800f334436a4b6e165d1b686464c8b190b⟩,
⟨6567,0xfe84001e20c105e02e0140040,5,0x1416311a2cfcc7a8b56⟩,
⟨6568,0x19bb11884001e20da06082e0080021,6,0xa9d94160e0662343aa0b56⟩,
⟨6569,0x1a9d11804001fa0f907883a01b40d906082800b80500250124080005,19,0x2f0c0c70c9f1d4e57f42ed96b42b2e669cba995df2e965f50c981927323c6464ad898e9⟩,
⟨6570,0x1a6f06601f40b80580280128092005,15,0x39741598cbb00bc2f0c1ac018e193e5f1cbea1930324e6478c8c9916⟩,
⟨6571,0x35921f008003fc1e20e806d03341820b8054828010e040,8,0x21be5c78c39952916785250c8f174b⟩,
⟨6569,0x19bb10e83e41b20c103801840b6058,53,0x17262b1039904dd8190104205700aa07f7335666a87a60e391e8a66a4c7498dd335018142e88b560e081d5068086e0333663d8c8617f63260649cad88ec73230645475699251d5e5d2cc8f0eec1e42003ccd10da92db8307cb2e8db432326458c8599a6⟩,
⟨6570,0x33761c008003c41c00c105c01f40c205c02d81600a0040,26,0x44408a229e2644459f140c154254eca0b0f4c0ea838e437005fb0c0c18289c585d116ac5fd8c981927323c6464c8b190b⟩,
⟨6553,0x33760f906c833418207d03801840b6058,31,0x33bc6720d0133322e5ccd517f63260649cad88ec73230645475699251d5e5d2cc8f0eec1e4266886d496dc2cba36d0c8c991632166698c4419a9⟩,
⟨6553,0x19bb07c836419a0c103801840b6058,25,0x16b62b2e57f4ba98f453332649c6da15b11d8e6460c8a8ead324a3abcba5991e32326458776190b1e426390c7819a9⟩,
⟨6553,0xcdd83e41b20c103801840b6058,52,0xba25c2030295611786561873415ae00ba517016e8e642e2c42f87cf90df29281fdc0ae018e193e6664c7218713352669860f965d2db86430be397d43260649c6da15b11d8e6460c8a8ead324a3abcba5991e323264587760f21001e66886d4990b⟩,
⟨6566,0x66ec3f010007c83c41d00da06c030409a005,19,0x21a40d90e640fee3d14ad00f042c0857f0790990c2e9664c0c93991e32326458c8595b1⟩,
⟨6569,0x19bb07c83301900c103801840b6058,58,0xb4a92352d385c206720ce60ba231b83028bc31cd00174ab08fc11f9a0b74732171629163e7c86f94940fee05700c70c1f32185f1cbea1930324e5670ad88cb0315059bcc4e98e4334c327cccc800f334436a47578ead1e423bb07639918322a5d2cc92991e32326458c858db4⟩,
⟨6571,0x66ec4620f106483041700a9,5,0x14942372642cc8611d6⟩,
⟨6572,0x337621d07c83c41c80cc064821c0d805c02d8140074029,30,0x4dd90fa04f85a705ab087419c81744041805e18dc18141af0bc32f3e5f50c981927026a5c58ba581931cc86478c8c990c001e327cc8b190b⟩,
⟨6573,0x33760f907203301820bb03801840b6058,57,0xd01173036905ab16531e984e2c87e95c92748589caee16082ea63d1465d8ea733583990c8617f63260649c65818e4311e63c4c72989a31ce1fdccd599a931d2669864f9999001e66886d48eaf1d5a3c847760db41d8e6460c8a974b324a6478c8c9916321656c456015c2⟩,
⟨6574,0xd3787201e20e806c033019208702e016c0a0009,17,0xce418dc59401ac0fb600bc01ac16e97d43260649cc8f19191b68003c64f9916⟩,
⟨6575,0xcdd88c42000f106082e00c205c02d81600a0040,14,0x370060a1c921744cd40b562fec64c0c93991e32326458c858db4⟩,
⟨6576,0x1a9d0ff04001f20f107003040c205c02d81600a0041,9,0x7040dc03404ccd97f63260649cc8f1919⟩,
⟨6573,0x19bb07c8330182070030816c0b0021,62,0xcd68f272e3e66849140e791e8a198814219a30e0a199c37c190c2f3e64c0c93999a30c863a809a99ae10581fdccd58c1318d63f107e38fc11f6c594ccd819af31d256c4c7b18e419606268c7399a6193e003c7568ec732306454c9299a91d5e5d2cc8f1919322c3bb079099991b6866886d4990b⟩,
⟨6569,0xcdd83e41980c103801840b6058,46,0xae4953b334254d03530f4c12702be45cc19a5335a594ccd8082c335e1fdccd599a931ec639cc7218e9334c32c064f99271b6856c47639918322a3ab4c928eaf2e966478c8c99161dd83c84ccd000f334436a4c859999⟩,
⟨6565,0x66ec1f20e106d033418208703d01c00c20580280104052020,26,0xaff06a631e224e057c98e5334a57f060f81541058649c7568f211dd8003cb410ec732306454ba59925323c6464c8b190b⟩,
⟨5401,0x33762310d404001f20f107403841b00cd06082a410e07a03081600a0041,27,0x2e306e00e6a1e8a0ad00c815fe183e0b74732151933563e7c86f949432185f1cc139930324e6478c8c9916321656c40079682⟩,
⟨5401,0x33760f907083681b00cd060821c0f407003081600a0041,44,0x33483f1016e8f451f6657f8c4d18f12c02639cc7298e42bf8422c60f870d0ea80550cd2882c026a1fdca8c986a2d045664c938ec732306454007959d2b3856c475699251d5e5d2cc8f1919322c3bb0c858f21⟩,
⟨5401,0xcdd83e4182070030816c0b0041,37,0x15d82d1e5d4caef8f451b443720cd818f131ec6394c7215832ac25c20a8c8bc0324e36d07639918322a3ab4c928eaf2e966478c8c99161dd83c84ccd19a21b52642cccc99a9⟩,
⟨5401,0x66ec1f20c103801840b6058,29,0x160431d23d14cd799aa0c1239242e88b562a325674ccc99271b6856c46d48ec73230645475699251d5e5d2cc8f1919322c3bb0c858f21⟩,
⟨6553,0x19bb125870033410007e83d01e20d80668304170078,15,0x4fc4cb7153b27aa4e90b038f0c2d1e4e2caef8f0e323c6464c8b190b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨6565,0xcdd84001fa0f907883b01d00da06c03040f4040,22,0xaf8153816983c9ca9d93a42bb84e2c5ab15df1e1c5d4cad8991e32326458c858f2131d45804c721604⟩,
⟨6553,0x66ec2000fd07c83c41d00da06081e80b80590280128080005,24,0x1080d085e18ea7334a327cccc985831d25810ba98f212fa864c0c93991e32326458c85959d1b2c56c42e88b56⟩,
⟨6569,0x1a9d06601b00b80590280128036005,9,0x8406842f0c64f97d43260649cc8f1919⟩,
⟨6570,0x66ec43a10007f83e41e20ed060826c0b80590280128036005,20,0x2bd44e909cf953b2e5c54a8b8f17162d065a34a7b19a91d4e6478ba59919322c642c6cb18f6⟩,
⟨6573,0xcdd892c3f21c008003c41d00e006d036019a0c105c02c410e038,19,0x4964855164e0c1c1840a0b0167256254eca4a095b3216003c2e8938b30d463a4c4d18e7⟩,
⟨6573,0x66ec3f210007f83e41e20ec07403801b40d8066830410e05e0280128080038,34,0x18087f7183e2f9473b90d82c9c3ab06721537166054c4a949527335a0c80ba5979f2fb464c0c93991e32326458c85959d2b624e2c5ab18e931ca639cb0098e4⟩,
⟨6575,0x1a6f0f804001fe0f907883b01d00cd05801780a004a,18,0x5f48c1f17ca39dcb270eac19c854dca9895292a4e5d2cbed1930324e6478c8c9916⟩,
⟨6573,0x33761f908003fc1f20f107603a01c00da06c033418208702f0140094040,17,0x99b2b1226ec41087f72a765250cd799ad321656c49c58b56310463a4b0098e4⟩,
⟨6575,0x66ec4960f106082c40a004d0100078038005,17,0x403015c39d83fb92b12a7652504ad976c3260649cc8f1919322c642c2e8938b⟩,
⟨6576,0xcdd84001f20f407883a01b40c104381f40c205e02e01640a004a02000e803c01c,47,0x48208f714f1287447288d80b302a622cf4cd788c710e8399044d0cbb3352327ccd699aa1e9838e43731601335060f0c7398e531c863a4ad2190c2fec64c0c93991e32326458c85800f2b3a3658ad885d1271639245ab11d6⟩,
⟨6553,0x66ec1f20c103801840b6040,55,0x66bc64f9537335a66a87a616011c72639037316da33505b50acb16b62e2c5b18b9319b01e8a66642f685fb0c121814305064b1c924e2c2e88b562fec64c0c938db42b623b1cc8c19151d5a6494757974b323c6464c8b0eec1e42666800799a21b52642c6cb1519⟩,
⟨6570,0x33761c806c03301820b104381e00e006d02e016c0a0041,27,0x1ea47340279050a20b009a99ae18d61fdcccc149412b65e7cc9819271d8e6460c8a99251d5e5d2cc8f1919322c3bb0c85800f⟩,
⟨6573,0x19bb0e406a01e20e806c03301700b004381900b805b028013c08e041,20,0x8a66b84160c1f0fee1ea05fc8be921be3974732190c2f3e64c0c93991e32326458c85800f⟩,
⟨6573,0xcdd83e41980c103801840b601b,65,0x5f10ea82e60a0915c41c8056fc7a6172c2bb8581cba995df2e3c5c585c58e73335a2f9467216961d5854e0a9899aa1d4e66a4302860a2fb464c0c93959c2b622f00ccc8cb031d45804c7218f131ca6268c7399a6193e3658a8c800f334436a47578ead1e423bb07639918322a5d2cc92991e32326458c858db4⟩,
⟨6555,0x353a1fe08003e41e20c1030817c0b6059,2,0xccd8d87⟩,
⟨6575,0x7c02000f107603a019e0b0,3,0x5a58a9c1531⟩,
⟨6576,0x33760c806082dc15007a02080dc034005,19,0x17243d10923122e0a580bd02c202d2307c190179f3260649cc8f1919322c642c4e487f7⟩,
⟨6577,0x10e87c039010007903c41d00d80678324160087,6,0xb18970f21fa548cb2819af⟩,
⟨6578,0x1a6f10e83c41de0ed06781e80b8041,14,0x6dc8baa2e463d30b87969e2d38645cba59927323c6464c8b0ea7⟩,
⟨6576,0xcdd87e43e010007c83c41d00d8067830416008703d017008201a,21,0x19b0291655844e117082d2a54c8cd919b1335e6430c8f174b32326458c85800f17806390c4d18e7⟩,
⟨6566,0x66ec1f20cc06081c00c205b,54,0x3d48e7304f20a14cd6082c026a66b86358ac00fee66a8ccc153b2928256ccd80ce418dc1738ccd99ad31345804c7b18e731c866986580c9f2f3e64c0c938db41d8e6460c8a8ead324a3abcba5991e323264587760f213334003ccd10da932163658a8c9999⟩,
⟨5461,0xcdd83e41b40d8066830416208703d01c00c2041,53,0x10b92ac255549839708334257f8b6a0f452d6c668cb0f0fcb1f8e0b7488090fd1f645c58c4d18f131046678c7398e531c863a409a964e2bf831ac3fb99982a7652504ad99272b623b1cc8c19151d5a6494757974b323c6464c8b0eec32163c840078bc0⟩,
⟨6563,0x33761f00e407003400da06c03341920c105c02c010e07a03c01c00c2029,30,0xcd20e391e8a3d30b478fc405ba5c7885515311f645488b270c6b324e54a47578ead1dd83b1cc8c19152e966494c8f1919322c642c09a800f⟩,
⟨2568,0xcdd87e41f20c105401c00c205b,58,0xb841682138454c450411d52e3c3d305558ac01270245c0b48c1f33461fdcbcf982e3260649c007959d2b622f00c73186a31d26268c73999b31ec3ab0a94960131c83abcaaa99991b2c5464cd10da9333436d07568f211dd83b1cc8c19152e966494c8f1919322c642ccd311d6⟩,
⟨2568,0x66ec3f20f906081c00c205b,43,0x2bc45cc09dc1e9826ecb8f148b21be2820756152933365804c7b18e4321860b8c9819271d8e6460c8a959c2b623ab4c928eaf2e966478c8c99161dd83c84aaa99a633323658a8c99a21b52642cccd0db4⟩,
⟨2568,0x33760f906081c00c205b,25,0xb8c1b803bf07a295a42c082820ccc8d962a3266687578ead1e423bb0ba59925304e64c0c93991e32326458c8595b1⟩,
⟨5401,0x33761f808003e41d00d806082000e205b,11,0x39906d415a02c086430c93991e32326458c8595b1⟩,
⟨5461,0x1ac9038819c0c205002080e0052024,10,0x3d5875911c2205c42c979f301a64c0c93991e⟩,
⟨6553,0x33761a807e03a01b00c105c021c0f4071030816c0a0041,36,0x118823a46298874183e1f244ad90ed21be1fdcaaa889e1d4e3bf03bd8a8c193e39747320db81718370065c8da81e8a6430776180d304e64c0c93991e32326458c858b95⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨6554,0x33761fc0d404001fa0f4074030417008704001e80e2064030816c0a0028,25,0x9071b963a006d20f4c2b92577075388fe0ff8256c86f87f7301a60b8c9819272bbe3990c8f1919322c643072e990b⟩,
⟨6554,0x19bb0fe06a02000fd07a03a01820b804381e80e2064030816c0a0041,10,0xaaa882c026a666872e9919322c642c5ca800f⟩,
⟨6555,0x66ec3900e806c021c0e20650308140082029,25,0xfae05ba3aa464f8c1f05282384479081702ac20b042c886e32185e7cc069930324e6478c8c991632162e5409d800f⟩,
⟨2300,0x19bb12508c44522210fd04001fa0f907403681b00c104001c40de0680328140060028,26,0x86c15bd0f922b00aee170811b83a9c47e0901301a64c0c93991e32326458cd015b132306454c8598f12bbe5d4c73387f7⟩,
⟨6562,0x33762310fe07b03901c408003f41e80f007403901b00c906082e0152087,17,0x16072c4e53807d7148622da44048dc8fcc32185c58ba5991e32326458c8591d6⟩,
⟨2300,0x66ec2000f9074036018207a03781840b6041,54,0x4fe0da41dfc3d304dd8fce21b0522c7cf893512b623f0756190c305c64c0c938bc031d46390b8b174b18a6307ccd107f7333639ccccd1753333256706d4989a31ce63c4c67988f31ca63a4a8c8b95334036d0c8c19151db856c45040eec323c6464c8b190b⟩,
⟨2300,0x337610007c83a01b00c103d01840b6041,46,0x86c15bf126a256c75389021a0623f06298c1f33441fdcccd8e7333345d4cccc989a31e2633cc4798ea31ce6394c7218e92a326680ace0eec32306454c069930324e6478c8c9916321636d0ad88da91db82f005ca8a08⟩,
⟨6553,0x1ac908003e41dc0e805c02dc15208003881b40d006502d81600a0049,15,0x51985fe14742b0c2f04ba9971617c036a0739974b2f8e64c0c93991e⟩,
⟨2300,0x19bb08003e41d00c103d01840b6041,46,0x7ad800f2936065c7a60bfa13f25c9872e8e6433323ab0ca78c5311d623a8ab089c2183e24f8b84165d2db8365847e032032183bb0ba597c72fec6034c171930324e6478c8c9916321636d0ad88da917802e5450411d6⟩,
⟨2300,0xcdd83e41d00c103d01840b6041,19,0x36904fc0dc013843d307a297082c245844b0588fc172a2f00c93991e32326458c858a08⟩,
⟨6553,0x66ec2020f906081e80e205e02e016c0a003a,23,0x241c45908c510e837245768e5d113c3d306dc8da81e8a5848b088f50301a60b8c981927323c6464c8b190b⟩,
⟨5401,0xcdd83e41d00c104001e80c205b,56,0x113621d0729879c0f562408480827a026a216415f07fc12b6100c3818b1c31cc6390c7494162a3256740078d960c821d5030319740dca0c80776179f2fec6034c981927323c6464c8b190b1b6856c471a8e490c9666642fd938b0c1218282e88b5611f828206d491d6⟩,
⟨6554,0x66ec4481fe0e004001fe0f607703041780b804c01c40d806602d810005a005,24,0x186100c54087db100c47043fe13a4252457a85a08b49114464c0c93991e32326458c858edc2716192c5ab11d6⟩,
⟨2378,0x337610007c83a018209804081f80f807103781940b6040,49,0x11762cba40104871561219643e4a33110319c83398461087433343f384a50ea11d5836d02fd938b0ba22d58aef8e6731cc6234c7b18e43134639c0078f5b31d256b8b9717161ce65d2c7a617531e8a649cc8f1919322c642cad891d6⟩,
⟨3745,0x66ec15007103701b00a003a,11,0x240042c891c0fee6034c981927323c6464c8b190b⟩,
⟨4470,0xcdd88c43f81ec0e407102000fd07c83c01d00e406d03241820a9,9,0x19a22cba6464c8b190b2b625d4c7ad91d6⟩,
⟨4470,0x66ec2000ff07e83e41d00e406d03040e206e036014008003a,35,0x4360598095b1200314c60f91761d423bb0c069930324e3b709c58b56311a3d6cc74988f319e63c4c72989a31ce56b8b9717162e966478c8c991632165d4cad891d6⟩,
⟨2378,0xcdd83e41d00c103d01940c205b,60,0xbe436583aa131216824ffc9fa905a220865b8b5b13d52d0c327caee160719743a9c8bb094a31e23d6cc46985831ca63a4ad7172e2e2c39ccba597f6326036d0ad88e351c9266642fd938b0c1218282e88b5611f836a47a60e342bbe5d4c7a28e332a322820c93991e32326458c8591d6⟩,
⟨4470,0xcdd88c41f20e806e83641820ba03d01840b6030,41,0x90e2ade47045a098e60e061d50acb85f2276059746cb17f6326036d0ad88e49333217ec9c586090c1417445ab08fc1b523d3071a15df2ea63d1471995191410649cc8f1919322c642cc4691d6⟩,
⟨6554,0x33761c008003fc1fa0c105d02e01400710338100060005,16,0x13761d6c09a956f0ff82d04a07979f3260649cc8f1919322c642c5ab15df⟩,
⟨4470,0x66ec4621fc07c83a018207a03681840b6005,63,0x9e815f07ae080626b44dd87db0eb604d48e093220fe44fc4cb7139333346398590960422ec4e90b0395da06405e7cc980db42b6238d432599990bf64e2c304860a0ba22d5847e0da91e9838d0aef97531e8a38ccc938e64323c6464c8b190c1cba2528c858ea712923a30504151931046160c4691d6⟩,
⟨6554,0x19bb0fe83e41d00c103d01840b6030,38,0xa030754121c17c8ac4965d1b2c56b8b0218e631e45fd8c980db42b623924ccc85fb2716182430505d116ac23f06d48f4c1c68577cba98f451c6654645041927323c6464c8b190b⟩,
⟨6563,0x1ac90fc04001fa0f9074037418209b,5,0x13b02b2e5810ad89753⟩,
⟨4470,0xcdd83e41d00c103d01b40c205b,29,0xf22ec3d6cc7499a32c0e66684a48ea7333217ec9c586090c1417445ab08fc1b525d4c7a28e332a322820c93991e32326458c8591d6⟩,
⟨6554,0x66ec49623108003e41d00e006082a4148098,17,0x12590c1c1840a0b07fc235e4668c46986a32326458c8595b10ba24e2c43711d6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨4325,0xcdd83e41d00c105481e80c205b,46,0x59e10e50c821d503fe05f227463658cd194bb31ea63a4ccd144c10dc5d2cbfb19301b6856c471a8e49333217ec9c586090c1417445ab08fc1b523d3071a17531e8a38cca8c8a08324e39904a5191e32326458c85990c⟩,
⟨1909,0x66ec1f20e806081e80c205b,37,0x34b150201783ac827a0eea21d000807ab1188641442c8ea112381f6c3fb90e522ec39744a505fb0c964e2c2e88b5611f85e7cc981927323c6464c8b190b1b5238d450411d6⟩,
⟨2300,0x66ec1f20e806082000f6071036016c0a0030,38,0xcd1189a31e2633cc4798e731ca52eccd0199c2c225d4c3fb965d1b505c7c42c8c1f1ca639e448088ea11fc64307761918322a5d2cc069930324e6478c8c9916321636d0ad88edc⟩,
⟨2378,0x66ec1f20e806081840b6031,38,0x86c18e731ca6680cce15991b2c3d303fb86e60dbe66745598817126a1be048a095b32306454bfb1930324e6478c8c9916321636d0ad88da91b4636985ca8b560ba218303ba8a08⟩,
⟨3745,0x1ac907c83681b208003081780b8050,7,0x3404b6e0d962fec64c0c93991e⟩,
⟨4325,0x33761c8074036010e0710308140082029,9,0x15551cba04d4ccd882c32326458c85800f⟩,
⟨4470,0x66ec1f20d805c02a410e08003e81c40da05b0280104074030,22,0x4758c1f118843b4b930874193e3974732089e19782e28c86180d304e64c0c93991e32326458c858ea7⟩,
⟨5401,0xd3789282020f906082000b805b,5,0x9c22e102878b08960b⟩,
⟨6555,0x33760f906c02e015208704001f40f6071036816c0a0030,5,0x117615642d582e8860c⟩,
⟨1909,0x33760f907403040c205b,37,0x15dc2ea6577c7a2999b0fee4394c4d18f131ce6394cd0199c2a323a8475388fc12942e5479c0b560ba236986d1860c0eea6460c8a9927323c6464c8b190b1b6856c46d48a08⟩,
⟨541,0x66ec1820a803881a0092041,22,0x7298772043a0a500000295102e05584160bc01dd85e7cc069930324e6478c8c991632160b083fb8320⟩,
⟨2192,0x19bbcbb04001f20c105b81c40d0067030814009204001d00d8060029,44,0x255a266c448188231cc63a4b029589046e3d30042072b1b2c38d07a2887405600adc48108e90f1e1ea03d5976c2f8e6034ad882c206404e2c5ab0f5c0f5c04fc00819052f3e64c0c93991e32326458c8591d6⟩,
⟨2192,0x337610007c83040c205b,75,0x579c9fe853a2ade5a189ea8f272c0e57704cd98f131ec63a8c4118e531c863a46228ea72bbe327c0ae076b1e8a06bc0c817282b0c07187298e79112036d0ad88da90c1865bccb2090e1eb81ddc546029c123817ec9c585d12f3e64c0c9382c206401fdc0d50010320a1f6c3258e3516ac0874a688e9e1dd82820c860c1f2cd61dd4c8f174b32326458c8591d6⟩,
⟨1909,0x19bb07c83040c205b,22,0xccc88900bf61830304860a271617445ab021d183e59aca688e9e0eea28206d4991e2e966464c8b190b⟩,
⟨2192,0x19bb07c83a418003a,20,0x5380b084160c1f123a1fdcb3594d11d3c0c80ba5979f3260649cc8f1919322c642cafd0b51⟩,
⟨2300,0x33760c005401a009203a,15,0xa70161082c123a1fdc190179f3260649cc8f1919322c642cafd0b51⟩,
⟨2268,0xcdd83e40e2068030816c092030,45,0x18762b025d5c7d395611e98399063e8e801cce3d147e188dc22ec1ce03208a9712023a8437288e118582e5471a990c2fec6034c981927323c6464c8b190b1b682d4430506091120528c47e05fb27161744afd0775⟩,
⟨2378,0x364623108003f41f20f107403941800a903081780b8050,23,0x3c386cb15db0dc04e9039e13a1239852249511487235e3c84bfb1930324e4e2c72495fa29465c98a2611d6⟩,
⟨2378,0x359210007e83e41e20e807283681800a903081780b8050,12,0x2d6c58b4acb94a7297663a44a51723323c5d2ca519726⟩,
⟨2568,0xd6484001f20f107403941800a9030816c0a0041,26,0x39e14922544639087215a42b38190475086e5172e3d144a517262e3e5d2cbfb1930324e64786da060a0c121744afd14a3⟩,
⟨3141,0x5f00fa07a03281840b8041,2,0x7388b8c⟩,
⟨3497,0x19bb08003f41f20f107383801b40c003d01d40d006502e014009404901d0078038008,49,0x11cc1cec231c2018874011a020c64016922cfe5a3cab098db205066a400e10e731ce5178865800f29765690ace19a01b2c0ad05f08e6d0ef61320c8c19152e965f1cc981927323c6464c8b190b0ba24e2cafd0890294623f0ba991d6⟩,
⟨4470,0x89043a1f008003c41d80e807382e81580a9,5,0x15162a704724a4911d6⟩,
⟨5401,0x69bc2000fd07c83c41d00e706d036015209b03a01a00ca049,28,0x2bb84e909d091761d4e636c0c6019031cc639cc72145e2196003cad2159c33403c387909918322a64c0c93991e32326458a519753⟩,
⟨3497,0x337610007c83c40d006102d8140092008,37,0x7040dc03a846cb15191b523d146228e642e2c2820c86174b2fec609cc981927323c6464c8b190b1b682d44724864b0c141814304860c0bda224047e05fb27161744afd0775⟩,
⟨3497,0x19bb08003e41e2068030816c092008,43,0x145007e800f08061ce01ec12a2328a4d608e19561138432006720ce618543098614046c1a3036a4ba597793260649cc8f1919322c642c6da0e490c9618302f6889018d623f02fd938b0ba257e83ba91d6⟩,
⟨5401,0x19bb07f03f01e80f107403941b00c005c02a410006d03080e80700360180090028008,25,0x11b717c84a8800e073806ec266043a000f160422f432088da0d5664c05a889bb1e98649cc8f1919322c642c75391d6⟩,
⟨5401,0xcdd83e40d006102d8124060008,46,0x54615191d42399077e077b099030b46228b8c1e9827087a28db92e862344ba10f501b526430c139930324e36d05a8860a0c12183044814a311f817ec9c585d12bf41dd476388dc32306454ba59925323c6464c8b190b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨6553,0x337610107c83c4152088030816c092030,50,0xb5b162a2af6327ca5398e911342618320887416043a843728e641df822f45710c2d188a2e307538f4c137627087a28db92e862344ba10f5032185fd8c139930324e6478c8c9916321636d05a8860a0c12183044805fb27161744afd0775⟩,
⟨6555,0x35920f907003681b206102f01700a0041,8,0xe081b807508d962fec64c0c93991e⟩,
⟨6556,0x337610007c83c4152088030816c0a0010,43,0x39d8a49040331c83e7c81410cb2b485670cd0199b2ea63d146228e642e2c2820c861918322a5d2cc139930324e6478c8c9916321636d05a88e490c961828304860c0bda22402fd938b0ba257e83ba94a3⟩,
⟨2268,0x66ec1f2068030816c092030,44,0x8064a8828a194526b0470cab08c8019c833986130c281a306670ccc82bf05820b74a8c8ec711b80c80c8c19152e966494c8f1919322c642c6da0e490c9618302f6889018d623f02fd938b0ba257e83ba91d6⟩,
⟨3497,0x66ec2000f903401840b6049,37,0xf5b328a55046400ce419cc30986140d1833380b746d48e490c18224063588fc12b6114c763891411b82d442fd938b0ba257e83ba9918322a5d2cc92991e32326458c8591d6⟩,
⟨2268,0x33760f903401840b6049,32,0x10e822f4571088f1e983d146dc97432e843d406d48ec712282370c8c19152e966494c93991e32326458c858b510c14182430605fb27161744afd0775⟩,
⟨3497,0xd3784041f20f103d01a40bc05c,16,0x1b9639f473f8e5d1cd03d306dc97432e843d40c171930324e6478c8c9916⟩,
⟨2568,0x33760f903e81840b6049,54,0xc6e91c32d3e5584b4f0c801e9833906730dcb184c30a06900e7d1cfe282072e8e641d4e31146dc0b973218609cc171930324e2d4472488900bf64e2c3fb883e1b523b1c6298eec32306454ba59925323c6464c8b08dc0c18182430505d12bf41dd4c8591d6⟩,
⟨2378,0xd4e84001fe0fd07c83c41d00e506d030015207a03081780b8049,17,0x18dd23865a7cab0969e190033906730c2618503480b91894a32323924afd11d6⟩,
⟨2378,0x6a742000ff07e83e41e20e806d030015207a03081780b8049,30,0xa9e9454273e52488ab0f9e28bc3f3886598f131ec3d6cc3b18e731ca6390a6995ae2e5c5c78b8b094a323c5d2cc8c938b2bf4528cba991d6⟩,
⟨5401,0x66ec4620f904001840b6049,60,0xe781acca49095b1f3c40a07e710cb31ce63907560e792b5c2bc473f8efe13b827f04dd90e71eb661d8c8617b6305c64c05a894a32ea63d304a50f45141036a47638c531dd86460c8a974b324a1fdc41f08dc112017ec9c5860c0c1218282e895fa0eea36d0c93991e32326458c8591d6⟩,
⟨3745,0x33760f904001840b6049,44,0x1e4e5a249d18d1827603a84acb94bb31ea63bcc74951918d6528cba9894a1e8a2820c938da91d8e314c7761918322a5d2cc92991e32321fdc41f08dc112017ec9c5860c0c1218282e895fa0eea36d0c8b190b⟩,
⟨2268,0x19bb07c81840b6049,33,0xb981d423d304a50f45141036a476387f718a620f846e0eec32306454ba59925324e6478c8c9916321636d05a8860a0c12183044805fb27161744afd0775⟩,
⟨2378,0x359223008003fc1fa0f907883a01b40c9,14,0xa1f17232c445c50b5b172e2dae514cb6d158d31d25d2cb2e9753⟩,
⟨2568,0x69bc4961f808003fc1fa0f907883a01b40c9,22,0xc4d943d21fa5c8cb1117172d6c5958b9716d728a65584b6d15a62b005974ba98f5b12946464c8b11d6⟩,
⟨3745,0x66ec4520ff07c83c41d008904380e0060029,18,0xa36172b2e5c39e41420fcb1f9a0b74c86179f3260649cc8f1919322c642c09a800f⟩,
⟨5307,0x66ec2000f907882040c205b,52,0x1cd00a507298284335266b8370164e1a403ed8750989a31ce282009a800f1eb625287a28f4c172e2e603820eec2f3e5fd8c981927323c392430506050c122240b2e891d0bf64e2c2e8882c0fee52a460f88dc1b686464c8b190b2bf42d443ba91d6⟩,
⟨5401,0x33761f907f83e41e2080030816c060029,38,0x7c38f250e781ce03aa16920dca4aecb28164e1a403ed8750989a1eb6639cc7497f63260649cc8f060c112017ec9c585d12bf4597460f88dc1b686464c8b190b10582d443ba91d6⟩,
⟨5401,0x66ec2000ff07c83c40c205b,44,0x313643f4a1e8f232c443a9c39c06412e2e5ad86dc85f42e5c5b5c9ad15b628a6558450416da2b4c5600a8c9927323c182430608902cba1fdc48e94a9183e23706da1919322c642c2fd938b0ba257e83ba94bb⟩,
⟨5441,0xcdd87e02000f907403681b008003f81e80bc041,12,0x13f83bf84dd96da2b0060b8c981927323c6464c8b190b⟩,
⟨6553,0x66ec1f20f704001fc0f405e02080c0052024,18,0x3ac87ab1cfa39dcac309bb1b9627f077f179f305c64c0c93991e32326458c85882c⟩,
⟨6556,0xcdd84001f20f105b81d80c205b,63,0x1ce082386a2256a4be87db08932a4826744c408741e4e2c0845f0eac133627085790dcb13f85d2cbdb182e326020b0c4118ea31c86268c6d98e7333204d40078f5b31d25504b2e88901e985464c93991e297624742fd938b0fee52a460f88dc1b686464c8b190b0c1818282e895fa16a21dd4ab191d6⟩,
⟨6564,0x66ec3f20f906482dc0ee06f,13,0xe7921f43a04756190c323c6464c8b190b31c83d6cc7491d6⟩,
⟨6566,0x69bc4961c80db03d81e20e806d03601920be05b821c0f4036,7,0x5a4879496502c9c3ed84c409c2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨6556,0x66ec2000f907882dc0c205b,42,0x4ee19a616042bc4cd2199c305c64c0c41189a31ce666409a800f1eb663a4aa0965d11203d30a8c9927323c52ec48e85fb27161fdca548c1f11b836d0c8c99163216183030505d12bf42d443ba91d6⟩,
⟨5307,0x337610007c83c40c205b,64,0x227c145082d995b28d23f38880856a0ea83ab073c86b315e228884ee09fc13766670ccc8135001e62687ad985231ce6390c7495411e985464a5d891d0fee52a476e190c1dd85d2cbdb182e3260649cc8f0b510c96182830286090c1817b444805fb27161744afd07752cba307c46e0db432326458c8591d6⟩,
⟨5401,0x337620906002000fe07a038817806e030,15,0x235418689dc117e0c80bdb182e3260649cc8f1919322c642c4e48b51⟩,
⟨6556,0x66ec41217606002d810007e03c00f8060016,20,0xf32354c26d04e2061a25cc46a83201aec5eb0bdb1930324e6478c8c9916321627244dd8b51⟩,
⟨6564,0x66ec1f20b6038819c0c205b,73,0xc9f1f2e5130b9308991d4e1fdc1cf0e6411fc5554733990c301a1814448165d1b6827241ff19740c9638d460f813610fe074845c999c2a3218280ee97722fca6038bf017e1122817ec4dd97632fc614cc3030d761e42352846e05551a1e1830009800f0c8210cc37695612fec64c0c93991e32326458c858e49172a2d442f6938b0ba257e83ba91d6⟩,
⟨5401,0x337610007c82d80c205b,67,0x51b075618e721962418b6d07f711365cb888088061ca639e4cd2087f33383d30a8c81dd301c5dc800997e02fc25f9400785330c8218182aa89c90dda343c4dd95611e4264307760d762fec6034c9819271a943924305060c0bda2240b2e8c1f11b836d05ca89141d9c52ecc8f1919322c642c5a885fb27161744afd0775⟩,
⟨6556,0xb801c40dc0650308140082030,4,0x1cd024184708b95⟩,
⟨6566,0x337610007c81980c205b,46,0xb4e8f4c19c8667c6750d0f33383ab087d0e531cf26430776180d305c64c0c938e490c1418305ca89141d9c52ec5a899a02ac66460c8a98e42b06546444805fb27161744afd0775323c597460f88dc1b686464c8b190b⟩,
⟨5307,0x19bb08003e40c205b,40,0x1a240ff887284480fb61fdca4e8e641cce6698c4d18e73340560cac095632a3238d476714bb32186460c8a991e16a2192c44805fb27161744afd07752cba307c46e0db432326458c8591d6⟩,
⟨5401,0xcdd84041f20c0038819c0b6037,23,0x227843f0db91e8a5d5c7a609f9305c64c0c93991e32326458c8586090c183d4048a0b510bf64e2c2e895fa⟩,
⟨6566,0xd37899849610107f83e41e80e806c032417008804381e80e2061,14,0xc4d0fb231ce657064f95a319725d54bab9927323c6464c8b0f50⟩,
⟨5401,0x33760f9038819c0c205b,48,0x120e3a006e48f4c334c0ff8219864132e81bb468789c22a325c98ab18e643348399cc8617f6301a60b8c981927323c3924325860a0c182240b2e8c1f11b836d0c8c991632163d40a5d8e3512282d442fd938b0ba257e83ba91d6⟩,
⟨6516,0x1bd7133038010007f03d01c40ca06102d810406002d,12,0x1900020c673000f19ea1904cce06ed1a1e5fd8c068355⟩,
⟨5401,0x19bb07c81c40c205b,34,0x46a89dc13922708cba089310e822fc7a617571b50394ca8c89141dd85ed8c171930324e6478c8c991632162d44724860a0c1817ec9c585d12bf41dd47a814bb⟩,
⟨1909,0xcdd83e40c205b,63,0x568cc74199931361fdc87e90ed2c3e1904cae0c9f0d562268447956310e826ec4e108bd1cc83bf03bd8a8c13f03a9c5710c4517183d306dc8f452e865d0876395191ea052ecb2e8c1f11b822402fd860c0c1218289c585d116a257e83ba8db432186460c8a974b324a609cc981927323c6464c8b190b⟩,
⟨2268,0x37560fc06002000c205a02a810407403801b00c004801e,13,0x9692efc04cc2e9800f0c6c190435599300ba257e856c8f45⟩,
⟨5307,0x7a03b01d00e5066832416e0a9,3,0x529ca4e961f⟩,
⟨5401,0x19bb13303f01f40f407403941c00c004001fc0c205a01b00c005a01e,33,0xd01185c30ec60f94bb0fee20b046e0cf119cc328464f889a0ee85fd82fe05d12bf43a9c5c78b511b8035447a28d36304e64c0c93991e32326458c8589bb⟩,
⟨5401,0xcdd89982020f903801900c2030,69,0x15a331d23bf8a4e8af0183e1ca861d8d96035c2210c00177d0ba6003c3fb86360c8220b035988da118a22f443a15192e4c3974732190c2f6c60b87578eec1e425c247a61743171e17f07a805d12bf43cd45c60d511a6c1dd4c1399301b8019c056c8f452e84558c4dd88d116a258387639918322a5d2cc929927323c6464c8b190b⟩,
⟨5401,0x66ec4cc10107c81c00c2030,53,0x177f3026174c4bf063615e01acc4618cf1117a339843a0ca111382da473395190ce023447908d762f6c60b87a61743171e2b642fe0f500ba257e879a8b8c1aa234d83ba982732602d44b070dc01e8a5d087639918322a5d2cc929927323c6464c8b190b⟩,
⟨6516,0x1a9d133092c3e00fc07d03c41d80e805801940c2041,15,0x5a48a930ca12e2c2e2c5b48e732e96609cc980dc01e8a649cc8f1919⟩,
⟨6564,0x1a6f133092c1f40f407603a01ca0e005b82a410007f03081700b404c,15,0x34046170c3b19e2307c67314bb1942327cbfb1930324e6478c8c9916⟩,
⟨6566,0x6f5c3f00f907a03a01c00b804001fc0ce06102e013c09a03e,9,0x15a31b2c3bf86808ae519e2328cbfb182e⟩,
⟨6564,0x337626612587e01f40f907403941c00b705482000fe07d036819c0c203e,25,0xf0c8265203708c3b183e52ec655967b19cc6698cd217f63260649cc8f0d360eea3700c8c991632163a9ca519726⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨5401,0x337626608083e40e0061,72,0x96e1ca82610aef0f02288836189c9137666905f211b72e4c3974732197431d263748d7944a11101e6045b88bd322221d055094a3111e24f048e895b2a326430bd617b6305c3abc7760f212e123d30ba185fc0ba257e87538b8f1ea03cd45c60d511a6c1dd4c13993016a258386e00f452e843b1cc8c19152e966494c93991e32326458c8591d6⟩,
⟨6516,0x34de16c03f81f40e006e03681900c205501f00dc058021,15,0x1ca857781ae1444221072e982e3260649cc8f1919322c35440078641⟩,
⟨5401,0x19bb08083e40e0061,61,0x1d01876005825b83660ef42f805b4997430005d78bac977a2efa038800988b70ba6003c43a086e0ad418d83338641111e114c48e89dc0d8623444e115190bf82e3c6a88dc00ba23d307a28b512bf45d0cba1160e1ea05ed8c139930324e34d83ba8ec732306454ba59925323c6464c8b190b⟩,
⟨6516,0x6f5c4ce08003f81f40dc06502f0154082005,9,0x96f15e005cc4ee0ad9139260b84e11561⟩,
⟨6564,0xd4e88743e01c008003c41d00e707003041780b804001840bc0550278120080031,16,0x193e47406518d200db61d5059d093d12b65fd8c981927323c64645ab11d6⟩,
⟨2780,0x34de26710e87c03901c008003c41d00e706082e010e08003e81ec0ee06102f01640aa04f0240100052024,26,0x1b00fae00bc0b7413c99a415b82b803b1096f0f5a5e7cc981927323c6464c8b15611c9436585ed000f2202307c41089c2⟩,
⟨2780,0x337626707c82000fe07d03801940c2059,56,0x112a21d03b108ba12da2bbc56e08210fee66ac5a899741570667c6788ce42d383ab009d90fa001e636cc4d0f5b311a639cc7218e9183e560c61d8d96305c64c0c938d360eea3b1cc8c1915324a3abc7760f212a325c58739974b323c6464c8b190b1384558cab091d6⟩,
⟨6516,0x6f5c0fa06503081600aa005,3,0x12dc0ca00e2⟩,
⟨6564,0x66ec1f20e004001fc0fa07003281840b0040,49,0x63e1cec2b3ca9d8ea72a645a7cb4e0ce41a4033c434386e10dd41ccc9c585d116a22d58bfb18271d8e6460c8a99251d5e3bb079095191a9c5c58739974b1b80641400818d81eac003ccba0d360eea64c0c93991e32326458c8591d6⟩,
⟨2780,0x19bb13383e410007f03e81c00ca061,42,0xa97095b0dce3a9c35009dc17162b645c789c90c826690c6c0f56001e65d056e17b62fec609cc9819271d8e6460c8a99252a32353869b07752e2c39ccba5991e138439287a50dc032326458c8591d6⟩,
⟨5479,0xdeb84001fe0f607883b81d00e005b82000fa06503081700b0055,19,0x4724ab395082a6453e0af38d201b9e1b8437518f831b019047ac0f56001e65d0bfb11d6⟩,
⟨2780,0xcdd899c1f208003e81c00ca061,37,0x10fa1eb6639060f95a82b0630ec6cb15672e3c3d3056e1930324e34d83ba8ec732306454c928eaf1dd83c84a8c8e4a2ac65618ab097161ce65d2cc8f0dc032326458c8591d6⟩,
⟨5479,0x19bb07f83e41dc0e705b81c00c2059,24,0x21f43d6cc720c1f2b50560c61d8d960eea3b1cc8c1915324a3abcba5991e32326458776190b1e425464ab191d6⟩,
⟨2780,0x66ec4ce0f903e81c00ca061,37,0x15ea276e63e0c760f58001e65d0ab3971e2ade4e2c7a60b5116ac38e45cb8adc1e9464c0c938d360eea3b1cc8c1915324a5464ac315612e2c39ccba5991e32326458c8591d6⟩,
⟨5479,0x66ec4ce0ff07c81c00ca061,48,0x2dde5a24b5b0dc8193e441025a81ae28cc559cb8f19301aa43b1cc8c1915324a3538c7898e5219c03880ca000f1eb663a4ad717531e8a2b70c9395192b0c5c5873995632ac23abcba5991e1dd83c8469b077532326458c8591d6⟩,
⟨6566,0x66ec4ce0f903801940c2058,61,0x96f15e433c40b98b9813b827246720ae01e722d44b3f95d82d125820b478dc8193e12d40d7182e32603b1cc8c1915324a35384e118f131ca636cc7380e20328003c7ad98e92b5c5d4c7a28adc2a325618b8b0e732ac65584757974b1dd83c8469b07751e98559cc93991e32326458c8591d6⟩,
⟨6570,0x66ec4ce22407e83ec1f207f03801b80c205e,22,0xa9d93a4169a4e2c5a88b561730667c79c982e3260649c7639918322a5d2cc92991e32326458c859519⟩,
⟨6572,0x337626711204001fa0fa07c83c41de0e806c032410e040,8,0x2a8866845a68b51323c6464c8b190b⟩,
⟨2780,0x337626707c81c00ca061,66,0x87e96262d563c30aee0ae00ec425bc5780b9813b82724cd619aa19e23390b4e0eac21f4307c61d8d96334c3d30ab3813b001e6268c78988f1eb66398c7398e531c863a4ad717531e8a2b70ac315632ac22708c171930324e354869b07751d8e6460c8a99251d5e3bb079095192e2c39ccba5991e32326458c8591d6⟩,
⟨5479,0xd9189f84cc1fc0fc84001fa0fa07c83c41d00e406c03501a00c9,14,0xb448cc319425898afd10fd33423d6cc74988f31ca6268c7391d6⟩,
⟨5479,0x6c8c4fc2660fe07e42000fd07d03e41e20e807203601a80c9,5,0x17082cf6594cb271567⟩,
⟨5479,0x66ec4fc1fc0fc83f41f40f903801940c2059,22,0xab38c1f187636586a90d360eea3b1cc8c1915324a3abcba5991e32326458776190b1e4254647398adc⟩,
⟨5479,0x337627e0fe07e41fa0fa07c81c00ca061,27,0x5a246e40c9f096a06b8ab3819401c4003c7ad98e93260649c7639918322a5d2cc92991e2a32353869b077532326458c8591d6⟩,
⟨6566,0x19bb0fe03f41f40f907781c00ca061,28,0x2cf65a3cafd15dc2b6256c0ad715671d5e3bb0790951915b85d4cb9616922d383b1cc8c1915324a5c58739974b323c6464c8b190b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨6566,0xcdd83f41f40f907781c00ca061,41,0xca12bf412b8ad88d9603280388ad716da001e63987ad98f231ea6698b49172c2d3864c0c938ec732306454c928eaf1dd83c84a8c8d4e1a6c1dd4b8b0e732e966478c8c991632162b70ba991d6⟩,
⟨6572,0x34de27e133092c3fa10007e83e81e20ee07401d00c205a,20,0x183e593861d969f035c5a3c650967b3260649cc8f0d3632326458c6d98f3001e3d6cc7a91d6⟩,
⟨6573,0x66ec4941fd0fc03e41e80ee03801940c2041,29,0x1532333038fcb2f16d92e1057e87639918322a64947578eec1e425464b8b0e732e966478c8c991632162b70c6d98f3001e3d6cc7a91d6⟩,
⟨6576,0xcdd88743e01a808003c41dc0e807003201800b604382000ca06102f016809e03a,25,0x15292924327c39e06db035c40a08658c2818762a7860f97f63260649c6a70d362e2c39ccba5991e32326458c85800f⟩,
⟨6576,0x19bb0fe87e01fa0fa07c82000fe07003281840bc041,66,0x28a0fc907fc3ebc2b50667086618f4b4786b311aa5a7c4ad96502a4866c0b490ce633582f00724938b0ba266b425189dc139204ec07109bb001e636cc4c98902b083d6cc3b18f331e463c0c7a97b63260649c6a90ec732306454c928eaf2e9664787760f212a3239cc6a70d360eea6464c8b190b15b85d4ccd311d6⟩,
⟨6578,0x337627f0fc03f41f20ed04001fc0e80700308178082005,37,0xaf013b83bf84dd8c712db4560ccd48d96194606b865b0c9f2d1e3a9cc171930324e34d83ba8ec732306454c928eaf2e966478c8c99161dd8642c790951919cc5a482e89900⟩,
⟨6579,0x6b243f81f808003f41f40f907603a01a809b,6,0xacb95b02d6c4ed4aee1753⟩,
⟨6578,0x337627f0fe07e01fa0fa07c82000fe07403801840bc041,32,0xdcc19046518cb6001e327ccd9168f336639249c5990019cc5fd8c9819271aa434d83ba8ec732306454c928eaf2e966478c8c99161dd8642c7909519⟩,
⟨6580,0x4cc24a0fe07e01fa0fa07c83a01ce061,6,0x72196092db25c20afd1753⟩,
⟨6576,0xcdd87e01fa0fa07c82000fe07003281840bc041,27,0x5a3ccd9967b271666d0cd919b01aa43b1cc8c1915324a3abc7760f212a32353869b07752e2c39ccba5991e32326458c858adc⟩,
⟨6578,0xf804001fa0f1074039c19e0cd,2,0xb3f968f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<103 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7800ec01d0039007000dc01b0035006800cc0191942006200c0017802e005a00b0015802a005264e40140027004c0094012002300440084010001f003c007400e001b0034006400c0017002c005400a001300240044008000f001c0034006000b001400240040007000c0014002000332e200080008000 else (if page<2 then 0xf601e803c807800ee01d803a807400e601c8038807000de01b8036806c00d601a8034806800ce0198032806400c60188030806000be017802e805b00b4016402c005700ac015402a005300a40144028004f009c0134026004b009401240241271008e01180228044008601080208040007e00f801e9940 else 0x17202e005b80b6016a02d005980b2016202c005780ae015a02b005580aa015202a005380a6014a0290cc700a301440284050009f013c027404e009b0134026404c0097012c025404a009301240244048008f011c0234046008b011402240440087010c02140420ec601060208040808000fe01f803e807c)) else (if page<4 then 0x1f203e007b80f601ea03d007980f201e203c007780ee01da03b007580ea01d203a007380e601ca65fc07200e301c4038407000df01bc037406e00db01b4036406c00d701ac035406980d201a2034006780ce019a033006580ca0192032006380c6018a031006180c20182030005f80be017a02f005d80ba else (if page<5 then 0x26a04d00998132026204c0097812e025a04b0095812a025204a00938126024a0490ca80123024429d009099a9331e048008f811e023a047008d811a0232046008b8116022a0450089811202220440087810e021a0430085810a021204200838106020a041008181020202040007f80fe01fa03f007d80fa else 0x2e265580b8016f02dc05b40b6016b02d405a4301016702cc05940b2016302c464c80b0816002be05780ae815c02b605680ac815802ae05580aa815402a605480a8014f029c64f40a6814c029605280a48148028e05180a28144028664e00a1193a0282050009f813e027a04f009d813a027204e009b8136))) else (if page<9 then (if page<7 then 0x35206a00d381a6034a06900d181a2034206800cf819e033a06700cd9948033406640cc0197032c06540ca0193032406440c8018f031c06340c6018b031466600c48188030e66240c301850308060c0c101810de406000bf996c32d2427c0bf017d02f805ec0bd017902f005dc0bb017532f005d00b98172 else (if page<8 then 0x3cc07940f201e303c407840f001df03bc07740ee01db03b407640ec01d703ac07540ea01d303a407440e801cf039c07340e601cb039407240e401c7038c07140e201c3038407040e001bf037c06f40de01bb037406e40dc01b7036c65d00da9367036806cc0d901b1036006bccc281ae035a06b00d581aa else 0x44c0894112022304440884110021f043c087010d821a0432086010b8216042a0850109821204220840107820e041a0830105820a041208201038206040a0810101820204020800cb281ff03fc07f40fe01fb03f407e40fc01f703ec07d40fa01f303e407c40f801ef03dc07b40f601eb03d407a40f401e7)) else (if page<10 then 0x4c0097c12f025d04b8096c12d025904b0095c12b025504a8094c129025104a0093c127024d0498092c12502490490091c1230245264a09101218242048264f0ca08240047e08f811e823c047608e811c8238046e08d811a8234046608c81188230045e08b8116822c045608a81148758045065eccbe8227 else (if page<11 then 0x53a0a7014d829a05320a6014b8296052a0a504fb029305240a44148028f051c0a34146028b05140a241440287050c0a14142028305040a04140027f04fc09f413e027b04f409e4399072d04f009dc13b027504e809cc139027104e009bc137026d04d809ac135026904d0099c133026504c8098c1310261 else 0x5b60b6816c02d705ac0b5416a02d305a40b4416802cf059c0b3416602cb05940b2416402c7058c0b1416202c305840b0416002bf057c0af416c82bc05760ae815c82b8056e0ad815a82b405660ac8cac82b105600abc15702ad0558655015582aa05520aa015382a6054a0a9015182a205420a8014f829e)))) else (if page<18 then (if page<15 then (if page<13 then 0x62e0c5818a831406260c481888310061e65bc187194f061a0c30185830a06120c201838306060a0c10181830206020c0017f82fe05fa0bf017d82fa05f20be017b82f605ea65e817a02f305e40bc417802ef05dc0bb417602eb05d40ba417402e705cc0b9417202e305c40b8417002df05bc0b74cd702dc else (if page<14 then 0x6ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a08340067e0cf819e833c06760ce819c8338066e0cd819a833406660cc81988330065e0cb8196832c06560ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318 else 0x72e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388070e0e181c2838407060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b8837006de0db81b6836c06d60da81b4836806ce0d981b2836406c60d881b0836006be0d781ae835c06b60d681ac8358)) else (if page<16 then 0x7ac0f541ea03d307a40f441e803cf079c0f341e603cb07940f241e403c7078c0f141e2199607860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398 else (if page<17 then 0x8241044cb00410081e1038206840c081610282048408080e1018202840408061008200840007fe65841ff03fd07f80fec1fd03f900b815bc1fc03f707ec0fd41fa03f307e40fc41f803ef07dc0fb41f603eb07d40fa41f403e707cc0f941f203e307c40f841f003df07bc0f741ee03db07b40f641ec03d7 else 0x8a41144228044f089c1134226044b089411242240447088c1114222044308841104220043f087c10f421e043b087410e421c0437086c10d421a0433086410c4218042f085c10b4216042b085410a42140427084c1094212042308441084210041f083c107420e041a3324106420c0417082c105420a0413))) else (if page<21 then (if page<19 then 0x9241244248048f091c1234246048b091412242440487090c1214242048309041204240047f08fc11f423e047b08f411e423c047708ec11d423a047308e411c4238046f08dc11b4236046b08d411a4234046708cc1194232046308c41184230045f08bc117422e045b08b4116422c045708ac115422a0453 else (if page<20 then 0x9a0133c26704cd0998132c26504c90990131c26304c50988130c26104c1098012fc25f04bd097812ec25d04b9097005a025b84b602a212d425a04b3096412c425804af095c12b425604ab095412a425404a7094c129425204a309441284250049f093c127424e049b0934126424c0497092c125424a0493 else 0xa221440287850e0a1a1430285850a0a12142028385060a0a141028185020a02140027f84fe09fa13f027d84fa09f213e027b84f609ea13d027984f209e213c027784ee09da13b027584ea09d213a027304e509c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d509a8134c26904d1)) else (if page<23 then (if page<22 then 0xaa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a105410a8014fc29f053d0a7814ec29d05390a7014dc29b05350a6814cc29905310a6014bc297052d0a5814ac29505290a50149c29305250a48148c29105210a40147c28f051d0a38651028d851a0a32146028b85160a2a14502898512 else 0xb1e16382c6858c0b1665902c505890b10161c2c305850b08160c2c105810b0015fc2bf057d0af815ec2bd05790af015dc2bb195f0aea15d02b985720ae215c02b7056d0ad815ac2b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2ab05550aa8154c2a90551) else (if page<24 then 0xb9a17302e585ca0b9217202e385c60b8a17102e185c20b8217002df85be0b7a16f02dd85ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d585aa330016a42d405a70b4c16942d205a30b4416842d0059f330216782ce859c0b3616682cc85980b2e16582ca85940b2616482c88590 else 0xc1a1830305860a0c12182030386060c0a181030186010c0017fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f50be817cc2f905f10be065242f785ee0bda17b02f585ea0bd217a02f385e60bca17902f185e20bc217802ef85de0bba17702ed05d90bb0175c2eb0e760baa17502e985d20ba217402e785ce))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then 0xc9a1930325864a0c92192032386460c8a191032186420c8018fc31f063d0c7818ec31d06390c7018dc31b06350c6818cc31906310c6018bc317062d0c5818ac31506290c50189c31307db0c4a189031186220c42188030f861e0c3a187030d861a0c32186030b86160c2a185030986120c221840307860e else (if page<27 then 0xd181a2c34506890d101a1c34306850d081a0c34106810d0019fc33f067d0cf819ec33d06790cf019dc33b06750ce819cc33906710ce019bc337066d0cd819ac33506690cd0199c33306650cc8198c33106610cc0197c32f065d0cb8196c32d06590cb0195c32b06550ca8194c329065111b81940327864e else 0xd981b2c36506c90d901b1c36306c50d881b0c36106c10d801afc35f06bd0d781aec35d06b90d701adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d)) else (if page<29 then 0xe10411038387060e0a1c10cd4070332761c0838087000dfe1bf837e86fc0df61be837c86f80dee1bd837a86f40de61bc437806ef33161bb8376999d0dd81bac37506e90dd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd else (if page<30 then 0x13861d143a207430e841d043a0073f0e7c64d839e873c0e761ce839c87380e6e106c06a07360e6a1cd039986410e621cc0397872e0e581cac39507290e501c9c39307250e481c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b07150e281c4c38907110e201c3c387070d0e181c2c3850709 else 0xf0e1e183c287840f061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba07730ee41dc43b8076f0edc1db43b6076b0ed41da43b407670ecc1d943b207630ec41d843b0075f2aaa1d783ae99990eb81d6c3ad07590eae1d583aa87540ea41d443a8074f0e9c1d343a6074b0e941d243a40747))) else (if page<34 then (if page<32 then 0xf8c1f143e207c30f841f043e007bf0f7c1ef43de07bb0f741ee43dc07b70f6c1ed43da07b30f641ec43d807af0f5c1eb43d607ab0f541ea43d407a70f4c1e943d207a30f441e843d0079f0f3c1e743ce079b0f341e643cc07970f2c1e5442307940f261e483c887900f1e1e383c6878c0f161e283c48788 else (if page<33 then 0x1010201c40308051008200c40108010ffe1ff83fe87fc0ff61fe83fc87f80fee1fd83fa87f40fe61fc83f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40fc61f883f087e00fbe1f783ee87dc0fb41f643ec07d70fac1f543ea07d30fa41f443e807cf0f9c1f343e607cb0f941f243e407c7 else 0x108a211042188421082210041f883e107a20f041d883a107220e041b8836106a20d04198832106220c0417882e21ca20b4416082b105420a44140827104c2094412082310442084410081f103c207440e081b1034206440c081709ce205840a88141026204840888101d42203c407080d1018202c4050809)) else (if page<36 then (if page<35 then 0x110c2214442088311042204440087f10fc21f443e087b10f421e443c087710ec21d443a087310e421c4438086f10dc21b4436086b10d421a4434086710cc2194432086310c42184430085f10bc217442e085b10b4216442c085710ac215442a085310a22148428084f109c21344260a98109421204238746 else 0x118e231846288c41186230846088c0117e22f845e88bc117622e845c88b8116e22d845a88b4116622c845888b0115e22b845688ac115622a845488a8114e229845288a41146228845088a0113e227844e889c1136226844c8898112e225844a889411262248448888f111c2234446088b111422244440887) else (if page<37 then 0x120e2418482890412062408480890011fe23f847e88fb11f423e447c08f711ec32a847a88f411e623c847888f011de23b8ca608ed11d823ac47508e911d0239c47308e511c62388470999c11c0237c46f08dd11b6236846c88d811ae235846a88d411a6234846888d0119e233846688cc1196232846488c8 else 0x128e25184a28944128625084a08940127e24f849e893c127624e849c8938126e24d849a8934126624c84988930125e24b8496892c125624a84948928124e24984928924124624884908920123e247848e891c1236246848c8918122e245848a8914122624484888910121e2438486890c121624284848908)))) else (if page<44 then (if page<41 then (if page<39 then 0x130a26104c18982130226004bf897e12fa25f04bd897a12f264c4c99897832f225dc4bb097512e825cc4b9097112e025bc4b7096d12d825ac4b5096912d0259c4b3096512c8258c4b1096112c0257c4af095d12b8256c4ad095912b0255c4ab095512a8254c4a9095112a0253c4a7094d1298252c4a48948 else (if page<40 then 0x138827084e089c0137e26f84de89bc137626e84dc89b8136e26d84da89b4136626c84d889b0135e26b84d689ac1356489c4d509a91350269c4d309a51348268c4d109a1134065c84cf899e133a26704cd899a133226604cb8996132a26504c98992132226404c7898e131a26304c5898a131226204c38986 else 0x1408280c5010a01140027fc4ff09fd13f827ec4fd09f913f027dc4fa89f413e627c84f889f013de27b84f689ec13d627a84f489e813ce27984f289e413c627884f089e013be65d84ef09dd13b8276c4ed09d913b0275c4eb09d513a8274c4e909d113a0273c4e709cd1398272c4e509c91390271c4e309c5)) else (if page<42 then 0x1488290c5210a41148028fc51f0a3d147828ec51d0a39147028dc51b0a35146828cc5190a31146028bc5170a2d145828ac5150a291450289c5130a251448288c5110a211440287c50f0a1d1438286c50d0a191430285c50b0a151428284c5090a111420283c5070a0d1418282c5050a0911c8281c5030a05 else (if page<43 then 0x15082a0c5410a81150029fc53f0a7d14f829ec53d0a7914f029dc53b0a75332e29cc5390a7114e029bc5370a6d14d829ac5350a6914d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a5114a0293c5270a4d1498292c5250a491490291c5230a45 else 0x15822b0055f8abe157a2af055d8aba15722ae055b8ab6156a2ad05598ab215622ac05578aae155a2ab05558aaa15522aa05538aa6154a2a905518aa211202a845500a9f153c2a7454e196715362a6854c9973152e23f054b0a9515282a4c5490a9115202a3c5470a8d15182a2c5450a8915102a1c5430a85))) else (if page<47 then (if page<45 then 0x16022c0057f8afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b6c56d0ad915b02b5c56b197e15aa2b505698ad215a22b405678ace159a2b305658aca15922b205638ac6158a2b105618ac2 else (if page<46 then 0x167c2cf459e0b3b16742ce459c0b37166c2cd459a0b3316642cc45980b2f165c2cb45960b2b16542ca45940b27164c2c945920b2316442c845900b1f24b62c7858e8b1c16362c6858c8b18162e2c5858a8b1416262c485888b10334a2c3c5870b0d16182c2c5850b0916102c1c5830b0533482c105818b02 else 0x16f62de85bc8b7816ee2dd85ba8b7416e62dc85b88b7016de2db85b68b6c33362dac5b50b6916d02d9c5b3021d16ca2d905b18b6216c22d805af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e169a2d305a58b4a16922d205a38b46168a2d105a18b42334e2d045a00b3f)) else (if page<49 then (if page<48 then 0x176c2ed45da0bb317642ec45d80baf175c66345d68bac17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b94335a2e4c5c90b912a8266c05c80b8f171c2e345c60b8b188a2e285c48b88170e2e185c28b8417062e085c08b8016fe2df85be8b7c else 0x17ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ef45de0bbb17742ee45dc0bb7) else (if page<50 then 0x186620006190c3132ea30c0cbe0c2f185c30b46160c2b185430a46140c27184c30946120c23184430846100c1f183c307460e0c1b1834306460c0c17182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff17fc2ff45fe0bfb17f42fe45fc0bf7 else 0x18e631c86388c7018de31b86368c6c32b631ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c491890311c6230c44188631086208c40187e30f861e8c3c187630e861c8c38186e30d861a8c34)))))) else (if page<77 then (if page<64 then (if page<57 then (if page<54 then (if page<52 then 0x196632c86588cb0195e32b86568cac195632a46540ca7194c32946520ca3194432846500c9f193c327464e0c9b1934326464c0c97192c325464a0c93192432446480c8f191c32346460c8b191432246440c87190c32146420c83190432046400c7f32b831f863e8c7c18f631e863c8c7818ee31d863a8c74 else (if page<53 then 0x19e433c46780cef19dc33b46760ceb19d433a46740ce719cc33946720ce319c465546708ce019be337866e8cdc19b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccc199633286648cc8198e33186628cc4198633086608cc0197e32f865e8cbc197632e865c8cb8196e32d865a8cb4 else 0x1a6234c06978d2e1a5a34b06958d2a326834a46940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a0d131a2434446880d0f1a1c34346860d0b1a1434246840d071a0c34146820d031a0434046800cff19fc33f467e0cfb19f433e467c0cf719ec33d467a0cf3)) else (if page<55 then 0x1ae035bc6b70d6d1ad835ac6b50d691ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d491a90351c6a30d451a88350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d35331434d06998d32 else (if page<56 then 0x1b5c36b46d60dab1b5436a03ba8da71b4c36946d20da31b4436846d00d9f1b3c36746ce0d9b1b343664cd60d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e84248d791af035dc6bb0d751ae835cc6b90d71 else 0x1bd637a86f48de81bce37986f28de41bc637886f08de01bbe37786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcc333e372c6e50dc9335437206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06d48db71b6c36d46da0db31b6436c46d80daf))) else (if page<60 then (if page<58 then 0x32d438987128e241c4638887108e201c3e387870e8e1c1c36386870c99571c30385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf065986fb8df61bea37d0cb80df332d037c86f88df01bde37b86f68dec else (if page<59 then 0x1cc2398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a393072599b41c9439247240e471c8c39147220e431c8439047200e3f1c7c38f471e0e3b1c7438e471c0e371c6c38d471a0e331c64546456e1567334c38c47180e2f1c5c38b47160e2b1c5438a47140e27 else 0x1d463a887500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e931d243a447480e8f1d1c3a347460e8b1d143a247440e871d0c3a147420e831d043a047400e7f1cfc39f473e0e7b1cf439e473c0e771cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e661cca39907318e62)) else (if page<62 then (if page<61 then 0x1dbe3b78cc88edd1db83b6ccb1194d32d63b6876c8ed832ba3b5c76b0ed51da83b4c7690ed11da03b3c7670ecd1d983b2c7650ec91d903b1c7628ec41d863b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb41d663ac87588eb01d5e3ab87568eac1d563aa87548ea81d4e3a987528ea4 else 0x1e3a3c7078d8f1a1e323c6078b8f161e2a3c5078999861e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c04780194a1dfe3bf877e8efc1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba477419461dce3b987728ee41dc63b887708ee0) else (if page<63 then 0x1eb63d687ac8f581eae3d587aa8f541ea63d487a88f501e9e3d387a68f4c1e963d287a48f481e8e3d187a28f441e863d087a099871e803cfc79f10041e7a3cf079d8f3a1e723ce079b8f361e6a3cd07998f321e623cc07978f2e1e5a3cb07958f2a1e523ca07938f261e4a3c907918f221e423c8078f8f1e else 0x1f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f881f0e66403a98f861f0a3e107c18f821f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db0cd00f6b1ed43da4cc20f681ece3d987b28f641ec63d887b08f601ebe3d787ae8f5c)))) else (if page<70 then (if page<67 then (if page<65 then 0x1fac3f547ea0fd31fa43f447e80fcf1f9c3f347e60fcb1f943f247e40fc71f8c3f147e20fc31f843f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf1f5c3eb47d60fab1f543ea4ca38fa81f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f98 else (if page<66 then 0x202c405480a101320244044808100f201c4034806100b201440248041007200c40148019002200240007ff8ffe1ffa3ff07fd8ffa326a3fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f40fe71fcc3f947f20fe31fc43f847f00fdf1fbc3f747ee0fdb1fb43f647ec0fd7 else 0x20ae415882a905420a641488289050209e4138826904c209641288249048208e4118822904320844104820103f207c40f481e103b207440e481c1037206c40d481a1033206440c4818102f205c40b4816102b205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1017)) else (if page<68 then 0x212c425484a109321244244848108f211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4ca9106820ce4198832906420c64188830906020be417882e905c20b6416882c9058 else (if page<69 then 0x21ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c885890b0215e42b885690ac215642a885490a8214e429885290a42146428885090a0213c427484e109b2134426484c1097 else 0x2228444c88911112220443c887110d2218442c88511092210441c88311052208440c8811101220043fc87f10fd334243f0ccf10fb21f443e487c19b121ee43d887a90f421e643c887890f021de43b887690ec334443ac87510e921d0439c87310e421c6438887090e021be437886e90dc21b6436886c90d8))) else (if page<73 then (if page<71 then 0x22a245408a7914e229a45308a5914a229245208a39963228c212c8a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8924112d225844ac89511292250449c89311252248448c89111212240447c88f111d2238446c88d11192230445c88b1115 else (if page<72 then 0x232446448c8118f231c46348c6118b231446248c41187230c46148c21183230446048c0117f22fc45f48be117b22f445e48bc117722ea45d08b9917222e245c08b7916e22da45b08b5916a22d245a08b3916622ca45908b1916222c245808af915e22ba45708ad915a22b245608ab915622aa45508a99152 else 0x23a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3238447048e011bf237c46f48de11bb237446e48dc11b7236c46d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3234446848d0119f233c46748ce119b233446648cc1197232c46548ca1193)) else (if page<75 then (if page<74 then 0x24244844908120f241c4834906120b241448249041207240c481490212032404480490011ff23fc47f48fe11fb23f447e48fc11f723ec47d48fa11f323e447c48f811ef23dc47b48f611eb23d447a48f411e723cc47948f211e323c447848f011df23bc47748ee11db23b447648ec11d723ac47548ea11d3 else 0x24a8494c929125124a0493c927124d2498492c9251249248e49189229244248649089209240247e48f891e923c247648e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228244c4894912122324444884910121f243c487490e121b2434486490c1217242c485490a1213) else (if page<76 then 0x25264a489489290251e4a38946928c25164a289449288250e4a18942928425064a08940928024fe49f893e927c24f649e893c927824ee49d893a927424e649c8938126f24dc49b4936126b24d449a4cca926824ce4998932926424c64988930926024be497892e925c24b465b492c925824ae663092b1255 else 0x25a64b4896892d0259e4b3896692cc25964b2896492c8258e4b1896292c425864b0896092c0257e4af895e92bc25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0253e4a7894e929c25364a6894c9298252e4a5894a9294))))) else (if page<90 then (if page<83 then (if page<80 then (if page<78 then 0x26244c44988130f261c4c34986130b26144c249841307260c4c14982197726064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d4 else (if page<79 then 0x269c4d349a6134b26944d24c9b99532690660c9a39346268a4d109a19342268264fc9a0133f267c4cf499e133b26744ce499c1337266c4cd499a199a26664cc89989330265e4cb8996932c26564ca89949328264e4c98992132326444c84990131f263c4c7498e131b26344c6498c1317262c4c5498a1313 else 0x27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c26d64da89b4936826cc4d94cad136426c64d889b0936026be4d789ae935c26b64d689ac935826ae4d58ca8999426aa652c9aa135326a44d449a8134f)) else (if page<81 then 0x278e4f189e293c427864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e66cc9d713ad33464eb09d593aa27524ea09d393a6274a4e909d193a227424e809cf939e273a4e709cd939a27324e609cb9396272a4e509c9939227224e409c79993271c65b89c6938c else (if page<82 then 0x280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c44f849f013df27bc4f749ee13db27b44f649ec13d727ac4f549ea13d327a44f449e813cf32864f389e693cc27964f289e493c8 else 0x288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407))) else (if page<86 then (if page<84 then 0x290a45d8a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447 else (if page<85 then 0x2988530ca6114c1298052fca5f14bd297852e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5099ab2940527ca4f149d293852eca4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486 else 0x2a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c5)) else (if page<88 then (if page<87 then 0x2a865508aa0153f2a7c54f4a9e153b2a7454e4ca715382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8cd795292a506514a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca831505 else 0x2b08560cac115812b0055fcabf157d2af855ecabd15792af06620abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa29544) else (if page<89 then 0x2b845704ae015bf2b7c56f4ade19822b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e563877d958d2b18562cac515892b10561cac31585 else 0x2c0057fc2ed95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae799582b9c5734ae615cb2b945724ae415c72b8c5714ae215c3)))) else (if page<96 then (if page<93 then (if page<91 then 0x2c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b029604327c580cb011601 else (if page<92 then 0x2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc259804a50a082cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b209640 else 0x2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0066c8b3f967e)) else (if page<94 then 0x2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd else (if page<95 then 0x2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd else 0x2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d))) else (if page<99 then (if page<97 then 0x2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d else (if page<98 then 0x2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd else 0x307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd)) else (if page<101 then (if page<100 then 0x30f861ecc3d187930f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d else 0x317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d) else (if page<102 then 0x31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd else 0x1930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918322e6458c8a991432266448c889910321e6438c86990c32166428c849908320e6418c82990432066408caf1901320063fcc7f18fd))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 53, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6581) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6449, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank57648) j)) : ∀ i<6581, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
