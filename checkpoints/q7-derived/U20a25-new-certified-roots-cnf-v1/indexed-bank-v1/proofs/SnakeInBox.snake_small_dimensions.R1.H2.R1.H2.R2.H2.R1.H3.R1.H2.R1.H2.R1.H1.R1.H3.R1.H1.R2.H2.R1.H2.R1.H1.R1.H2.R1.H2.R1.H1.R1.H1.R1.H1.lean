import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
    let pair : Nat × Nat := if page<104 then (if page<52 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then (0x2b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c190403019d2f32a90b0c04442114090332ad01a31806021d1c0804042a05201d0e0403c8041c09100c060201b331a101fc0321204311100807380c032f8501eb04400c307f090107201f0c03019d5b2eab02bb552b4020080501c3041910040401f630e601c0160a09070f0803019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d0704042a03061201020c07031b02a201d920010f040b080336fb182403090309070201b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050303b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d060335d802063505051702060838080f03071714110330f948496f09010211080301b55b34ed1112130b0d080302bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020535ad01971c0d04060e070501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d080131be018602010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d11b010209040c080101c0201c030905011868601807090305073f01050c0137a401025b200183051305020402040300,585) else (if page<2 then (0x19d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b601410710060302ea33a54b1c072317070f090204b3328804082f1808110805049d329c020427281207100904019d31a801e802080707090f09031c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020133a10204640c050332a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e070301872f34bb0264071110080501cf140d030531b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e003071b028301ce1210010707080301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf051c010e11300b0236d7032404282506023484671040392f060333c609073048070a070b0d120e0c0304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e050202a531ab18083d0c2a0c220904318a018040200404318a0180411f1805032eea1b02bb166a40200704028f01cc31d21d192a06082f201110180d02070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d03150702018732e718686018070908072e130c0202d131e128125c020830080401c02018071103050700,575) else (0x2e9019d32d11f110f07030710010e0c02019f1c440303019f300c24040334e825020432ff506b20051f060303c51b020437241b0a0e0c060301c0201c03040301e11c02041c0e1b010205033a03d61a02010c060201fc030309040204b52ebc1c03a90188050301c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301b632f5306e3a0504019f2138030401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803378a010603c0010603bc042510040331863b040801991c0c030c090101c020100304019f2127090f05030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f100c050208010233e5091728030185060331c6041721070f79070333e50642030e7706033c01031c01030c01032f8502b301e11e080408070103db2fb103a3105420180702110e050c140b0d070230a40482120e150806021b02bb1601b119100f070330fa01b60c36070901060809030a09080305039b3a080715030507080106010103ac328a081f0907180811260a0233d973450107071f070230da3878082807110719090404b3328804081f101808110904049d329c0204081f10200a07101605050e00,530))) else (if page<4 then (0x801020410020133cd0411076e18020242090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a040109021809020f038507211c050509150902623707071a1a02040121020f0c010201f72f8502b3206001870702319368184057050233a75717024705022d2f33f1026319060433fe090e030501a70a0707020f060334b30198020535b219010e040301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a01818030433ef0f020634e24f01190f083007025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0a100f11270a023192743b18040432c51b03cd0214100807191f0a0236e605300f1c050233fb300801c7040301af0848030301e333c620205009112e080301cf210b042005035a33de205137050434a601b730030401c0271803035b019d329b7c040401f83291473f040401b5019d32d8073811060332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040401c03008030401c1300707040336f22d0b04180502018732ff38019f09110e08210903019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a1708032f8502bb01c1030636ff010806191006036001900f091820010f080333b62f091728034620080502bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050301c1061910010e0c050800,570) else (if page<5 then (0x2008781f040301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e121e040236d70711112e05032d33fb01b7030533fb42025a19050533f9300186013018060301c00120030410570a4f270a0e070334b3774903042d35ae45030401c038020436a05f210707050301c039020401f1070106040301b22317030401c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a2003040187339d021c124e041b070a190b04018e1130030501b718020533b1018e30110405018e320f1217050336de24190a0404019b1c0c1904010512080302ff30f93101970405019f18380304018e322f030401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18040436e3380505120106070204872f8503ea0c38050336f60c142404032d3488716c020a070c0803028e34e80722180304070237820c2c0202050236ff201803030114070102a5328804082f202907022f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b10050900,543) else (0x2a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030432fd28580827050433df01f8020501c01f0811040330fc019008292f050402850804032d050403860d01021906071108090302e9019d32e0091b0c07020107070b0202a301af301a040331a93001873a04042d33f901df12080624070101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e13080236da28020603a024020636fa081904060e1f070102d107020708380b0204084f0b03318604374504082f202109022d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060331850185241802021c0401170a02019d5b30e672020c2f180f0a0a0302eb33ec03300c0a07100802318a018040200f05035c02fd31d9780f19170a0e0903328a0e180e0c171107091b0a01318a01801f2216221a070136de180c0c2c050236e313090314050301bb140c240402000636eb3c0204038c0c350c03100602038c0441060e07060236da250335040303ad0403082d050301c708111c0318060133d160100309062f070236de241a03140916070101c0201c0304039538040612030315080131b8019f181804030189018734c80206061711080331bd1b028301c9020c1c07043001cf12120c30060201e0130c032d050232fd28580f202814050800,573)))) else (if page<9 then (if page<7 then (0x33d4371803032f8502b30180400f083c070101c0070709091f11070811500b02432d32900a1e37210702328908182f2108103b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e940412806022fac028c183f18110e321808330b0131b87a060859050201f92f8503b337040303db31d45b09082f2a07023293441b12040233ce06084f04035a31952020210f30070333ce010631b87a0640170a060231b86f0b0e1f3109070204872f8602e940040431b837202069013207012ef002cb07071a040c2f0909162109110e022e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d090133841f09074011082f20102c0b012e019d31a93030081878080230b71b02ff4c0601080938090201f730cf018010313706022f853f02fc03053192740c2f04040c0c041804032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090201cb31a93030206711070231f320700804024331d9021c1f061a0a072b0a0101805b150c030917070236da301d0328050103ad30ce3017100801a0070230a502f160123e0502019d2f8602d3370709212027090332f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c20060234f10807051b05021f01402830050332f003a64107142406032f8502b30180030531b87a064017050331b80180400116050301b7280818040234970807110f050201c11e02042e33e77c0417050401ef010701bd2001b61a0807120e080230a402f10179300503019d30f12030501f08191f062b0b0331d601ea6901af190724050800,625) else (if page<8 then (0x32df02db16422819060202f63d380952050101b42d5a2f338c08403d06510a01338e08085428050202ba33bd145324050236da180409035006012e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090133a31812025a18040849090132f3041d137b050236da15020433af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336e31309030805022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012806022d34b2042054111f070236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f10150338060333a34f0c10180502028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de010503941d07030336da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c010304040202349511020240050136e3080403040333d9770d060121060203a4180403113f060131ca2907107005022ebb02a7287c0408100f30090201cc31b850121806082f080331e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a0180083817050201f92f8502b301804f050331bc02ec2020490128083c050a00,537) else (0x334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120102d24010280601050406220a0101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111050102d75028060105040612100a014d0e25020502020f03100a02338c048a020f07050407050e0a011001d0100e04061001d01707010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120c030201de020e020d0504080210260201c601090608030d0f0b1024020206110031c204052801c3050104872eea1c03a9019c05012d30fc02b3423e01930601338e080302035478070133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e1042d0403048931a6600c2f0502318601800c1304032ef1029544201807030c0d1c0a0235a9083851040335d5404504080f5c070132f326020c670953070102b343020402db1b3d41040201b632fc2040182252050800,568))) else (if page<11 then (if page<10 then (0x1c020020501c11f10030432ac3050018404090f0f080330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe1007110403348707070a040433fe1702062c5b32ff01e00e0208073f090234b37e3a0107071f07025b028d2eef02b3423e40210804028f2eef03b340041d1716080201c0011f18040401c02117070403018e3217220404018e32201801060f020809001e01030e0103060240030102a301c11e19072206013e01030e0103060220030102b201c30c111f050201c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d060101c0200717010e0a07013801021801020801023e01031e01030e020803010401011e0102300103101002020e0102380103180103080802030133fe1903050741060233fb42027c30080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0c0335b10a130507300f0201070a0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d21920070413010181060900,462) else (0x32d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060201895b30fc02cd041a60031c090f290c0333d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e001170102041107012d32eb018e2f3b077f0807050d0f0c01338d03944f1e120e13070201b22c040e050e060201c0201807040301e0180304030e060131bc03ee112c040f06045a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a10080e0220190b04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060131d903ca07210f38060201d7190f03023306025b019d2f8603a32f3f060330e002cb20510f0729070230a102bb01c00f210503019d5a2eac02bb01c0160a1008030199040b21041d060436d70108039101086001900f091f1a0f0f080201c0011f030532dc01c0160a10010e070201af141d1003050302eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a060201895b30fc02cd1e064218031c073a0708090f010a290609060516070201c020100f0306060101ac29040803041d070230e60180402010140602019f28082104042d31fd018e11411e010925410a055b32dd4f0a110904122631100f0504080f00,622)) else (if page<12 then (0x35a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b0602029033cb7c072105052d33a95001a80711100f110f0a02039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c0030533ef071130040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b032d33a95001a807210f20080333ae297738040433ae2901882718050335ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a70e23030501af30020607051c0f081106044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027110405180703020c0807070333d47a4a030401b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c14210602049d2f9d02ff02040834041c05170b022eea1b02bb166a1f41070330a102bb0180402010060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a0134880180570a18170601328a183f0a071102150801019d5a30df58683f11080800,558) else (0x33fe3a020401c0270a030401b70930010e050334a601af1127110718070201f00807030213060235901d04387f0702180f090201b70c1e1e0807060131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad02040847050210100202180840030120023e030138082003012d31f11302b4110f121806080a5e0c03400103041c0240203e060308021e030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e0301083802022018020230100202300103100808030101c0201008070501400103200206030120100f077d04060131b108473f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070133fe10090f040301e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d050232f701940f0c050c30070136d70711020c020807122f080b00,462))))) else (if page<19 then (if page<16 then (if page<14 then (0x33b0010132bd010104a601010492010136b867020130010124010122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b02002ef002d13207230204081f17024e0c0132dc50301f283f060103860d0102023330070131f3203737032d060131f3120e78040231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c02225004040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a70811060336ef1008071108060333a7019102042d33f901df0305339f3801a7030535b129020501c01f020536ef1008071207071f080101af121e120e050330bd02b81e01402841070401af30081107051a07013192740c1f10311016080133fe170a0730050201e0130507052b060233ef0f1908071917070230a403e3380710050201c0012e030432f004b7020536ef380709040301c0330507040235af722909040536fb041724040f060102bf01af30200a080d07012f8602b27709404406024330df7a064f110117080301f90c33090107070203040c0b0201c12e0907050a060133ef0f190f191f060234a601af11271818070a0800,466) else (if page<15 then (0x33d1600b120b0502027e6010020d0603018060100c03050302bd60120306028e01801f020a020109080232d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b02403641009020405170a0236e60c241421050103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad010603a5010603a00106039d01060398300c0309050202fd31d3018104081a1d110203180b01542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060130e11c02d2019f031a1c03040d0a0133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090135f6018023021d02070206090201c020100f03020c070036c6010134e30b0200,526) else (0x180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010907022f864503c7041a010306080201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e0c0800,434))) else (if page<17 then (0x30a20390030710046e060a0e0a0131e1010431c320200185040231ad0c7403020c0a6a030231f920018303032eef03aa087b04032ef002ca2028180713070403bb0a68030301c0201f03020c06011731c2202066200b070131e110019903022eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331cc200f091a6a060301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a0108010201bd4101180401201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0e0b00,409) else (if page<18 then (0x2a5328a480f0504081003090232d001db10120403379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902019f300206120e0a18040302060202040408030101bd12111f0905060101bb14111f090311070030a302da40080199050131ef400191030132af010331d94002032eef038a20080189050131e601025b31b902022dfe03ad020c018005012f851a0380081f050231d3250b151b040f7a08010382200b0213050231ad3f017904012f8501bb01af141d280602318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac03ad022b040203ad020c1f6105012eef02ea404604022eef03aa083e4b050101e0100f03023c060101e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a27050132ae01801f08194808200801038a10086f0c050301c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd09681804023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11100800,532) else (0x32a93737030334ab0104019d3390020432fa010432a967070920050131bd1b02cd047a0e010908300a0235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e06025b30a302d2081603176038090233fe102018040234e90103400103100103019d339702043381010432910186020408783e090805020206020201c0300b030304041803012fe13001c0030c09180f0910085f1009170f010f0919110f050336f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090232bd61020c09085a061f0504380c0232bb7010124e1f09013709020180600718051329070202ff2d2eac02cf0c10601f07201a0b026e2f8502bb6858050402a13220071701153a20090302a5328604480f090810080233fe21020536ef180f18040302e9019d5b3285091816110803309f01a90f300a0e060330b61801a83f0a0806090f090132dc01af180f0a11060240010320020e030132d05c643e0d0501338b394744040201c00f020601c10e3003061b0602338b01802011040430df03d10408070c060236eb3c030907050220040c110400,489)))) else (if page<22 then (if page<20 then (0xc3303020406020c040c0a01038c0441060e07060250741c1f030e20100f0a27241c0d0336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080301e00b0218041405070333af01fc020a14247e031b0102090c0136e339031404030395380402120907070131860180041b221a0522080201c0201c0303060601028e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090231a769772010050201e32d34c7071148060360019b042216210707024028170505180605080101be1d021c010207070201c02018070302140700368f0101018001012ed41c038a5060050104892fd901c91f0c05070f1a19274f0c011b02d1018903031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080132ac245b2008194926080133c401032e3380061277050233cd010333ae4f020333980104329118020406123740040233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d637370920110700,499) else (if page<21 then (0x1bd061d1e010207070101c0201e030403aa1d030912010504080132f901b221030334e807221807031607000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e01011001013808020104020603013288127103023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0132ef01020c212010160412140803410e01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d4010503a10105039137020432fc7d033404045e019101f807050c2c070407061b1c040401c30402180414060236e3390301130502039535030404040395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a090507022d31ba4e01f101af3d0408070203100c0132ac245c5f081a070107100a020c330302020202060c040c140c00,445) else (0x80102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070235901b7e07071a1a07080301804d022f04044001883601051c1e060418600b05018040380601051c07014201b60711012906010e0902754b0d280a050108080232f11b03d21230070713080101804038030401804137030401a907030e2a07060301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040336fc010701be0107241d030912050301bd12110f0f0109160800,436))) else (if page<24 then (if page<23 then (0x2f851a02d0091b01a506012f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030230a3038a02022505022eef03902303022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a201004022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a307700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f1907012f85028b43250b370e083f0306080c020f1012060742060330fa5f2020213f0a0718090130a303a317086110060131e120018503023288010431db047c030201f7319f38060e70060231df40037a0403401073030301c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f06002012040170300,514) else (0x32be0e0377392706012ef003a33737040232c40180402707050232ac01b0103f030202210801329118020333ae0612030333b80e6f0302400102082002012f8602b201c10e111f0601348818103060050334ab08701f2a050201ff050d1e12050201a0070a0720050330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020134a2202001801018060102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f3104025001a807121e20060201872d31bc03a6483818070210010230a402db01c0030335bc03072a040330fe03d2410807050232c401e70a08061006010830481f07120f070132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f030320200202201808030130a102bb01801f104106025b30fc01eb01806001021c11090330a201eb018018481f050c0803018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f111008022f8602a3101c018b1d2b0907090101804f260a05130602028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d01190700,532)) else (if page<25 then (0x36dd0105039f010503920105038f0105038b3c03091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e03040434c9033f02011b03031a090033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070130a502d2083f50050201fb0411074805010232cf01f807110e06025a33d77908100741070134af1301870302028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c03015b30fc02f1423e01053b080101f80106121e0502348101042f33d4019a03032001030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040234c2087803030851271f040232f70187161a0402590e20030302ea33bc1f310718060234b377221628190600,437) else (0x401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c0202030102b001c00204018040201e04024331dc020431df40020431bc207d03030180403c0303018060020401c0201c0303200c020e02011b070004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b1c02011130060134d43503211a0500,420)))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then (0x20010304023e030134d66b0407390501200103040838030120010304100202020e02020808300301038c0b060605202407014001020420020133cd7c010b08301f070136d703221d031e0601028b01c718201113060131ce01bd0a4651121107011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f1468040230e203ee11074205020180601f060b310602338f6030072a0502038d0242030436d8023f030418060236d7251d0e1105022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a242060810060608700901442eac03a31027163f070101e01c03030638060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271021c070003af0102202002023c01031c0402023e01031e010302020180030120010201fe01090813401b0700,440) else (if page<28 then (0x18001015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c020208083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d23070201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f0303202002030132bd6f20044d1f093808020180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb018042060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101c03f020501fe0105040810060134b1100f0301039023084f20031e07000180010134e801032d33ad01fc0c03444c07031c0440030103f03e1d0300,478) else (0x318a6f200305318a018708022f200602318a01800806331f0602432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e040433b301ff21213610300505170a0135f7630c10061d030a11090132e102c908018841050230a102bb01802f18050330e60180063d0419060235af3c473804032d34e347030530060301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f30040402a532860408400f09070334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030634a5047720040601c31c20030605030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c5738200a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070201c10e3005050e090701308501f601f1182711070504200a00,574))) else (if page<30 then (0x3288043703032eef03bb020432880c0204328c010561082f0303202020030102b1261903050c03140a030c09080803019d309101c046030770070234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c02020808100301133810700402338408470908471907080101da01f00f090137070206210a0002e9019d329118101860070132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f401107203909015f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f09013709010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101b543319742021c3007032d33e960220e0706020180601f0a080629070132d903fe0f030d06030909260a01018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c070130c0743b141d07180a4c090235f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a200900,560) else (if page<31 then (0x4302a50915202202090d0902270414180a66060131c3302047040232b80103432eac03b303032eef02f043030333ae2802032eef0390230303028f31c1180b2d113707022f850104712dfe03bb03032eef02f04b03032eef03900204052b0203328a01042eef03b3020430a402f043030428082f030231e40718050c2d060203b101041028020231f0054a0a040340031518030726070203c40103383b0203254002010180023e03010180010320043c030101800802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328801050204084f040231ef200a1b0312060304080f200a1b03080a090332b80908460402404002022f850104432eac03ea030330a3039a08482020210700,379) else (0x3a20106039e0106039b010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d080403603030300107070326090001800101500101044002011801011401010e01014008020108040321019b05022d34a107111020018f07023c010238080202040425030033a74f0d071031060135ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060234d80a06110f090f070202cd3e050330050401b70a260a0e050231c2027701051c1d11080301af12020501b70a300707050235aa1237030434c90f053408010605080101c0300807030224070001c03f0307040302ca4302043f03010607018f06010180010102d0182a0678050132fd40080b020c06022ef01902b12821071709080232b801037131b102032eef02f04303032eef039023086f050102f310020d0207086d0801018b01c01827180504270414180967210700,450)))) else (if page<35 then (if page<33 then (0x32ec3f050507100103025f130b0133b209710303370920510612060107051c170a1e080a500f0a0130c702b30130070184060233ad0704057b050233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0131fe01c828010e090315160a080b0132cf30100183040233977902026f32aa20590605012f31e030100185050232d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f05027032a0043b0408074904140a0230100202300e0202380802023801030801f702051a082707030806020301030c212001270600432ce70180030136e1050a180623060136e10806012120260700,419) else (if page<34 then (0x100206030133d9018a2e0b04024001031004020236eb042711030429070035b1102001a1040130a102da40030230a302da30030331d702f5021310050233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e70502041607056c0a0133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080132ec3f0604170f02670801339001c00f210f0366070130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a096009013288380401050203190c015f0b0133c6225e030101e15b7131f01008081031070809400d01329010043d093f060101f008020506020703023c06015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f02050609020501f80703021c20060132fa310a1307045819080132fd4071030232911868030201b433c30c04590502019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa1076030232a302046d13280600,494) else (0x33cf0870100807073108012d31d701d201f90621060234af020c6407070218080235a307070c0e2f060135a30721012e050135e301032d35b8020301e334de020334860103358c010433d70187020310010335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee0830040233d41f180303308803ee08102005022d33a901f807051c060335aa08091017180601319c435f0302400102081002015c2d33a90180780a023c080201b632f134480721060333cb04086a061018200f090130ce018f100216093107022d33a901f80721050301f807120f040334d231780e0e0c21070201f80106210f12060234a57e0721040435a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e7070841050230a402a301af301905022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400206290400,472))) else (if page<37 then (if page<36 then (0x1f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e3584080187040233a7010302be32f408285f050235b2721d030235d3010334d001035c018734ce030333f6010334b301045d34b1020433d701040377020301b633a54f10040234b3010433cf087e030335aa070903022d35b0020334d8010333fe010331d90187020334dd0182020308010335b1010434a901860108040233a102913058040301e334ce090740050110010308023e030110010308043c030132ac018047183805012ef003bb0a0d1e32060132bb0718030333ef0106018732cf01f80711070731290900,412) else (0x319001a20e103f0505070234a77c07080918180107300a00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00f020401fe01091820050132be02087d040231d76b3f030232c2142b0c0401338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f01802c0400,374)) else (if page<38 then (0x339f1d1040110f09070201f00f03020438060132ac0180471831050132e102d10711090404301f1011300c0101f00f03021c050232f37c010e04042d33b101f1020c05040192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e2807022ef102a138080f21070f29090332f37c010e1018060231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201e332d701f00f0a1806070201f00f0c18041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f040234a5021b682117060201ff030607040401ff030904110f060202e833f60810180811070132f10e224e220e12070201885832f10e224e22110f0e0a0103db31d260063720050c080101f730e1019f0838110f092e0a0a012f86028a019f08191f29070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607021c028a01c12e1305040180403f03020408070132840f280742050232e15201ff212136103a080201f731e1091b0420283019090235aa080801b0040335ad023c7f04034330b701a2021c050431907f20081905042f9f01f1651d071e080a080530b85868170a1e1101073f0a03018041023c04030e0901090e0f0a07300900,618) else (0x2dfe02ea2020040302ea20190730050230a302f04b030330a303902b1f0402019d018831b0030431fa17101018050233c622154004011004020202023c03011008020202060202040438030131c201890f30040130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070201bb440908101b060234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050101800103400808030134a220204838050301f9328f0302050e031509281f0a06310e0031bb0304080903110c0801900a0131c2310f0189040131f3120e780401018858338e10401150300800,444))))) else (if page<45 then (if page<42 then (if page<40 then (0x7a01b71b230a050401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a100a030302040105020a060a090305040105020a060109560a02071127030205070722470a023e01b70a07070907120e1110180a0d01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb018d02200e3b07080201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183740310500,526) else (if page<41 then (0x404020130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c060020634881810306920060201f8030413020a02041c01370b0004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060231b601f80303120d060232f94307090763060101c335060121050201c0380601051c0602019d309b01bd041c21060431b601c3390212050301b706380a040401c03807030402b118040311060601110903019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f51506010f060231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f060102b2232005110603070a560a016b01f50a0e03010f0c54090102e70707070310060302cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b060201f80711112007072208024201b60711111f01111f0902018701a60f08200a07070a180a0201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f070710050302b803152a040501cb38071704043c01071e21070704053f070304090712070201b718260a210f51360800,541) else (0x39807051a040401f807070a070702041d09012d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f12060132f9550657040211270a0e0907080a460902338c42061f38050271308901a2020c100f30080232f3018308102005023396401918081f060201fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d060201ff0e0a0c040333ef01021f02011a070231b8220e270307050207222f0b0334a20f31482105032d33a901ff080404348821780e0119060334ba4029101805035c2d33a901807818060434a24048030535a3010633ab01072d33a901f807110504019907070a040433ab01ff020633d801857a080910060334a57e07130e050333cd01831809040301e332cf018078180e0217080234a50185180a1605023485018006731e0c14070232f102047837050335aa1818030333e76007190611060335a307020535a406210f040301ff081a0e040335aa0809130c080a0701400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d0702420180360710020f1a080201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a30201960265020c080335901b027c0e050435a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e04370900,549))) else (if page<43 then (0x32a4200180410f0f050c08010230fd02cc06085719070303f17130cd3c1818103f080201b632cf018601084048070415090b015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a070180090140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c2705050710690b013801c705132005050717620a0140010308200202041c6003010402a4021e1d050e155d090102d1070a07200a0e090f0a0a02029f06012e1207071b07090202a62020290601500701071a210707234f070134b30f0840040334b3171030194906012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030132f102047818050235ad020183030335aa103048040335ad018104113105010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b072106022d35a4060819050201b530bd1302ab0940291018090201fb04080910050208105a06200806025b33cf0f2020292607035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f02041d370800,529) else (if page<44 then (0x329b0e67030202f033105704024040020238080201018002060301040101019d31de7a3f013906002c01b531f501970840190741090131bf0450280a3e060131f501882848071031070101f80703020c050231d9780d030301f807060b30050133a748071f040233ef07031504035a34c9020633ef0106018732cf01f80711070722080130a102b301800838050234a20e032f4821060201f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030435a30106110403339e3111710e050301f80705030401ff03020c040301ff060b0303018831bd1b02ce2c08381808090a0333ab01f8070a0710060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a307080b0e050201ff030e030d050235a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07110e02200a0131b80180080633050201e332cf01807b04081a070235aa20204811050301f807050c040335802d0183030501fb04080911050234a24048030401f9020421040318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073005020199071020040233ef071f030301e332cf7a027c07110e110902019d07031e040301ff03110d0f05022e3484018008701018010e11380b00,516) else (0x2f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea401056050131b001d9070907030c0a4c09017c040202020240030135d52020460b35060101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206014c0311110b01020909090101fe011110031a0607016a02140504013c01023e0204030135aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b030801023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101d001fc020141050102ea30c50282011d22391010270a0101807c03030301807e020401fc02012120050131ba081870091816070132ca02022013050131fb18401f0f050101b4019e31d00818395f080709013381067a030232fb40710302019d309101c0490710055b080231e0370918085106070102bf32f07c010c0233043a090001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020030101ff0c101414390600,504)))) else (if page<48 then (if page<46 then (0x56502144005000180010102043c030103f001020404380301040c02020808300301041c20030130a103a20266040240400202023e023f0400592dd90180030101e97e050207171d02010f030901020d09070111130201fe01050408050201fe010c0530050135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c11070134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005015b31d902c901880339060138010132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d040034a2202047010203033509012f33ff0184067203030e080235af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc0303011d050201fc03030618050201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050231d17c7c071110172819240a0301fc01020918011f070101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c090034833b0200,519) else (if page<47 then (0x30108151b071a070201fd0f3005040401c03f03020405030c0c091b07050401fd0f3005020218070201c03f030e040302a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040230f301f92620040501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae1810085005010e3011010906124e08015d01c0011a24070a0b1b09025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a07091809031f05020a0f070a110e0901470c01061220112a460601019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012ed44302b34828202107010f090703020c0f090810400b0233d0110d0317071a02033b0a0233c93f1113043906020110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601039a02060105080404080414400c00,613) else (0x34a7040182030301fb04031e040233ab01ff080217050201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a0710070201990711020e050233cd7c0715040334a77c07070e0c17070101fb0411030301ff05030911050201a011070a040234b3010501e332cf01860277210116080134cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070135af018912030335af0197020401ff180414040201ff0903150f050234e04b027c071e0e0c08012d32ab335301ff0513095710250b0c0131fa1937091f050234a506780718050333d85101930418050233ef070204019e32a929061f050333d10197071104022f8502b301800e32050334a506780e040434a70183071a040301ff0503190f050203d930d90180030531a831080199040301f90611110e08060134b21001800303104828101807060133ef0711101106410700048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a03014302a403043811060204111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e12012ed44202a50f4805023c0e020232fd40080302019d31d10e290b020c076909012ed402e70f41070465400800,520))) else (if page<50 then (if page<49 then (0x41c020208180202101060030132f93d180657050131a937290707092749080101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810493f06015b34b60864023e060103105f04040202023c030134a30e6f08040202060202040438030135d806185f0937060131d240330233050135ab027b030334a50477030333d018061a0a36060335b2050c101d031d0713100a02020e0202040c0202080802022d33e0450183030506022d35aa0302033006012f33ff018a7503010d2b080103d931d95047040235d80677200402021e0202041c0202081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f3039070201b630a102db275019060233cd0c2f410711081f080101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f06022e33fb081006591116080234d00105018732cf01ff11070719070130850386202048050234cc0c0c0c040235af7d0c120818060133d408380302318a01800806320502318a6f20022f05023384500828122e060234a70c70072117410700,493) else (0x6020020210100202100808030101800103200103100404030110100202100e0202180103080802022d328402a708064257070318010308010302060247040033b507090f19100f0a16030d06150d01018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010f0c0411040131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006021d11050210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e60410400,349)) else (if page<51 then (0x1b02d10189030331d86b01ff063b072807031b03cc020c04031b03d109200402081802021b02d1019903031b03cc021c0403101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07015c34af0a403905023384403703034031060228050101f008020506020703021c06013393014039090f060133964045030201e0180703040612060103020c0701338620403906050132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a01802012001020801020210470300,428) else (0x1f00c030301701002020c0202030101f00e020201fc02014b040001f92fae01d61a0f033e160214124a0c000180010101e333d701870302019d31d9503f04025b01b333c6030434aa50221d040235d301032d35a8020333f6010331e17710030232f508780f040233cf06027e040335aa0104038c010433d50277030432fd284f0709050235db01032d35b0020333fe010333cf010432f50187020334dd0182020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820060110010308021e030110010308041c030130fc02d813483f050234f901032f33d47a030302eb2542200402101002021808020233d1010401e333cf019e030333d413018603035b34ce020433e7671f030335bf010434e801045b34e60204348e010433cf0197020434da3037070110060101f801061111050201f80712060a050220010308020e03013680361c0d04012001030804020233e9630c19030c06011b02cc02018c2008490700,371))))))) else (if page<78 then (if page<65 then (if page<58 then (if page<55 then (if page<53 then (0x33cd019f030d04015b34e60407090501200103040808030131d501e0100f410116200802601c020210100202700103100c04030170010915031d050517200f090315030f01018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070132ad1802e5083875060101e7090c0309171c070231fa0201de100216270703031107150309081f0c450a012d31cf4001a01c0606181c090202b510020d0918100c44090102c110020a020141070201e0100c03033e060202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c300a025b33c7030c090c0606030c1124400d0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd02300601181b03d1030218038666030230b71b02ea1057050230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d220501200102040102021002016020044b0400,541) else (if page<54 then (0x20010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101f30d0304020801090c1f0203480d016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b09350340080131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100878030120010310400202083840030101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070120010304020e4d0400,425) else (0x349901850202349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d101890303020457030331d501e0100f41170603100103038666091010050104a001020180010320020e0301018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e02104f0400,371))) else (if page<56 then (0x5b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722070106022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135cd69020235c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f302018003010187328101e007090b0441340901038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d02540500,371) else (if page<57 then (0x2eef02ea20204605012eef01042eac03ad024104012eef02ea40083e050131d940103604012eef1a02e120100f09012c0901020220030118010135af7c0f0c0a050130ff02c9206107180607011c0102319f01fe070833075607031e020403011e01021c04020202025b0300349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f070108021e03010804020202021c030108100202020e0202040c10030160200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c9107821050101f807030e1005012ef01b018801a70f31181020180a0201ff030509070906012f2ec1047c0458060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d41570500,417) else (0x31d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f191007041b02d10103100507041518090f0c03011e0a0737080a0702011e05020b150a10050a0901270d0134c20103135a020230a402cf1b060a10041d0515260b0118039a4d021d050135ab0d12090803111c24090235ab0e1109081401041701090810021c0f0130e31b6b01e003250830261a0a0130fc02d31868040233950161030201e333ed01035e050235c109373118050134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060135ca67070108090601045a20030335ca6e0c020460060001800101040418030108081003016020025f040001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b06026020020234cc010301f931e1280305090b0703041c0403011c03eb0202018001032001032eea03e7051902025d070035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e5b0600,494)))) else (if page<61 then (if page<59 then (0x33d41302025b34dd120180040101e01f020603011107030204087009011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020121171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e001270404300702018601ff06030f29060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080201020b1109080f0a0710400b0131e901e028030602b00e1109040430070302b00e011009040b29013f0a010201fd050705020529023e0a0102ad0c130903080c24080231e901e01f0908012f070301e00f10090b2d060302b00e011009020d070401e01f090b042906030f02a10e030905070208220e030c0231e901e0280831023d070101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c08180622050231d72e02a40b0604040614200e380c0102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f0702080907064002083108011f03020c121e0109082e0a0101a91f060b33112c070132ef0102150e0208072009162a0c0132b101be2317071106021f0302043807030e2809015b33c7180a0202030a04200a0334aa38182204020711070c050711181909021f050c03071f0908010e0a181827600a00,604) else (if page<60 then (0x2650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c04025d34b10c740a0264070031c2019802010386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301043c0202083802021030400301338e183038040120230e07090109050a260a0101b534a5047720050102021c030135ab027b08040202060202040418030102e9019d329118370502280102020e0202040c0202080810030131c201890f6104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af130180600400,341) else (0x180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4602026d0c0033d1010301e333cf08018704010180010102bd32fd020301e32b33a408285f0601019d31d93003032e01e033ac28203f0601019d32890f2030050133d70277030233a7010332d451020332fa2b4f10040108020e03010804020202020c030101e333cf0187030233cf050182030232fa2b57030201e32b33d44f04030808020234ab0186020335aa010403940701080401100402020202046904006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102080802020602020131a101fc01021804021e410f0901670d0001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c0408030104020a0208680402020e0a020c0102080802020404650300,394))) else (if page<63 then (if page<62 then (0x273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f6204028040135ad01042d35ab027b10050102020c03012eab02f012400f09060135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040101e333ce1079040134af020a0274050131c21f0169040130ff01f001132319013f08013591010335b1010433ce10020334b109400302359301045d34b8202039050135ba60020201e333de401920050134a9087803025b34ba71030235a920020432eb0e122049050235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c0301040408030101b333d40240160502020e026f0400,420) else (0x2ff330d103505011b02da20401705011b01b201bf110f0a100f0a0d7a0b000180010101e133ad0f04085c06011c03c9020232e1038b3e030232e1018a01c00f58081008080102020479040035b00102358701022d358502022f3583020234ab0102018934a9020203ac31d90180030101b633cf067a040101e333e60701035e060101895a33de20040230fc02ea07011051060131a202a5030418180849080101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b11044009015c2d5a33ca0c040527070307380c0134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e1008013395201110120f78070001800101020602770400018001012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040101f72f8501b301cf11180726080108010104730200,457)) else (if page<64 then (0x2d34da120707090f07020117020f0828060309030418081117070301e9070907080b060101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020119072018040201c020100f040201c02018030301c030020401e0100807030186060001800181020030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050103852d133f7a0500,468) else (0x19f0a3003050289010730a901087901c02e020807060301f10703042105020804030d090204251c09020a350505070709011709020f0402b70a040305072c150a022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c00137030401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f0807083008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f090810060401c00f120f0f0503019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a020b0c2f0703041d040101870a0033e6010133b801012eef02f055030133c707110e02203207012eef039d022604012eef02da400823050101c0300807040201c0010538060121040102cb26190908101a07013f050507110613070101c020180711050102d811090f201806022ef002cb2619091806031c010702d81a0f110807090f0b01860a00,537))))) else (if page<71 then (if page<68 then (if page<66 then (0x1e01030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af181910040422070818090f060332fa29080a0e10080703200b0507030503070801019f1031030501c020020501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e080201c1030b0d09020208070d340b025f019907110406019907070a100f11300802010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a06042d32fb020732a101c00206018801b60a300807210101870900,485) else (if page<67 then (0xf05230305190f20030401913f0a03050707310307050504060e030407090f1907090f070201c31a020501bd0a160a180503019f1038030401af1120070a050301c0200717010e0602028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f300503018d0401cb0424050331d0281703071e060301af121f0304180217030409100f08110504281703070717060302ac2237030402d90820030509100f110810060402e120070305308a01c02804030907070302ca20410304100f39030402ca46030711050412200706040308019f102024050402ca49020501d70a1a04040302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a0906330503038902081a040305070201ac1029081705030a08010a080602080709081a0203090c022002010f0c01020904090a0138010201c03806010523060220200202180102300103101002020801023e010301c03f050425020801870800,479) else (0x20200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a070703029d08081512020902010301210c0201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e06021b01a201af080a100f0704081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d100f0a01870a00,509))) else (if page<69 then (0x73012030501cd01db02060e10019f3b070707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c0010633c907210f0405100801061205041e01a20137040502b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c901061001b038030501e901061001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301c033020401b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e050401c2272103052101fd020903130220051701060c0201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a0502120901301001870300,414) else (if page<70 then (0x2e2d32f901df0405338701d00205019f29020501c31c110304030c0c092004080703070402a5030701c107073b04042d32f901df03050a0e02080712060401c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e230602080d100f2005030117020807081807032d32f901df030501af30020502ab1802080a0e020807190707035b31f8087901b73304020906031f0c0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f010417011807010c10030503042c070232f002070509110703130a130b020804215401a801020b1120070307070c16100101c020020501d7091e010513060101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602019f180c14280502050306010f0f0b071e09021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e05032d32fb01c038040402c9070829040432a101df19030401c031020502d9210707101201870700,491) else (0x1c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c030903030204090101a7013711031c060202c9102f09070f0602318e0d1a0a0e0a0e0703018d0401bc04120a04100b070a0201980401a403101904060207090f0304020188100001e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060134a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b07012d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060201f709190f0818060231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e12050301b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb01df1108072201870800,521)))) else (if page<74 then (if page<72 then (0x2d32f901c00305018801b60a31040401c50106019f291207072106012d32d901e007090b0422080201a71a0807031f1f070101b7280818040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a080609060202b13f030e0703060702182703020c07050418090101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908032f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050301bf1001b0102f050402b401071001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c9102f030501a201b20e310e050502c42807030d050301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f070201bb019609111f020f10010e0a02308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a010401ab020208291b0703019f2808210404019f1031030501c00106020b01091820060501c31d10030401e308050f030601880700,580) else (if page<73 then (0x2d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c9270304080403210318060301e130be02e80f020f06037901e702080e180602029107090f191006030e2908030213090f080202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b000201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c0301103002022010020238081003014004020202020c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050140010320040401890400328101d10f1004050403090403050741080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e06020233c707050c0e060b050c300b0130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c029050208072101880a00,459) else (0x1c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b020401bb0c1424040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401db21020501e01c03030608060101c020010f010e05070101c020100f040301cf1810080302018c0700018b010031a502a50e02023330070102a6070315021902082d090102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c02220401318e01f90e020807200702030c18090318060201e130f602b0080711060202b1070831090e060202bb37020402e3070908040202be1e020407240c030402bd01070289100807040401fc031503090f041908030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c0806032d31f202b8030e2a0707071f0a0102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102b202410509021210080102c9100f190710060202bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a0709070f018a0b00,516))) else (if page<76 then (if page<75 then (0x19f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e0110b0309060201e0100c0303063807010402a606022e0504032b01ff060c0f1502052e0a0102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301bb0c191c0311018c0700,408) else (0x1c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050102a70c103003020c030d090101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030120010310010302043c03014001021001020220020101c01f110f051d06010818020101fe01091b040240010320010302040c030120080202040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001cf0e21040501b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e161e010908018e0a00,453)) else (if page<77 then (0x19d31f62a0303100103019d32970908040233c90718180404018901b532fa11090f19070331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100f04042f8502e3100305071910080201c03f0505080f0f070140010320020e0301050407200a1a0602030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f3003022306021018020230bc02be12030732fa0a0806020f2007032f8502f3270810050201fb04030d040240010320010301c0201908040202d9211703031001b01028070907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e03130702328302ec12020705060101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a2101900600,452) else (0x2b1010602ad18040311300601030c190308040d280801142501fb04020f27020503230b0102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102cd1721030302d5201807040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803015b34a40c0c041808030609020504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d3290070920050101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c030101ff090310251b06012fd81b4f01fd020903090c20130b0240081801910400,446)))))) else (if page<91 then (if page<84 then (if page<81 then (if page<79 then (0x380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a38060201bd061d031b0503241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e030402d61d02010912010504090102b70318071105030f02ab041404060b032d09020705160601110f1e080201b70c1d180403100f1907030607070202cb2817032104030196080060010108010204400201103002012801012401011e01011001013808020140010304020603013c0102380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4180403113001940700,430) else (if page<80 then (0x820020102b007070a0e23060201f807051d200502021e02012702ab180719070a17080110010232ef07090f072908070232fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020202a8021e1d0a0e03080801338e18020302bd10080729050202cd1b1d030202a8071110190701170802018b01c02602171110070202d9280709070501400103200206030134a6041844040201bb061f011e0502018b0201c03d070406021109024001032004020201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f030204019807002001020801020240020110300201380820030140041c030103c00102081010030133b518080301400103200103020404030120200202201e020238080201970400,446) else (0x1c0402023c01031c0202030101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e4106011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030102b0030407290502338e010332fe10180302338e0612030231f302b007071811060220010308010301b53393020402af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c21220801402001990300,386))) else (if page<82 then (0x420020101ff041e1a061e060101f90309020c0c04290802100102030c0918031d0310080102c3101904060e060202a4301d0309070601202004030160019c03211d041b070260019c0328280d060201bb06200304018101c11d03160503070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101b001bb20030201e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c0402019b0400,448) else (if page<83 then (0x3060718080302040803018b01ff060308050201c11e2005050710070102d207110719050321171803024e01fd3f05130502018b01c31c2011050304070928030e060302b10a3503070502070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02030102cf031d031b01019f070001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c06010303220311050202b41c030809270601019c040709110b0c2408014020019d0300,422) else (0x2b445020202c03d020302cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090101c0012f0107070602010e09181908060301c0310701060506013b10029c07070a380702030a0101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f03020408300701018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f030204081001a00800,453)))) else (if page<87 then (if page<85 then (0x40010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050302b30a022e040434a30e01050616180807090201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102bf450301a50400,374) else (if page<86 then (0x2be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e060102b007071107042d07012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb0708171120080102a80c0c030302bc080403211b060101af010408300202211718030133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090f060102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a0802020e0201291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007090805012e308d02c91f04032e32cc1804020b06030f0c18041905022d32aa028011270a0707080101f00f030207360601a90800,428) else (0x1f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a1710101006011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa01084001a90700,417))) else (if page<89 then (if page<88 then (0x818200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca30070904010206080301020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e080206080a0f0820060101f00f0504191f060101f00f03061b0502030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c09070c0805030c091305030c11070132ef0f050718040c0d08010303090309150603030c0903090c140702030c09030414110c080101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af0800,474) else (0x32ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d0403020418061a050232ab01ff070a07050401ff11010609050301e404180504170a0701083802023e0208030101fe0105011b05030501050c070320070201fe01061c021d060201fe01051c0719060201f901050107110d16080201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d030801400102080201b7030003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c2001b10400,431)) else (if page<90 then (0x4e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c1010601a90702055b31cf01f8010611060402b007070a0e050330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b110701328801c206030513200601b8090006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d01b70800,509) else (0x31cd0401f80304121e070231d101f80708171108070101f50a161a0601c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc03180414050201fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f85010201f72eac0390030102024003010401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08005001fc02014101ba0600,458))))) else (if page<97 then (if page<94 then (if page<92 then (0x10100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c01f808090e0217070131cd01ff040d0b0b15070101ff0301180c050201fc0311130414060101ff0c1c080c01c10600,365) else (if page<93 then (0x181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b70718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e0208030110040401c70400,333) else (0x2d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c03011c02f10202200802020206020204040801d1040001f00f0302041806016b01e01f0302040801d008000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120010304020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc023101cc0600,335))) else (if page<95 then (0x41c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f8060111100501040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c0201d40300,360) else (if page<96 then (0x1e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e10202338901022d358b020334b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e1001dd0400,321) else (0x1f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8080801e90500,301)))) else (if page<100 then (if page<98 then (0x1d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f702990200,278) else (if page<99 then (0x1b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c50200359602c10200,280) else (0x1a40101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f602e10200,280))) else (if page<102 then (if page<101 then (0x1830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a803890200,270) else (0x5401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b10200018803a90200,220)) else (if page<103 then (0x1e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005703d90200,218) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902002b2ff10200152df702001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012103ff0200,259)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6650 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6650, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨6650,0x6c884960f907083681820b60548280120005,25,0x19f91eaa610c30681220b761f18ce88a3433b032b0cef19e229785df0aae0e252e46508843b97872f2a556c4731270⟩,
⟨6650,0x364424b07c83841820b60548280120005,35,0x3d3026a99f91f060104c2199e2063202a865519de08cc17b451819d80f885ee02dc97ba1c8267e8bc3979528445c8caae0e252ab60214cf599d533c0678ccf41305⟩,
⟨6651,0xd7903e41b2099,3,0x5e00a0c1416⟩,
⟨6650,0x24b07c830416c0a9050024010e060,40,0x1d833a40e78f4c1d7c32b0c4719f92e3c6100c219780015437842f681f80b761f18cfd84661c4c674072199d114686760cef17bb33c43b107610e6c1d8067e8aae0e252ab600347419305⟩,
⟨6652,0x1b2212583e41c20c105b82a4140087,18,0x5861179167a5ee843b94bc2f0e5e54b6788e62ab66754cf019e333d050dc5e18c4b⟩,
⟨6653,0xf907483681820b705802a4140040,5,0xbb32b0c5ea8aad8bc3⟩,
⟨6654,0x6eaf6459d0133092c1f80fa07b030416e0a004c01800b00550248080022005,20,0x19835d44d88d0a28fe34f4351052100aa043cc1b0fe233f2191807f03170b76674404281cf⟩,
⟨6653,0x24b07c83041520a0048021c0c0036,59,0x60d40249890098803b026a8ce91e983af8cff167c2dac2834b1919b83364286851a955c1c4a4c145e1916d1cd82cfc3e303170b76021423319d033a24f30bcb01cf19585c78bc00de11c4c556c0fc0e4317580034cfe88762d18676047319de33c43b08bdd8ec433f83a0ccfd0c4b⟩,
⟨6650,0x12583e41820a9050024010e060,43,0x3b06748f4c1d7c6238cfc9840308609b0cfe81cf19585c78bc00de1062e11980fc0e260b7667403e30e4333a22eb0cec19de2f7667887620ec21cd867f05e199fa18965570712955b010a00347419305⟩,
⟨6653,0x66881e00c804c02400e405a02c0124082005,15,0x17426a8f361e9867e418b984308cc16ec60199d0010a4c146021270⟩,
⟨6654,0x6f5f3740f907903a41820b705902a41300900438124082011,21,0x7890504457404d994c01d85ea47ac95861e6e45b4cf119de18083894aad983631220c64042800d⟩,
⟨6655,0x3757ac813f099c1f20f2070836c1820be05e02ec15c0ac05482801200870388104042018,50,0x6b912cd1b084194837964216e65cec8fa9589285c64fc7f49398273e52749d31158211252cc87e05890f101e2424006dc0f061dd0aac955c22da5b3ccef18f833fc11982dd19d233f258406550c041c4a5c8ca11155b2c3a6754cf019e3⟩,
⟨6655,0xdd583e41c20c105882a414009004381c40c0018,61,0xd081d1252cc87e174c0786108836a8d2e050a01fc141073133fe1354ce4961d1d8e5b3cc0989c92a7c54f06220c43167821d4ce899fd1c825df07c199e233bc5e1ccf597952ab82398c1b19f9063211982dd19d233aa6780042800d19543010a110bd433f43894b91955b33c667a07419270⟩,
⟨6656,0xdd583e41c20c105882a41400900438180042018,72,0x1e2809c47878dac2c842dcc75a1589285c66407f4939f293a4e98a471158211252cc87e05890f101e2424006dc0f061dd098296cf302654f06220c432c2021d4ce899fd1c825df07c1978733d65e54473161d1d8e6244c7c19f9063211982dd19d233aa6780042800d19545c8ccf199e81d063d8ccff955c33c46778602142217a867e8712955b⟩,
⟨6657,0xdd5ed3b64210007c83dc1b80db06a033417c0bc05d82dc15209802080dc060020,14,0xa22138c285e4de4cdd99be2d205a20bf1070f2c845914aac9610⟩,
⟨5237,0xdebed3b6439a411883d81d00e106d82f81760b805b82a41400980438124030011,17,0x310b183beca3a87f3209247d483490f0328064a0ca6116d2c200c64042800d⟩,
⟨5237,0x6eac1f20e106082c41520a0048021c0c0018,60,0x2d1258c4bd9870f2c646710cd9147534025d30697073134003d8ccff99fe08cc16e8aac99d233aa4c1451a96cf302627246220c432c2021d4ce899fd1c825df07c199e233bc5e1ccf5979519543010a11172317a80034712955b2ab86780cf199e81d062398b0e8ec733f460d8cfc9270⟩,
⟨2931,0x37560f907083041620a9050024010e060,79,0x35c86c092cd16dc4194837964216e65cec7ea11f521e056189cc142e327e652c7f493a6211252748ac144a296616042c107880f121e0c3ba0106024451d4c7c184333f25564ce919d5339228f051a916d2d9e604ca9f153c1888310cb08087533a267f4720977c1f066788cef178733d65e546550c0428445c8c5ea000d1c4a556caae19e033c667a074188e62c3a3b1ccfd1270⟩,
⟨5237,0xdeb66e840a17006d83041780bb05b828013009004381c80e20680280104060021,11,0x3fa01b6915812ee25d83c48783010a00349830b3c⟩,
⟨5237,0xda76b2334797608003841b60c105f02f01760b7050026012008703901c40d006002c0124082030,36,0x1a103a24a5990fc2e980f0c21106d51a5c0a1403f82820e6251d4c6a9835311e6240c45989100be135418c8466010a0034cea99e033c66788cef0c041c82674459e1270⟩,
⟨4233,0x1f20e106082c41520a0048021c0c0021,66,0xa7a12ad25645f84954164224f83ad08781924320466409cc139f329664a89d31089293a4eaca47144a296643f03c4078933a46754b67953c1888310cb08087533a267f4720977c1f065e1ccf5979519545c8c006955c33c0678ccf408e62c3a3b1c7d00b7330266788cef0c0428442f50cfd0e252ab63a0c7de1305⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨2931,0xf907083041620a9050024010e060,74,0xb369512209447d46af19af32e26500cc6998b33203ad0b9a975e2e9835c86970cb5196636b0030012221120c6c2dd147533e83cd8cf30fa01e982dcc43a8c43188827247de08e62ab20214ce919d533c04c1451a916d2c3a3b1cb67981333a267f4720977c1f066788cef178733d65e546550c0433c667a074194222e462f50cfd000d1c4a556caae1270⟩,
⟨4233,0x33741c0080030416e0b004c0240082021,3,0x52943e68789⟩,
⟨4786,0x3757b22ce884001f20c105f82e816e0b005482801300900438124082037,33,0x12492b125404c0e958a33fc1c3c4cc95c4156658a855b0c4808cc16e8091108922f2604ccf119de1808610ccfc800d1c4a556cce919d533c0678ccf41270⟩,
⟨5237,0x3757a6ecd184001f20f206082f816e0b005482801300900438124082037,43,0x43b872f86d50ce811f425e8c310e1e3fa45550f980168553cac499291fc416309248aae33fc56e8b50947f2a165a90b09116133a26140c7c04660b7404888449179308667e40068e252ab66748cea9270⟩,
⟨4786,0xdd5ec8b34610007c830416e0b005482801300900438124082037,13,0x12b22c4451d4cf019e333d0604ccf119de18083894aad99d1⟩,
⟨34,0x33740fe07e03d81820bc05b828013c09c04c02400e2058024810407c0370180080030005,10,0x11007909aa0c6404704660b1816e804299d2⟩,
⟨34,0x36440f9070830417e0ba05b82c01520a0048021c082037,67,0x7a07f0983e30860488011136e1a5c257438e8efb18565fc09cf963232485624cd9193c24924588a80958a13325710a52962a156c31205bf1559260c28f0ce8908922f26754cf00f4c1f40604c7de130533e8679895919fd1c825df07c1978733d65e54006955c19545c8ccf199e82d9e6788cef0c0428443894aad9270⟩,
⟨2397,0x369d9a404e026012007103401680b00490208080030005,14,0xc46983200be0a0826a8319011c11982c605ba010a6788cef0c04⟩,
⟨5237,0x369da6ece883e41e40e806082f416e0b0054826012007203881a00b404902080dc040005,23,0x1c284c5187e1fc23fa05231841308604884ae8c2b2a9e4924b50947f2a165a90712955b33a467549831270⟩,
⟨34,0x7c83841820a9050024010e060,45,0x222c444584a3a99f41e6c67987d00f4c256442248bc8b7333a267f4720977c30263e0ccf10caa33bc3010bc3979528445b3cb918fbc2ab83894aad800d33d66754cf019e333d03a0c9828bd4146a587476399fa⟩,
⟨2931,0x4620f906c82f816e0b20548280132087,5,0x17a921e04488ca610fa⟩,
⟨4233,0x34d819c088036c1780bb04c81c40920410180080022005,13,0x144a0d3c1b5c04703de05180a0826a99d133b00c640428b3c⟩,
⟨4786,0x375623008003e41ee0f206d83341780b702080dc060020,7,0x5a40ba697dc0e1e5908b2299be⟩,
⟨5237,0x24a07b03a017c0b705902a4132087,7,0x64f8ca511df21e045b483510fa⟩,
⟨6654,0x1babd6308c02000f907b83c81b60bc05b81240820370180080022005,7,0xd06981836256467e418c8085⟩,
⟨2931,0x6b184940f907903801820b705882a414009004381c8092037,50,0x242187e1fd060d0c1b02821e9867f8375808e0da61a88c9f08492092540cbee16422c8a51d43b3941f2b0c2dccb08087618863110b0409c911cc55709831305147841a887d0c0417a83894aad831908cc6740ce899d833bc6788042800d⟩,
⟨34,0x3e41820a9050024010e060,30,0x8878c4a2f5a2ab0cd9158532a8443488b9115222c44505b98c0433bc67885eb8ec21cd83b00011161d146a3b1c5ea19fa2ab83894aad8e83⟩,
⟨65,0x1b2207803841ac0d4064030416c0a104801800b0005,29,0xf4c09aa67e47c180413086678818c8122195467782330a3033b0535871f94d70b783b1cb0e808533d66754cf019e333d04c143e51270⟩,
⟨2167,0x6c881ac0d406082c4142028,3,0x2f5043b8c3d⟩,
⟨2594,0xd90e9bb3a214808804001f20f206082fc1740b705802a414c09b04b013c09203a01b0080022005,32,0x2b1259085110f0f2492492c7b18f370616130c04e009b014009e0202950112462c60ae215592ab83894aad99d70632021458d99e233bc67602699270⟩,
⟨2594,0x1bd707c83841820a9048021c0c0040,66,0xc9f194a29ce286cac315ba2a1658484f595d4144435d46850582014828d414c834904de6244c219836260a1f2808199d2284445b42de0b3928f0527cae9917917860104712955c10ee2398b67955906321198a6b19d533c002140068caa2e46678ccf414662ef86788cef19d829ae0088bca97872ab63a0ca1b8bd4⟩,
⟨623,0x7c83841820a9048021c0c0040,54,0x326008e00fe0224c1a8a35312009bc02f806033e813544de8f3633cc3d30cfc8a2228cc5df07c199e2063232a8cef046633b02ce4a6b0e3f29ae50dc3230bd42ab83894042800d33d66754cf019e333d03a0c98287ca2e465088bca97872ab6527ca3c0022⟩,
⟨2594,0xdebec8758fa6ece883e41d00e106082c01520a1024810403e005,39,0x4944bf80c6f1df63cfc00d803107540598476840204ee3d8c25e828208fa023835a03190b1810c40911843306c5564aae0e25010a1f28081947833a46754a110a3529be312caad9270⟩,
⟨2931,0xdd56b1f3a223107c83a017c0ba05b82c0152087,12,0x21e0590883497e12a1040f48c0924932806530aac9270⟩,
⟨2931,0xdd56b1f3a224a08003e41e40e806f03701b60d4068033c1940c105f02f01740b705802a413c09c04c021c09c037,23,0x5d88b5497dc2d005fc0b191589286c2a9ca1c938b323a64f0c9d91f81abc6710cdc19b232ec2dccaad916d⟩,
⟨65,0x3e41c20c1054824010e060,77,0xfe12c60309861c871413482dccb9a86b41ae434b821e8cb519661354c3f00603082048818d895d33e83cd8cf30f4c33f2288837586d533a267f472081602ef8604c7c18a3c33c428d465519de29be30106200c3f189609bc43b804128f0527ca6e94dc29b05e1cbca94222d9e5c8c473155c1c4a556c042800d33d66748cea99e033c667a07419306260a1f280111270⟩,
⟨352,0xd9084641e40f007001c80c00580248110022005,8,0x19d203b07a60ebe311c67e4c201843⟩,
⟨445,0x2000f907903801ae0c105b82c01520a1048021c080036,10,0xcd90a1a141a06f48bc800d27985e58aad916d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨352,0x3e41820a9048021c0c0040,79,0x34c469e97570a3c3f84ae6801800364b2804797dc20ca23b88c09040127a64f8b3e124b329466e050f8a1a29a85ea8b6b16d5037a45b451a0a3516080d240910aed02c0073c656179627985c78bc00de1062e03f8713087603f016f87218b3f2d185eec5d50bd411cc5564aae0e252ab602140069306260a1f280110ec01cd83b1023319d033a26760cef19e21d8401047419270⟩,
⟨445,0xdd5ec8b643af308003e41e00e005e02dc1600a9030010406e02000f8074022005,31,0x562495912492a0655f0bf80efb1a60389814500341ed20e5023f028230a060d8cfc8f7d1cd83b00cef19e21d840c645eb80850d6803fc0471270⟩,
⟨34,0x1f20c1054824010e060,46,0xb0a958921e02a9cca39940327864ec8a08e6d037a1b5c2c6961d146a67ec9e013e6272618cca6f8c04188030fc61e8c411896058023319d033a26760cef19e21d843b0002087ca00444c147de155c1c4a556c0068e83⟩,
⟨65,0x26612583e41e40e106082a4122060,15,0x5614924198b33203ad09b2146628c4518ca5e133e2d9e4cc4a1b9270⟩,
⟨352,0x92c1f20e106082a410e060,13,0xe7a30226040bfb97b600825874cfe0e832f2a556c9988022⟩,
⟨445,0x4940f907903841820b7054824410e037,11,0x4330ca012662b0c5710b110aa621785b3c9989270⟩,
⟨352,0x1f20e106082a410e060,23,0x67780d819e22072604cc0801bd2176587451a8ec717a8058099894222d9e3894aad800d1d064cf88338022⟩,
⟨445,0x67402000f907903681820a9050024410e040,8,0x327a4100ac30bb91748556499f1067⟩,
⟨623,0x8c043a1c40c806301fc0f407903a01a80c8063030417e0ba05b02a414009b04b024410e01b,18,0xbee123422dc4aac95296de0d0408e08d791c1202a4200008800d267c419cca69270⟩,
⟨445,0x92c1f20c1054828010e060,69,0xe8f2b5a56f8b8510810470210ca80943822da499cae214a504de2ed8810195532f26564c81199c323a6500c9f193f327864ec42b103f26745ea8b6b17ac037a5c0c9e6171e2f0037840fc19fb1c4c390cb4617bb189650dc32308e62ab25570aad8011001a6780cf199e8267c419c0110ec01d886760cef19e21d8405807419270⟩,
⟨623,0x3e41e40c105b82a4140099048821c082037,4,0x2b0c445c53b133e⟩,
⟨445,0x1f20c1054828010e060,56,0x2eb24b24b8510b524c265e4c949298327a64fcc9d91c123861b3cb0811f8207e29acbd517ad0f264584091107e29521bfc30481b00b7609bc8b690bb2c3a28d45eb8c181d8e2f500de95592ab83894aad800d267c419c0110ec033a26760cef19e21d8405807419270⟩,
⟨34,0xf906082a410e060,21,0x609068a2f502dd842326664c500de99d133b06778cf10ec202c013a00110e83010a0034712955b⟩,
⟨352,0x12583e41c20c10548280110086,16,0x23ec542cac314c21718496ca660c4b2ab23fd47fc193b32a43fccb679270⟩,
⟨244,0x6c8f4de26706d832017c0bc05d82601200860388160082005,20,0x876511015c142e08600c740e000f419563e1c7fc8ff7308667e4cf80e412c2058740429270⟩,
⟨244,0x364626706d832017c0bc05d82601200860388160082005,14,0x5504650f8a67482d599d501e83fe451e0a35308667e4cf81270⟩,
⟨445,0x329224a08c032018209804801c40b405801c00c0042004,13,0xdc504c410c0cf18000068232accf0037f33aa1f143c18bd4⟩,
⟨610,0x4c024010c07102d0160092018,11,0xc74139037f09aa674821805ba0b56673c7fc9270⟩,
⟨623,0x11803881600920370180080032011,4,0x4d80dc819184d5⟩,
⟨610,0x46013009004301c40b405802480dc060020,9,0x26c063a0dfcce9046504de09887fc9270⟩,
⟨244,0x364626712503e41e40e106082a4120086,43,0x928232826c000067482d5838033aa32ac13101bd01e8310c622125b139239048ff156f2b0c38947fc8ff51ff064ecb6797951fde5088c7e0ff32e46556cb0e8a3c146a2f507b3955c308667e4cf81270⟩,
⟨244,0xd9189281f20e106082a4120060,26,0x136031d0f8a16ac1c099d6195c39bcc0a17b601e8610ccfc99f01f7838947fc99e233bc403c01114222ab628d47639270⟩,
⟨244,0x9281f20e106082a4120060,42,0x13899f409aa3cd8cf30f4c311c67e4c20184304d8119418e87c533a416ac1c019d51954678072099e32ef83e24cf400f4146a3b1caae0e251ff26794cf119de201e0088b9194222f2a5e1caad9270⟩,
⟨244,0x1f20e106082a4120060,30,0xcf199e833c03d9ccea836f287438f4a6b1478293e0dd80b014370c8c03d07f7955c1c4a673c7fc98fc1fe6647c7fa80222e465088aad9270⟩,
⟨65,0x4960f90708304152060,20,0x29c8539802095862a162e30a610c4b2ab23fdc7fc193b32a43fcc01116cf267c4cc407a1270⟩,
⟨352,0x8702000f907a03a01820b705802a4140037,5,0x150b155c2ab0ca919ad⟩,
⟨352,0x26708003e41e40c105802a4140086,13,0x14e429cc54480b015862ab23fdc7fc193b1fe628d4b0e9270⟩,
⟨445,0x19ba08c04001820b705802180b004101b8064014008,11,0x52943e686d504d809acca90ff333a0673c7fc9270⟩,
⟨65,0xf90708304152060,31,0x67e4c218fae037a0c6c2d5838133ac32b873798142f6c0580b0e8a351d8e2f500209331267c03d0bca94222d9e3ef0712955b33c467788078022⟩,
⟨244,0x6a734dd9ba12584401f20f206c824010c071,18,0x26a847219541f142d59721283e2cf8806900f1ff06744ce819cf08ca3fe4ce91270⟩,
⟨352,0x1b23d7b6a734da0f906c8304132072038810402200a,22,0x14282570f060c3c17f800009aa0c6467080f319545060a0b140f1c4a6788cef1836312267e4cf804c6⟩,
⟨586,0x3647af6d4e69bb3740f9079036418209004301c80e2060,20,0x4d80c5c3e285ab02c028d47638bd401e81194712900f1ff267481c01836308667e4cf81270⟩,
⟨323,0x358e26612583801b409803f81f40e206002d0124032005,6,0xa181f7312267e4cf80ec2⟩,
⟨610,0x1ac7133092c1f40e006d02600fe07d03901c40c005a02c0124032008,14,0x6d68268048e00000a1830f197e0e00760989133f267c06708ec2⟩,
⟨623,0x358f9bacbb892c1c00da04c01800b004901c0064010005,11,0x1934087803e03ee610ccfc99f01d841918a1b8e42⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1083,0x24b07c8304152060,71,0x1be4326855f0a5c2a18134029a1b5a0970123800004de09b02f68a3504c43fa47f1167c066e32a82d596d62daa2e5cb90941f176a5a2c9990e42201a312ca1b86462ab23894c9d99521fe666d47fa99d133a0673c7fc83802b0c3fe0c2199f933e04cf81250f672ab8678c7618e691cec3b08cf119de201e3b1476097cf00820088aad9270⟩,
⟨65,0x7c8304152060,61,0x127225ae4a646b90d2e196a32cc6d602ff0f061db4350843a0daa32a813602b804d616bc90f033723fc587451a8ec717a810ec99f04e80494610ccfc95861ece67c0cf1838033a439a473b0ec21d863b1476097cf00826740cf1193b321a673ccef0ff81fe63fe480780222ab83894aad9270⟩,
⟨586,0x1a6ece888c41d00dc06d83041700a90500274118087,10,0x43a916228884e6093e1278328064a0473147f⟩,
⟨1083,0x1ac8d4d87381c20db066831811c04e,2,0x6b48d72⟩,
⟨1150,0x36479ba08003a01c20de06e03581a80c806082e01520a004c024010e0710308160092020,56,0x294a50a00d5082c0e0e50f820283c3081610eccbb024a190e0a58cf18e2f011e026c1ef0d2e084467747c58e3800f40a0801a006b014003a407404c601e611982dd013e19702398ce90085001a6788cef0c04183660d8c40189133a2300cc2199f933e02f507711270⟩,
⟨2167,0x6f5f593a6ece8e5d84620f907402f815209004381c40c204101d00c004001f,10,0x19b89f6146000c805f84de08cc003460d9836⟩,
⟨2167,0x37afac9d3708c41f20e8070836c1820b1054824010e071,32,0x66e27d851802bb0bee056c2dd08770daa456859e0c4410ea272447319d21dc83b7476b000d0ef6674460198431c4a5088aad8bd41dc40104c971270⟩,
⟨57,0x1b2311883e41e40e106082a4120087,45,0xf1d00725f7819b87f3273046048c11041249221dcca0192833f267c065581021b8a678c6550e41195c11f8ac38f672ab81dec76b0edd2f0e5e5476e16cf2e463b90aac8c0428442f5077100411c4a556c0069270⟩,
⟨2167,0x1babd6487f01f20db06082ec13009003881840b00410180060010005,17,0x9b0a4809fc7f104de28fc119808685ba33a43b903bd983633f204086e28e41⟩,
⟨2167,0x6eaf5921fc07c83841b60d906082ec12007103080c0010005,8,0x57617dc43b8e250ef62f507711422⟩,
⟨2167,0x6eaf593a6e0fe03e41c20db06c83041620900388184050005,21,0x16cd2d103f88292007510ee21d44e48edc33a2300cc2199f91c4a50885ea0ee2020437147209270⟩,
⟨2397,0x1babd4e87f03981c407c83841b80db06a03401900c104c02400e206102c0060010005,30,0x68c973b2dc05b34b488fe21a5e1490048009b07bc09fc26304de28fe119808685ba33a43b90b67877b17a83b88c1b19f902043714cf18e41⟩,
⟨2397,0x6eaf53a1fc0e607101f20e106d83641820900388184010005,13,0x2bb0bee257471297231db85e1c76c077b17a83b88a1119e3⟩,
⟨57,0xd9183e41e40e106082a4120087,75,0x42106b706d51ae63d1037e0b6316e42db87f48f9816fc5edcb9d8fd32b125300b66981d2d4265547f1193e0a48410803a833712ba21dccdf197632e0657401c99f502043df46e28f8b33c639046550cab195c11f860198f83086306ccfc95871ece67c047315592ab83b90b9196cf1db85e54bc38edd1dac3b60006877b180850885ea0ee200823894aad9270⟩,
⟨2167,0x3645ac708881c40b40580280124014008,10,0xcfa027133cc623467019f9306460c0c1b0f89⟩,
⟨2397,0x6c8b3a39a411883c81e00dc06d83041700a9050026012008703c01c40c20580248104040008,28,0x312267e41860fa01e6e09282c6008e01360f78141087708cc16e809f0060010a00349828f8933c467786020e4133c0678ccf40cb8⟩,
⟨2573,0x33480980480124014009,4,0x8cc16e818c831b⟩,
⟨586,0x1bd7d37674734823107403701b60c105c02a4140098048021c0c204902080c0040011,9,0x24a07bc01e813f8a0d010a0034c1b04d4⟩,
⟨586,0x11883e41e40e106082a4120087,69,0x1aa0a20571029c0f022b14480077d9501167853008c09182249212f44c389c90494017c0b484d408cc6244c2185ba33f205007b18f551eb22574cab99401f785564b678edc1dac4c143bd99e033a267f4720977c2f2a5e1c7c499e233bc55705068caa33c667a001c8c0417a83b887129723010a0034a11155b33a43b900209270⟩,
⟨662,0x6f5f645a9b0e703841b607103081600980490100044010005,32,0x11fa076c4bd8db80832032c21d98c7190e336867002960138635cc488f891836026c04782821a5c67a021100a0098c2f50771087719703904cf10085⟩,
⟨654,0x7c83c81c20c1054824010e071,78,0x7f40979297a45e413a81aa2d2a1c1c79f88ed105825d814718d530fe623cc48030c33e83cd8cf319f9052c51fc2c6008f011c026c3988282098c11982dd013e10ee018065c0c1b11cc5b3c76e0ed6260c4c143bd99dd33c06744cfe8e412ef85e54bc38f8933c46778aae0a0d1954678ccf4003918082f507710e252e46021400694222ab66748772004132ec66f81251270⟩,
⟨662,0x6b235379d1cbb0738290110070836c1820b104801600a00490140080010005,17,0xc8708760c181e1809b084434b859e027f01401cc443a89c933c0678c2331270⟩,
⟨122,0x1babd6467473741ce0e607102000e106f036c1a80d0064030417009804801e00e407003481840b00300140080030005,44,0xe1e06a8ad794a8294a5280a14143e251c102cb70043b1e16321c42803060616026c1ef04221a5c01e813f80a00e626780c21829609a81198c48983633f216e8506808533a432a8cf199de18082f507711270⟩,
⟨2397,0xdebed3b645b21cd203e41820b705002600e407003481980b004902080c405002400c0044010005,8,0x28fe26642c6164200623c3c4280fbc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨662,0x7c83c81c20c105b82a4120087,73,0x12672b5a4584c9e0d2e071049448c097f00202073804d8c6f1df60c2c77f895d1dac56180b49305052c60d803d005f09a811982dd0f63312267e4506808533a405007aa828e32ec65c0cae824a33a267f465519e31c825570bbe17951f126788cef0c0433d000e43bd8bd41dc4003476c0edd2f0e5088b6797231dc80104712955b2ab223987de1270⟩,
⟨2397,0xdebec8b58e0b603c01c00d205a02c014009204401f00f007003701900a0010005,11,0x15482be8c821b7006a0428030606163e24c3b1891⟩,
⟨57,0x3e41e40e106082a4120087,66,0x3fc08211e2c3bdc635095d13b206a814b04bd1330261c4cb007a00be1350233189130ec610c2dd19f902803d8c7aa828e32ec65c0cae824a141a6744cfe8caa33c03904cf1977c1f1267a001c99e233bc30103bd93051f782398aac955c1c4a674877217232d9e5088bca97871dba3b60aad8bd41dc40104042800d⟩,
⟨122,0x1b23d6481c40b40580280124010005,8,0x618073c6708dc51f166244cfc99f0⟩,
⟨586,0xd91ea734dc2240fe03e41c20dc064030417e0bc057026011a071030816009e0490180080010005,22,0xb4a871b255628f093181aa2d0858a87f48b631f000bfc60d8bd41dc4610cc7c19f933e02df865c1270⟩,
⟨122,0x1b2311207f03200f907083701a00c806082fc1780b0050026012208804381c40c205a02c012403e008,35,0x1630328101d1314269012503e70dec35c8cf1807a04e86748772008530ac41d4811101e0844470c5bf0cb833bc06fcce885bb027c610ccfc99f0001a1b6c5ea0ee2⟩,
⟨586,0x353b9a40b0033813009104682000c2058028008003e018,9,0x12991a5e16306a306c30eaa1bd86b999e3⟩,
⟨654,0xd3767443f80fd07c83841b80c105f82f015c08d,5,0x158a2d0a4aacb669695⟩,
⟨122,0xd9188903f819007c83841b80d0064030417e0bc058028013c098048822010e07103081680b0049,39,0x35103aa8d2e0dec4a646b9058c1b8a0e540ed8fe2051c6780125006d00f41b6c36a99d10b76677809f0cb8037e6748772000d18362f50771184330a06300cfc99f0204440781ef1075⟩,
⟨586,0x353b9ba0b0046019c09e04c024411a08003081600aa0500208080014008,6,0x125026b0daa0b28ce91270⟩,
⟨662,0x8743f80fd07c83841b80c105f82f015c08d,6,0x930968525565b34b4a9270⟩,
⟨586,0x37afa9d07c838419c0c1054827812208d03e81c40b4005,21,0x75049414900810d791b8a1edc6b999e31c4a3b90a1117952ab6021460d8bd41dc40104c2198c0⟩,
⟨122,0x6c8c1f20f20708304152087,58,0x35112980690499c2dd81aa33a206c0cec0caa04943f8814b0cab00f453008100e4132aa66e8c81166a327a64f8c9e193b23f0421480f1022238641d485b1843207e67e4ac38f6733e05564aae0e252e465b3ca110edc1dac3b60aad8bd41dc40104042800d267c419c01c9270⟩,
⟨586,0xc884001f20f205802a4110087,3,0x5614823990d⟩,
⟨1975,0xd646a6f3480e105e02e01600a9053026012208703e81840ba018,5,0x10b10b1834b83608d44⟩,
⟨2397,0x1a6ece886a41fa0f907083701820b805802b814008d,8,0x29800a38caa99ba327c64f0b6795ba⟩,
⟨654,0x37560f907903841820a904382000a0049,51,0xa38cdc94b82b0a47e04ae8fe20f6e1d5437f06db2b741b54ce885bb027c6300c2199f92ab23894ce90ee41db85e54cf599e033c667a003d10b620ea408880f108523860928b678ed820ce4cf801c8ed633bc06fca11155b001a2f507710041⟩,
⟨2594,0xdebed3b6459a407082f01700b0054829813009104381c40d006102d016009e049,23,0x163085881521a5c37740f78ef71b7031d00ec81d7027c6244c2199e819706794cf119de037e00345ea0ee2⟩,
⟨2667,0x6d3b64216103e81c40d0058028013c092005,7,0x31d00eb8ef7311a07a0c5e18bb⟩,
⟨2678,0x6bdb591a9bcdd05801c20d606702f01700b0054829813c098048821c10007d03081600a0018,9,0x7550dfc1b6c36a87b70b7667485ea0ee2⟩,
⟨2594,0x7c83c81c20c1054821c0e2049,65,0x5d00de04f853b0a6b1fc2288814b14c020406554cdd1902327c64f0c9d99f423f03cd8cf30fa0051c3904cf6977c1f1267946b919e233bc32e00df8fbc2ab2557071299d21dc85c8ca110edc2f2a5e1c00699eb33d001e885b10752044407884291c304945b3c76c1067267c00e476b155b18362f507710041⟩,
⟨2594,0x3e41e40e106082a410e071,58,0xc5d875502961af469706a21b704a6c94c01152b1618242fb885f0dfc16ec7208a340dae1ef0ce88d792ef806c0cec0d7233c432a86560a2218362398712972328445e54bc38bd41dc40034cf599e333d001e885b10752386408880f024a267c5b3c8338ed600723b60aad8041⟩,
⟨654,0x3e41e40e106082a410e049,45,0x94d134c2dd857e895d051c47e0ce88cb41ec83d64cf285bb1ae467880a019de037e5564aae172328443b705ea0ee2001a6780cf199e800f441d4811101e210a470c12516cf1db0419c99f00391dac556c0208a22⟩,
⟨57,0x1f20f20708304152087,43,0x1a8835a129802bc562cc28085f33f228d03de19d11ec806c0cec19e2195432b01470a22203c470c83a90b60494678ccf4007a20ce4cf801c88e62ab83894b9196cf28443b5876c155b17a83b88020800d⟩,
⟨122,0x1f20e106082a4120087,42,0xd2984305fe67e465c0c1b08fc3eb87b1977c141a678865519de18081dec7de15592ab83894ce90ee42e465b3ca110edc2f2a5e1c76e8ed62ab62f507710041010a00347c317b63032678cc0a8039⟩,
⟨421,0x36479ba08003cc1c20d606a03401820a904c024410e071030812408e021,31,0x3f74cdd01e7321e643877990b6190a1b544ac06db0efe1db4ce917b6267c635c65c0ce11f0c16ec09f184333f267c0cf119de037e00345ea0ee2⟩,
⟨586,0x375619107c83841820a904381c40d0049,47,0x27644e5098a133025606428ef303d23f8851e16cd035466e885e990e2e465b3c76e0ed630225f80bfb97ef33c6605401c807a30ec635c0eb8e2519706244cf119de037e67442dd813e308667e45ea0ee2001a0104a11155b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨421,0xd9183e41c20c1054821c0e2049,65,0x9702d082690ac511f22a0266f88fa16cd12ba3f883db87550dec56e86b910850daa407881111c320ea42d812501a533a216ec0eb99de027c338465c01bf2ab23894ce90ee42d9e508876e17952f0e3b5876c155b001a3e18c0898152fc05fdcbf78039267c419c03d0c1b17a83b88020984331226300cfc99f0⟩,
⟨586,0xd9186441f20e106082a410e071,48,0x11dc03f049489061fd21c3c7f112c220fc5b340d50c3c337464a485e990e321a5b3c76e0ed630225f80bfb97ef00f4610ccfc99f00bee03f800685820a781ef02dd99d133b032a80d299e3302a00e4b9194222ab62f507710041⟩,
⟨122,0x6c8c1f20e106082a410e071,37,0x10cc3276562c878885f187840788e190b60494160829e05bb0f786744cec0caa034a2398b9196cf28443b5876c155b1dc62f5077100412fde5fdccf1981500724cf8833807a⟩,
⟨421,0x35340c804c0184082005,3,0x6fc65619de⟩,
⟨57,0xf90708304152087,18,0x3d0f632ef867880d298192f6c00e4006955c2e465088bca97872ab62f507710041⟩,
⟨122,0x6eaf4db9a4ca487f03801a80ce04001d00dc06403041700a905001840b40580208080032005,26,0xa3b86a11fc4480008804f229804cf8cf1839b08ca32a8655806800ea0cdc055013e008003f8ce899d0339e17dcc2199f9⟩,
⟨586,0x23011003881840b00410100064022004,9,0x255050a0acc18b800006e4131826f05f7⟩,
⟨654,0x669033811807c83841b80db06c83041400410100064010004,15,0x24135943e07004db4a3f99e00a5a14e8cf182a6057638942fb9270⟩,
⟨122,0x36460f907903841820a9,57,0x10092a6656249721512238647d88ff11f8066e0a3899f0465049401e8c21983633f23d9ccf815592ab83894b9196cf1db83b5876c0bd4201e1ea0771190d324664ecca919b91fe664d87fa05ba339e3fe4ce90ee400825088ac30ff81c825de4bc38ff600725e54aad9270⟩,
⟨1150,0x34db9d107803200e406102d01600920410100064010005,5,0x60197001000a005f7⟩,
⟨122,0xf907903841820a9,51,0x9c4cfa0cb81e6c67987a6188e33f26100c21828e08fc0c6c1c00caa33c0678c7c499e800f43904bbc955c1c4a5c8c76e17952f0e3b585ea0ff60f503b88c918ff30b74674877200412844556ccf299e233bc403cce899d0339e3fe401c9270⟩,
⟨57,0x7c83841820a9,47,0x97c00002b3027c0c3cc489843063632e0cfc83811e6e3d2c7d70cae302859b0bfb97ef2f6c3e1803d05f70b746788cd699cf33bc1ea07f98ff9201e00e45ea0ee22f2a5088b678fbc2ab25570712955b33a43b900209270⟩,
⟨122,0x1b230d403c81d00b805802a4110087,4,0x22dc5f788fc1181⟩,
⟨867,0x2e815c0ac01d00b805800a,2,0x1b19270⟩,
⟨1975,0x11202e815c0ac,2,0x9319270⟩,
⟨2397,0x11602e815c0ac,2,0x9329270⟩,
⟨14,0x3290004,2,0x71270⟩,
⟨2594,0x3290086,2,0x7fc9270⟩,
⟨2667,0x11882e815c0ac,2,0x9331270⟩,
⟨2678,0x10e82e815c0ac,2,0x9309270⟩,
⟨2726,0x11082e815c0ac,2,0x9311270⟩,
⟨2734,0x11482e815c0ac,2,0x9321270⟩,
⟨2931,0x45a086,2,0x7fb9270⟩,
⟨2956,0x43a086,2,0x7f99270⟩,
⟨3693,0x442086,2,0x7fa1270⟩,
⟨3706,0x452086,2,0x7fb1270⟩,
⟨3715,0x44a086,2,0x7fa9270⟩,
⟨3727,0x22c07883041740b1,2,0x9369270⟩,
⟨4083,0x462086,2,0x7fc1270⟩,
⟨4084,0x24a10e82f81740a004f827012c08e,2,0x9169270⟩,
⟨4085,0x6d434de23106482e01600a9,2,0x9299270⟩,
⟨4086,0x22507383241600a9,2,0x92d1270⟩,
⟨4087,0x4620e806482c01520a6,2,0x9261270⟩,
⟨1123,0x33a024b11882c4152010,2,0x2319270⟩,
⟨4088,0x3820d805c0280132094,2,0x91d1270⟩,
⟨4089,0x22c07882e81620a9,2,0x92e1270⟩,
⟨2969,0x21d0e004001de0c105c02c0140040,2,0x5cc9270⟩,
⟨4653,0x43a1f008003c41d00e706803341740b0,2,0x9351270⟩,
⟨4666,0x7c41d00d006483101600a9,2,0x92a9270⟩,
⟨4523,0x6641e40f105d02a414c088,2,0x8d59270⟩,
⟨4654,0x9282000f9074036017c0bd050027c12c08e,2,0x9171270⟩,
⟨4670,0x3820d805c028013a099,2,0x91f1270⟩,
⟨4684,0x4001f20f306482c01520a6,2,0x9269270⟩,
⟨840,0xdd583f00c2058020807403200a,2,0x1a41270⟩,
⟨4685,0x21d0fe03fc1fa0f407883701780ae,2,0x9341270⟩,
⟨4683,0xdb83a01740b805802b81520a6,2,0x9259270⟩,
⟨4691,0x23010e84001e40f106683241740b0,2,0x9349270⟩,
⟨4693,0x46021d08003c81e20e806803341740b0,2,0x9359270⟩,
⟨618,0x8c016007002000f8064014008,2,0x1351270⟩,
⟨290,0x4600b004901b8080032005,2,0x911270⟩,
⟨341,0x334409803901900b004101800a4040005,2,0xaa9270⟩,
⟨4667,0x4620d805c0280132094,2,0x91d9270⟩,
⟨4665,0x33a0d805c0280132094,2,0x91c9270⟩,
⟨285,0x2300580148080032005,2,0x8e9270⟩,
⟨4689,0x7a03b01d00e506202e01600a9,2,0x9289270⟩,
⟨4655,0x11883601a00b80580280132091,2,0x9179270⟩,
⟨4521,0x1976074036c1820b7054827c122088,2,0x8d49270⟩,
⟨4677,0x23107a8360140099,2,0x9229270⟩,
⟨4664,0x4620b70548280132094,2,0x91c1270⟩,
⟨4698,0x6d434de1f906483041740a9,2,0x92f1270⟩,
⟨4688,0x7e83a01ca0cd06202e01600a9,2,0x9281270⟩,
⟨798,0x1a00b0050024401a009,2,0x18f1270⟩,
⟨4680,0x12588c42000e806082c01520a0,2,0x9241270⟩,
⟨4682,0x21d07282e815c0a5,2,0x9251270⟩,
⟨1120,0xcbb0324112010,2,0x2301270⟩,
⟨4678,0x8c41d00d806482c0152099,2,0x9231270⟩,
⟨3038,0x674049611804c0160092041,2,0x5ef1270⟩,
⟨312,0x1b2309403981c807102080a4032005,2,0x9c1270⟩,
⟨4699,0x22406082e81620a9,2,0x92d9270⟩,
⟨6,0x337424b0508264020004,2,0x31270⟩,
⟨4671,0x4620d805c028013a099,2,0x91f9270⟩,
⟨619,0x4600b004100f8064014008,2,0x1359270⟩,
⟨4700,0x1a908003c81e20e807083341740b0,2,0x9361270⟩,
⟨4660,0x7a03b01d00e50620304152091,2,0x91a1270⟩,
⟨2968,0x44821d08003e41b40c105d0280122040,2,0x5cc1270⟩,
⟨291,0xd6484600b404901b8080032005,2,0x919270⟩,
⟨4672,0x32900f207403681b00ba05802a4140099,2,0x9201270⟩,
⟨4681,0x4620f907402c01520a4,2,0x9249270⟩,
⟨3075,0x334411804c02400b0041,2,0x6019270⟩,
⟨1841,0x65d82200900268124060020,2,0x3989270⟩,
⟨4695,0x7c41d00d806803241600a9,2,0x92b9270⟩,
⟨518,0x668846211c06c02e014009904b01f40c2005,2,0x1031270⟩,
⟨4674,0x4620d806482dc140099,2,0x9211270⟩,
⟨4668,0xce83c81c20da05c0280132094,2,0x91e1270⟩,
⟨4702,0x3d01e20e506683101820a9,2,0x92f9270⟩,
⟨4690,0x3820f206482e01600a9,2,0x9291270⟩,
⟨4703,0x22106082fc16e0ac,2,0x9339270⟩,
⟨4686,0x21d05d02b01520a7,2,0x9271270⟩,
⟨4657,0xfc83a01c20d806482c0140091,2,0x9189270⟩,
⟨4676,0x7842000f90740360140099,2,0x9221270⟩,
⟨4675,0x3c210007e83c41b80d806a8320140099,2,0x9219270⟩,
⟨4692,0x1ac90e083d81dc0e807382e01600a9,2,0x92a1270⟩,
⟨4705,0x6b244480ff07883bc1da0ba,2,0x9379270⟩,
⟨4659,0xda869bc4620c905d02e0152091,2,0x9199270⟩,
⟨4520,0x87432018c06803301740b00560270122088,2,0x8d41270⟩,
⟨2970,0x43a1c008003fc1ca0c105d02c014a040,2,0x5cd1270⟩,
⟨4662,0x22407882e8162091,2,0x91b1270⟩,
⟨4663,0x23107882e8162091,2,0x91b9270⟩,
⟨1455,0x19a40548244112018,2,0x2d79270⟩,
⟨3131,0xce884a01e20c806082e8162041,2,0x61d9270⟩,
⟨439,0x6740448118080030415209802c0100070005,2,0xdb9270⟩,
⟨4701,0x8c42000f9078830016e0a9,2,0x92e9270⟩,
⟨2579,0x2210db030416e0a9053029412c036,2,0x5099270⟩,
⟨4522,0x8c41d00d80548280132088,2,0x8d51270⟩,
⟨4687,0x36a1b2311883e41ec0e805f02dc1600a9,2,0x9279270⟩,
⟨4673,0x4620d805b82a4140099,2,0x9209270⟩,
⟨4669,0x4620d806482dc132094,2,0x91e9270⟩,
⟨4658,0x8843500c105f82dc152091,2,0x9191270⟩,
⟨4706,0x22107d83d01e20dc06d030417e0b7,2,0x9371270⟩,
⟨1169,0x8c42200de05f02dc14009f02800c0040011,2,0x2489270⟩,
⟨1853,0x6688230098048015c070020,2,0x39e9270⟩,
⟨4661,0x35922310740304152091,2,0x91a9270⟩,
⟨2770,0x33a011804c02400ae038,2,0x5691270⟩,
⟨2403,0x668846211006c03401820a004c8184092030,2,0x4b19270⟩,
⟨146,0x19a206e03601820a004c804401a005,2,0x491270⟩,
⟨4652,0x2000fd07883941b80bc05d02c015c08c,2,0x9161270⟩,
⟨293,0x4600f204901b8080032005,2,0x929270⟩,
⟨4697,0x2000f906a83241600a9,2,0x92c9270⟩,
⟨4519,0x8a032018c07403941aa0bc05c02c81600a9050024411c088,2,0x8d39270⟩,
⟨2058,0x69b33f80dc06c027413209102080f4052027,2,0x4051270⟩,
⟨4656,0x10007903241820be05e02a4140091,2,0x9181270⟩,
⟨4694,0x3f810007e83a01ca0dc06683241600a9,2,0x92b1270⟩,
⟨1122,0xce803f41b00cd05c0274132010,2,0x2311270⟩,
⟨3719,0xd3784001fe0fd07403681b00d006482a4140060,2,0x7439270⟩,
⟨1319,0x34de10007f83f41e20d0058028010c07403001600aa014,2,0x2939270⟩,
⟨4679,0x11883fc1fa0bc05b82b815809a,2,0x9239270⟩,
⟨4696,0x8941d00d806803241600a9,2,0x92c1270⟩,
⟨1325,0xcd20270032015,2,0x2969270⟩,
⟨4704,0xd3787841d00da06c03401920a9,2,0x9301270⟩,
⟨4707,0x34de24b06402600c2059,14,0x77205a71f5e18386658cd4195667bcc0a99e833c4678ccef99e0⟩,
⟨4708,0x19d004f02601200580278134082005,14,0x36b840404f060ccc2001c200d2136004807c608cc16ecce819d1⟩,
⟨4709,0x33760c80540104060005,9,0x17b10de61a4cfc99f033d0678ccf019d5⟩,
⟨4710,0x34dd9d105b02b408203f,3,0x28c047c0917⟩,
⟨2974,0x2000f907403681b00c105d026c122040,13,0xa6b268c4d0ca61131e32442f50b2d96a42cb0603cb380b9e⟩,
⟨4711,0x364610107883040b0037,4,0x15243ec8cf816d2⟩,
⟨3877,0x364610107081e40ea058,13,0xae41e4a3fa47b397d62fa43f88cf80f9316083dfc7f68fbc⟩,
⟨4712,0x3380e106d82ec14a09d,8,0x26da4e60a22147828fe5af0a471490⟩,
⟨889,0x17008802000e206802480bc040011,7,0x25dc20a8285063212d81bc84d5⟩,
⟨4713,0xdbf6c8c10007903881b80a0030,8,0x1df03c0478a897733ea635ccfc99f0⟩,
⟨1224,0xc005402400e2031,6,0xb4604c8099211984e016bc⟩,
⟨1225,0xc005401c4062011,2,0x26404e8⟩,
⟨4714,0x69bb3a209e04e01c4062011,4,0x1672130c5ea04c6⟩,
⟨4715,0x6c8c10007703881b80a0030,13,0x84b1e003c586708f2411aa25ec4bb98d733f267c07c00f76⟩,
⟨4716,0x1b4ed9084a41fc0fc03881a00a0030,7,0x25e47f40fe131a66194c3499ed⟩,
⟨4717,0xd6385041f0080030815c092037,10,0x53d99f41f626798c7019f930f86200cf28cc5⟩,
⟨4718,0xda76b1c2f007903401840b4041,3,0x2bb857e0c1d⟩,
⟨4719,0xcd104701820a104c81f40c2005,3,0x81c98a13e1⟩,
⟨4720,0xce8092c1e606102080dc032005,20,0x2241a346e006ff024e06bc313184333f267c0c09979d2f18672ccf119de0c68312c2ed0633⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨5246,0x1ac90fe03e41e20db04d82040c2041,26,0xae40a6b33885f0cbef15ac2cde5144bda9453303a3fa47f10f4733e03e2ccf4146328c45198bdb0c1f183c3fb47bb0fbc⟩,
⟨657,0xce803800e206102c010406e011,28,0xe2e24bc14883680120023c389070b050661f8c1998413080300c03485bb001c673cce819d114780dc826304de093413a060d8ecc⟩,
⟨5304,0x33440c105001a00c204902080a4022005,41,0x16c728c43d8434f0fa928fe02487661924323066c82d686a0034016ec51119cf33a00794b380fb119a8389404e008e07bc09fc09f1834311e6104c3399f901b6123825684d4064a126827484e8⟩,
⟨14,0x37afa6ece803041520a104c018408201d,51,0x4184aec95422e223d5883715611ea606940dd062a1fc46778cf1067c1c261af47da8fb21f6202d005c155b0c0411981038e2502be0d140939305146a4c28107988030a0610c07f85bb14440038ce799d033a20e0035a06c4188230f43e50c4b⟩,
⟨5308,0xf206102080a4032005,24,0x10462fd80268e0911923dd817298e230cc67e4c20984030860474037016533c4677845506240bb418cc57e0c1d⟩,
⟨5336,0x1b50d91ea773a024b07c83d01e00e106d03601ae0c10540264112087030012408e04401b008403a014,44,0x2e684b34ace8e97258435cc6ba8830331a6598c8e992918e83c74519191c3232645c77c13a302cc05b00b2816b2962006c36b83cd0d5659c000699f933e01918a1b87ca2d9e0cdc832906920de2c7059f968c⟩,
⟨5350,0x6a773a024b08803841b00c105002640a003000e0044010005,9,0xd2f290e0240049027a0d441a3432319d1⟩,
⟨5336,0x36a1b23d4ee7404960f907a03c01c20da06c035c1820b1054026411208703001400920470220084030014,33,0x106c16fc64a44e519171df04e8c0b6016b0fdc1fbca58801b0dae53601e686ab29cc10d0ce89670001a60d8c3b19f933e019183e516cf13920cdc834906f⟩,
⟨5487,0x66881c20d8066830414009900e004401a005,3,0x521c3510092⟩,
⟨5576,0x3647a6f07c83d01d20e106c03341820740388198088005,16,0x33745b2ccd7174f1e183cfc7f101cc04163bd4cfc99f02d9e3cdccfa99e1⟩,
⟨5977,0xd4ee74425010007c83d01c20d806b831815009904b01a00ce04902380d8060008,7,0x4e8c41c175c05d435cc40f8c74⟩,
⟨5576,0x1b23d3783e41e80e907083601820740388198088005,8,0x1a5e07c0ae40ef533f267c079b99e0⟩,
⟨6650,0x1bd7ce8892c16c0a803b0140088037018009804201d00a0044010005,13,0x4140ff0059c3f707ef04f2006c1e68656306c61d83231437⟩,
⟨6652,0x37ae0b605881d80c0050022010006e02601080700300140088030010005,16,0x44860e42a518590fdc1fbc2c3801b04f40044c1b18760c8c27247018bd4⟩,
⟨2869,0xdd5e7444fc0b605882a010207c03b01b80da0600280110080037014009804201800a0044010005,16,0x7e4209c5be8b351a143444689009007820f54cfe19fa33f22f504e4961d⟩,
⟨5336,0x3647a6fcd203e41c20da06c035c1820b1054026412008904381c40d006703001400920440200084030014,53,0x54a0fdc1fbc112001b30720f34c2c86a10dfe10a82330458166a4f949d1975929b00044c3b06461eec5b3c7018bd420d241bc0f599f533c23e1c0068c861aea25dc4ba82ea103e61a4bae0d7318e867807f1095f190a0c1cc4883371392635ccfc99f0⟩,
⟨5977,0x6c8f4df9a407c83a41c20da06403041620a8048022410e07103001680b20500248100042018,47,0x2cd441c163a276a63f023312180b741f18a6c175c05d425d44af89771ae635d4643081f190a31d0ae403071bac319408117931b8a38bcc34989131ae67e4cf80e2513920cdc834906f1e6e678ccf001eb33ea67847c3800d⟩,
⟨6650,0x3c01800b605902b0100042018,10,0xc2e18af0b0e168c36006611bb21918a1b8bd4⟩,
⟨5336,0x1b23d37e6901f20e106d03201820b1054024011208703881800b20500248100042018,35,0x4eb0a1c0f10247e536090c0c6502042e74ca3190032445e4c6e2965b2cac67d4cf1975919d06784cf01670001a50dc3e50f761c4a5b3c71799fa1c062f507de1069⟩,
⟨5977,0x6c8f4dd9d108003e41e80e106b82a014009904381c8092030,9,0xa05336458e8b1c0a3006ae21c4042800d⟩,
⟨6652,0x36479a207c838413207203881a009204702200c005202100d8050010005,13,0xfe227ca1f943510eed079a207c00d816e02ca61a4cfc99f0⟩,
⟨6654,0xd3704001f20f4070835c1500a004c821c06c028,5,0xa05336458e8b1c0839⟩,
⟨6655,0xd91e9bb3440f907082d815009903881a00ce050023811007403701800a004201b00a0044010005,23,0x105041407f802cc1fb83f7827900360f3435113e51fc43cec4ba8977190c207c642983630ec635ccfc99f0⟩,
⟨6656,0x1b23cd103e41c209903881a00ca0490220044010005,8,0x27ca1a887f100310fca05accfc99f0⟩,
⟨5977,0x3647ac9d37092c1f20f207483841b40d706303041620a804c825810e07102d01640a00490108060028008,43,0x59dc2df8fe22f3066bccd90f3b274658e055b897512ee5fa8cff8c851df83be0d0019fe33f810d059f968c33a25d640f5830733ea31947be8dc51f160034c4898d733f267c032307ca1c4a5b3c4e48f37⟩,
⟨6657,0x6c8f4dd9a208003e41e40e106b82a013208703881a00b2055028012406c030010806c028008,13,0x19fe03d667f0cfa83071efa31946ef000d312267e4cf807ca⟩,
⟨6658,0x1bd7d646a6f34420907083601820a004c812408802900a0044010005,6,0x697156f0148006c05d0165⟩,
⟨6659,0x69b82000f907083601ae0b8054029814009904b021c06c028,8,0x32964da850e139f2c2a58e8cff0839⟩,
⟨6657,0x6c8f591a9bd3766881f20f2070835c1820a8053026412c08703881a00c005a02c81580a004901b00c004201b00c0050022008,25,0x2790822026c1171a0202dc680c78d8db130c062acc5685a334023ef0b380011001a60d8c3499f933e01f2871296cf⟩,
⟨6658,0x3647ac8d4de9bb34410007c83c81c20d806b831815009904b01c80e2068028012408803a01b80c004201b00a0044010005,16,0x2eb84e8c6b901eb33fe31d0cfa8eed1efa0bb4c348307312267e4cf81a00⟩,
⟨6659,0xd3708242200a8028013c08803a01800a004201d00d8044010005,6,0x414040502cc09e401803cd⟩,
⟨6660,0xd646a6f3a024b08803841b00c105002640a003000e0044010005,7,0x34b8ab7809004f41a3432319d1⟩,
⟨6658,0xd91eb23537a6ecd103e41e40e106c035c18c0c1054027c132096047021c0e2068028012408803a01b80c004201b00a0044018008,24,0xff441f420a0411325220a0c8b816602d81fbc00d9a022ce00034c3b07ca2d9e0bb4c348279306c67e4cf814b1⟩,
⟨6661,0x69033fb9d013f84001e40e106c035019a0c105c028013e060020006002200f,11,0x2ef42df995729443a944919741080a5d5c6ba8bd4⟩,
⟨6657,0x1b23d646a6f4dd9d007c83c81c20d706303041620a8053026412c08e04381c40d006002c81400920400108060028008,44,0x22c04914b1d13a32c3a3444d028f811b6262ac2d18d2e039e0738d0114b104f21b5c1e686ab340821c81769a010868672859f99d12ce00034c1b186933f267c032307ca1c4a5b3c4e499fa1c062f507de1785⟩,
⟨6657,0xd91ea6f4dc0f907903a41c20da06b83181820b10540298132096047021c0e206002c81400920400108060028008,30,0xa3389712f3050109d299b833642814b1d0a30146a0d604389a012eb20214006986933f267c0a1b99e20f943dd84e499fa1c062f507de0f37⟩,
⟨6658,0xe083e41e40da06b0280132087,4,0x323244dccaa1952⟩,
⟨6662,0x1a6ecff07002000c105c02a014009f02000d804a005,7,0x2ef4ad494a5106020e40b30165⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨6662,0xdebebdb537a6ece807001f20e106d03601ac0c105882a0132050024810006c02100c0050010005,32,0x27044da4bc6974a272836f40e78c6f1a5c006c0521a060dae0f343559a0433b410d0ce519d1306c1918a1b99e21392380cbc994cc17a85b3c3e51670⟩,
⟨6663,0x36460f907903a41b40d806b03040e80710330154088005,12,0x1e180730cfa99ae1dda3df4bbb8dde1bc267e4cf80f37⟩,
⟨6664,0x6c8f58e0f907903a41c20da06b030417409903a01c40c005902b0140092044020009c04802100c0050010005,31,0x49e8a1c06ff323e161c9b5923c30b84e50c578dbd0b46681c1e683de103e006c1839670312267e4cf80646286e2f503e50e251c5e67e87de0f37⟩,
⟨6665,0x6bdb5360f907083681b00d606082e813609902b012408a005,12,0x26d24e08bc693942e9436f469701cf039c31bccf11793⟩,
⟨6655,0x1b23d7b6a6f4dc1c007c83841b40d806b03041620a804c81c40d0050024810005002100c0050010005,43,0x3bb43fd19ff294a2ef420a04112b5220a041801660fde09e400d86d7079a1aacced1a0034086818ce50b3f33a2111c438983630ec19184e49793060e6824a6616cf0f9459c0701943717a86244cfc99f0⟩,
⟨6655,0x6c8f537a6e07c83c81d20e106d03181820b10540298132096047021c0e206002c81400920400108060028008,27,0x2c10d0402d902dc0594cff9a0929986808d009670001a61a4cfc99f0286e67883e50e252d9e272471799fa1c062f507de0f37⟩,
⟨6655,0x3647a9bd3703e41e40e9070836818c0c105882a014c09904b023810e07103001640a00490200084030008,24,0x3408111c4388dc505b2040829705300a6667fc006983630d267e4cf806460f9438944e499fa1c062f507de0f37⟩,
⟨6657,0x1a6ece888743f010007c83d81c20da05c029812c036,3,0x584c50e9947⟩,
⟨5336,0x6c8f5379ba07c83c81d20e106d03201820b1054024011208703881800b20500248100042018,56,0x28ce25c4ba48d2e2ef65e4cb20963a340202905100533146a66c4cd9994705b20d600b2990031fe63f4c7e02f408cc21c490c059a0b741f18cff8f372ce00214006986933f267c0a1b99e21eec3894b6789c91c5e67e87018bd41f780cdc832906920da41bca6c19d2⟩,
⟨5336,0x3647a9bcdd03e41e40e106d03201820b1054024011208703881800b20500248100042018,40,0x2dbc53c8ba295a62fb03ac875a944d275852c4cac8bbd28705ddccd819ae335a4e6c886123f248a44d489c136824305330c8019222cb8596cb2a965629b041a4b38143717a81f2871296cf⟩,
⟨6397,0x1b23d37892c38019a07c83a41c20da06082c41500a004c822010e07102d01640a0049,44,0x2026549097095c1287053349f28f7412ee3c5c7f499352f3c5fd0b8299172c70572081690341bac31940f597931b8a67d4cf199e11f0e678000698d733f267c04e48e2f336440a8a6616cf1c4a50dcb380f37⟩,
⟨6655,0x1ac8d4de9b846019e0cd04401d20e106d03601ae0c606082e81620a804c822010e05002000a0042008,26,0xa9595242582404cbfa107d08444580a58827928700f343621a04088e21c40068646286e2f504e490fb326a645c81a07ca⟩,
⟨5977,0xd91ea6c1f20f207083681ae0c606082c4150099048022010e07102d01640a00490200084030014,50,0x7ba179e12d64ee8697175c26dc4f949c912d428704b845de95a9154c4b9811c082502dc67fcbac8011306c61a4cfc99f0139264acc8499251e6e01d8c7e965820545330a1b96cf323e40d4819967017a8003487d9917323040d03e50e25⟩,
⟨6662,0x4421f808003e41e40d806b831c170087,5,0x17f02cd05f60b8291a5⟩,
⟨5977,0x3647a9b07c83c81c20da06b83041620a804c824011008703881680b20500248100042018,33,0x19ff1b8a0b6408105300a665d64d031918206860d8c3499f933e02724c9599b21e6e01d8c7e965820545330a1b96cf323e40d48198e252ce01f285ea000d⟩,
⟨5977,0x1b23d4d83e41e40e106d03041620a804c824011008703881800b20500248100042018,45,0x3bd0120353072b8fe21a5c5014897842a270a5bd0c2e17d8315e5fd0c8c05a32ca2452cbc693941bc26824bbd97932eb25960cd9102a299840ccb38000d313c67e4cf814370f943894b678e2f33f4380c5ea0fbc⟩,
⟨2869,0x6eaf3a227e05b02c415008103e01d80dc06d0300140088040014009804201800a0044010005,2,0x59a8838⟩,
⟨2869,0x1b23d37e7441f20e9070835c1820b1054021c0e206002c81400920400108060022008,44,0x277243fccd896382c742cd4bae097512be25dc6b98d7505d4321c6428c74103e321818395c81bac319408101eb1b8a67d4cf199e11f0e678000698693122635ccfc99f01c4a5b3c4e499fa1c062f507de0f37⟩,
⟨6655,0xd91eb2734824b08003e41e40e106b831816e098048022010e07103401680b205002480e806c0270120084030014,38,0xbae12d4276a08f4c860682127a66b4cd9058c042e58e004783cd103e07ac00d830733ea31947be8dc51f160044c4899f933e01918a1b8e25141a021400684660b742094b1d10ff⟩,
⟨6664,0x1babd3767fb3a39a407c83d81c20d8066830416209803881a00a004902200e806c027012008403601800a0044010005,26,0xcdd19ae2d2a5b247f10f3b12ea25dcad314871028240447d058c042e023c1e6881f00360c1c00880853122635ccfc89c9⟩,
⟨6655,0x1b23d4de9bb37424b07c83c81c20d7063030416e0b104c024011008703881a00b4059028012406c0270120084030014,34,0x8b0023d0daa108813d02790136682069719ff002260d83230e252d9e27243e305bb141a0214ced0b1b0b341f0c412963a21fe029000699f933e011982dd19d2⟩,
⟨2869,0x6c8f5379ba07c83c81d20e106b83041620a804c024011008703881800b20500248100042018,41,0xdb031543e042d18d11039e5d5c18391a3190e67fc0520533146a0bd016c816e06b005944388b351e6e61a4c4899f933e067887bb09c933f4380c7de07c60b342f505068085001a11982dd19d2⟩,
⟨6655,0x1a9dcd2092c3c019a0c704402000e106c02e8162098048023c0c00500108060010005,16,0x25a83a5c3410d2f0b1802401e6827925cc108832314370f94272423305ba⟩,
⟨6666,0x37c1a608003e41e40e807083681b00d706302fc1740b605702a014e096,7,0x5e60a4a13b427585e6ca921785⟩,
⟨6667,0x1a9d10e83e41e40e807083681b00d706082e81620a8050025811c088043812408e040,21,0xc741e1c35cc8b8919a34142ef4ad48a6b2a5408e0008800d2cb66544c9d16562d9e59c0cf18c87⟩,
⟨6655,0xd91e9bf3740f907903a01c20da06b83041620a804c024011008703881800b20500248100042018,49,0x901a5e09e8ba286d51d643ad487e93cd341667fccd683072cc631940f58dc533ea678c67419e11f0e6780c1b189133f267c032307ca139267e87018fbc0f862f502dd8a0d010a003423305ba33a45970c91190c2cac5b3c7129670⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨2869,0x3647a9bcdd03e41e40e106d035c1820b1054024011008703881800b20500248100042018,56,0x24f216d495494672732529492f99b31a14287050f9757335c66b40520a2021fe58e88cd163f0a66209451a82f405b205b81ac08b102ca21c4cff99283298595859a967030d267e4cf8143733c41f287bb0e252d9e27243e3059a17a82834042800d08cc16e8bac99d2⟩,
⟨6655,0x3647a6ecff674737424b07c83c81d20e106c03341820b705882600e20680280124088036013809004201800a0044010005,27,0x3df437119f51fd2161078802172c8a5fd004783cd103e682000d830700220214c4898f80c8c50dcce9059a146a0290cfc99f0⟩,
⟨6664,0x1ac8d4de6eb34626612584402000e106082dc10e07803001680b205602801300920450180060022008,12,0x1f0236c468698ab0daa168c13d01cf013600343230e25⟩,
⟨2869,0x1b23d4de6e81f20f207083681900c105882a012008703881800b20500248100042018,60,0x2eec4a00cd6992811f41630b1f9656011e0f341ef19ff0036682069700a40a6628d4ced02f405b205b81ac08b102ca2c6c43899e033c65e4c59a8466141a16682dd85ba0f8c1f0cbac94d833a459c0042800d306c61a4cfc99f00c8c67883e50f761c4a5b3c4e48e2f33f4380c5ea0fbc⟩,
⟨427,0xd91ea6c1f20f207083681900c105882a012008703881800b20500248100042018,58,0x96a15c134165d70a589218143e2828ae413b532186400ca601ab103e321ccd699b2060e43fcb1d163818ca3784bc98dc5104a678c582016e063833a0cf0098106d408400cd086f33aa2cd471799fa1c0627247de1670010a0034c34989133f267c0a1b8bd40f943dd871296cf⟩,
⟨2869,0xd91892c46022507c83c81c20da06c03041600a004c824010e060,42,0xa510a76257250e8a29169e250851b894997452fd43ac875a97de2f325fd0a139902323a64a49cf9a02247c654cca9106920ca44d8886136b27d64fa481a9437323266bccc29990337c5960b679670⟩,
⟨5336,0x1b23d37892c44a1e007c83c81d20e106b83201820a804c02400e206002d01640a00490180084010005,40,0x27204dc8a4916a11ee85440b0609771d6a5f783e18c852f325e78bfa036b2b900c1cb3416381bac31940f58dc533ea678ccf08f8733c059c0042989131ae67e4cf807ca1c4a5b3ccd78f37⟩,
⟨5336,0x1b23d63892c44a1e007c83c81d20e106b83201820a804c024010e07103001680b20500248084030008,26,0x50e961521fe58e8b1c082505e805b81ac059a10e26754a6c1670010a0034c3499f933e03dd8b679949335e3cdc3e30595⟩,
⟨5977,0x1500980480124014009,4,0x33a421bc506831c⟩,
⟨5336,0x6c8f58e2250f003e41e40e9070835c1900c1054026012008703881800b20500248100042018,8,0x33f453607020fbc17a85d64042800d⟩,
⟨427,0x6c8f5360f907903841b40c806082a012008703881800b20500248100042018,66,0x47e8f721fd20288482097512ee2ec8299822e04600bd016c816e06b005942cd087133aa3e1c78d842a1e1636c4c2e18ca30c05f78c5598af315a5fd0cfd05a32ca25e346fe8de12ef05360bac85950f8c2cd479b9658332066bc3bc8bb903563ef0b380011010a0034c3498d733f267c05ea19e20f943dd871296cf⟩,
⟨5336,0x118882424010007803681b00d706082e0150099048021c0c00440200084030008,16,0xb0e1bfc0181438173a05b091f9957328c6488c8e000d286e2f503e5042a⟩,
⟨6655,0xd91ea774dc24b11808444120e106c035c18c0c1054026410e06802801200880300140084022008,30,0x3fe841508223e60776821c22c005ac13c86d7046600c01e686ab3406539859f887100220034c1b19f933e019183e51888305a3e2c70299e3⟩,
⟨6664,0x36a1b23d4ee9b84121f809304801f20e9070836018209903881800a004402000c005202100c0050010005,26,0x4030f0c11da19784ba808f0b0e5398118001601740ba81768165002260d8c3498d733f267c0323143717a81f282150f37⟩,
⟨6655,0x1b50d91ea774dc21110484801f20e907083681b00d706082a013209004381c40c005002401100800300108060028008,23,0x35ccd0191a329cc2cfccff8871341066c8a6c1670001a60d8cfc99f00c8c2f503e50f762d9e61802150f37⟩,
⟨6664,0x1babd4e88c04221e00e806682000f907b83c81d20e106c035c1900ba050026c12007103001700a00480220098018006,23,0xedc63e0d2f260408cc74c87fd1e2e3ac875a8fe91e1c5e64bcf17f41f306278cfc8f7631103814cf18f37⟩,
⟨6668,0x1b50d9187e01f20f6070836018209903881a0088024,10,0x3f28efc1fc45fc0a0216682ce067e4cf816cf⟩,
⟨6655,0x1b23d4e884441212007c83c81d20e106d03601ae0c806082c4150099048021c0e206002e01400900440200084030014,50,0x491881133fc4b9811c08251e1c6820c0117f434186818cd899ca29986470c8d9918322e6634cbb991f10e421c48199034206a01c40340318066e67fc79b96700022021400699f0286e2f503e516cf195610a8cfa8f7d1f16678c4e490fb⟩,
⟨5336,0xd91ea7442220909003e41e40e106d03601ae0c806082c4150099048021c0e206002e01400900440200084030014,10,0x19b903429b05954b2b19ff2ce01f287bb16cf⟩,
⟨5336,0x6c8f53a21110484801f20f207083681b00d706403041620a8048021c0e206002e01400900440200084030014,49,0x19ba335c5a54b648fe21e76521cad3097512ee34bc480947f04600240047858c05d40058b1d19da0174234417c007302ca036858d88710b341f0c3e314d813920044006986931ae67e4cf80bd41eec6748cea8cab30c03e2ccf1842a⟩,
⟨427,0x3647a6d07c83c81c20da064030415009004381c40c00590280100042018,56,0x3402654841290ff2c742c3017502f800e60368438859a0b2a1f1879b8b352cb066bc3bc8bb929b0319408117931b8a38bccfd042a0cfa38147c5985c33a4678cc5598af315a675465505a0195606ac7de1670001a61a4cfc99f00c8c50dc5ea19de0f943dd871296cf⟩,
⟨5336,0x3757ac912587001f20f707483841ae0c105001e80e205e,14,0xa668b7e1ee82da872c0f171fd23c38bcf17f41f3059c0c7c19f9⟩,
⟨6655,0x37579ba133092c3f20f9070837c1b40d706082e80e2068030016c0a0030,13,0x16cd292425c471f0fc229625e603408646336666b4cdd19ae⟩,
⟨6655,0x6eaf53b9ba133092c3f20f907083681b00d706082e814007103401800b605002200c0022005,16,0x76e024068797451d643ad4cff989e33f25b3c33f067a0d021918cc799b1⟩,
⟨6664,0xd91e9bf37424b07c83d81d20e106d03601ae0c105d028010e071030016c0a004902200c0022008,31,0x3c144ba95c81dea361063a0d731fd25d70bcc13b521fe5874cff8c87060e6244c6b99f933e03cdccf019ad2cd059c0b6781eb33ea67847c3800d⟩,
⟨5336,0x6c8f4df9ba12588c41f20e907083681ae0c105d028010e071030016c0b205002480c0022008,34,0x6c10c701ae63a5c77a8d2f18a407400e71a08331e66c4b3414d832ae6488b3818a433f267c0a1b8e252d9e678ccf0067f0cf41a0432301eb33ea67847c3800d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨6664,0x1b2312583e41e40e907083681ae0c806082a012008703881800b205002480c0042019,42,0xb4f16a112e25fa87e117de2f3c5fd0b0e96682c7066f8cdc19b229b011980f586811c8467d41a819e11f0e21c43e18132033459c0042800d30d267e4cf806460f943894b6783280bb21f183198f37⟩,
⟨6669,0x69bb3a224b05402400e2031,2,0x4388893⟩,
⟨6670,0x33a224b05402400e205002480c403200a,9,0x4661c8412fc2ff067106a068343231437⟩,
⟨6671,0x4a00e204901800a4032005,2,0x4588132⟩,
⟨6655,0x1babd4ee6e83f20f907903a01c20da06c035c1820ba05882a0140090044021c0e2068030016c0a00490220100060008,23,0x4b5097314b134164ed48cd10ff2c74587464399ff060e0034c4899f908cc39085ea190c2cac5b3cb3819ad⟩,
⟨3154,0x6c8c1f20f207083681ae0c806082a012008703881800b20500248100042019,49,0xd8218e035cc74b8ef51a5e31480e801ce33fe598c90c077932006488b2e1656341059c0c5214370f943894b6783280f8606682ec99e019d019fc33d03500c8c07accfa99e11f0e21c4d079a0e17a80214c3499f933e01f18319800d⟩,
⟨6655,0x1babd3783e41d80e106c03581aa0c105001c40ce060028012408e030,18,0xbac0eb51d52663ccde978a2d863f884af8d73190a31d0c6b99f92d9e33a0cf199e0⟩,
⟨6664,0x3757a6f133092c2000e507083601aa0a003d01c40c0050026012406000f,16,0x1fc45d244af998c08403ac4bab8d751a1e3444c6b99f919d05d2869799e0⟩,
⟨6664,0x6c8f4de24b0e003e41ee0f207483841b00d606a830414007a03881800a00490180044010005,27,0x25e87ba0fe9299a591455b161d146a682013c809b039c0c1ccff97ea1e1c5f78bfa1670306c6244cfc99f02d9e33a0cf199e0⟩,
⟨6655,0xdd5e9bc1f20e106c03581aa0c105001c40ce060028012408e030,7,0x3cfc4ba99ff190a635ccfc8ce8⟩,
⟨6667,0xd91e8033a21fc07c83a41c20d806b03541820b105402800e206002801240880300140044010005,23,0x569841796c301c43f887828b5a0416572077a99ff060e6244cfc99f019d0678ccf001eb33ea67847c38871⟩,
⟨6672,0x6c8f4019d111883e41e40e907083681b00d606082e81620a805001e80e206002801240800300140044010005,33,0x144b177a50e09cd8eb51d444e14ba50efc1a5e07400e71a0b331e66e8cd899ae2ca26820cab99222ce050dc5ea16cf03d667d4cf08f872efa678ccf00871⟩,
⟨6664,0x6c8f4019d107c83c81d20e106d03601ac0c105d02c41500a004801e80e206002801240800300140044010005,32,0x2552348868e8ea22e945fa8697995632a65f780e70c6f34105fd0d059668337c66c8cb8196a342059c05ea16cf03d667d4cf08f872efa678ccf00871⟩,
⟨6664,0x3647a42ce883e41e40e907083681b00d606082e815009003d01c40c005002481000600280108044010005,37,0x82a12740eb84af809b02d03f8818396c333fe5fa878717de2fe859a0cdf19af0ef22ee4d0416703122635ccfc99f00f945b3c67401eb33ea67847c399db2efa678ccf00871⟩,
⟨6655,0xdd5e8033a21fc07c83841b00d606a83041620a805001c40c0050024811006002800a0044010005,17,0x15a6105e5b0c0478fe200361f940b58ef533fe0c1cc4899f919d0678ccf00871⟩,
⟨3154,0x36460f907903841b40c806082a012008703881800b20500248100042019,60,0x28962ef4a1c139b1d6a3a889c2974a1df834bc0e801ce33fe66e8cd899ae0ef26488b31965c2cb65958d04177d18a4676c2330b1c03d63908338868133ea678c1a819e11f0e67804389a0f0f860668d071670010a0034c3499f933e01918a1b8bd40f943894b6783280a5617643e30633⟩,
⟨427,0x1b23d3683e41e40e106d03201820a8048021c0e206002c8140080021,16,0x11a204c8cf19a0d10e232a86558c520f8c18cc0d5800d30d267e4cf80bd4⟩,
⟨3154,0x1bd7cd108c41b00d705c026410e044010806c028008,7,0x6c1e6816c0d40647000687ca⟩,
⟨955,0x1b50d91e9bb3a024b0fe07e83f010007c83d01e40e906d03601ae0c105402640e206802e01680a004902200c005002100c0050010005,45,0x8fd02cc63281dd801b307060e81e682240d1a159c2a70b7d1f845a70b508f741ee425d44bb8c8518e8207cbf50f0b1fd23c40bef179e2fe83e6041c966827fa59c0008987631ae19187020307312267e4cf8168c⟩,
⟨6655,0xda86c8c3f010107c83a41b00c103881a00a0030,10,0x78b8f0c1fd225dc4bb16d61fda635ccfc99f0⟩,
⟨955,0xda86c8f4dd9d012583e41e80f207483681b00d706082a013208703881a00b805a02801240880300108060028008,20,0x103e3c400b717f4077659a0cff99be337066c862919d12ce00034c348646060e6244cfc99f0⟩,
⟨6664,0x1b50d91eb1f4dc24b07c83d01e40e906d03601ae0c1054026410e07403881a00b805a02801240880300108060028008,27,0x4e6450e923b329866c878601cc1df058e840f8825146005b81ac0871077659c0042800d30d21f287bb10fb060e6244cfc99f0⟩,
⟨6667,0x37579d012583e41e80f207403681b00d7060826410e07103401800a00440180084028008,15,0x25c4b3e161d2dac5b20b1b9658337066c8629168c33a259c0cfc8646⟩,
⟨6664,0x1b50d91eb1f4dc24b07c83d01e40da06c035c1820a804c821c0e807103401800b805a02801240880300108060028008,23,0x4e6450e923b329866c8b1b963a104a28c00b7035810e2682cd041670010a0034c3499f933e01f287bb10fb⟩,
⟨6667,0x34dc24b05402400e2031,6,0x23304ca33a06728ce89a0d⟩,
⟨6664,0x1b23d6383e41e40e006d035c1820a804c821c0e206002c81400920400180084030008,19,0x68206eb0c65020437506db99fa1c083ef05ea0f761c4a3b0467081eb33ea3df4735800d⟩,
⟨6669,0x1b2312587001f20da060828013207203881640ae05002480c0010005,17,0xf171dda3fa44bb81d02dac3fb418393e91900380cc4898d733f267c07128ce1⟩,
⟨6664,0xd91eb1c1f20f207003681820a804c821c0e206002c81400920400180084030008,11,0x389c6f499fa341a6808d040fbc001a2f503e50e6b⟩,
⟨6664,0x3647a9b07c83c81c00da06082a012008703881800b20500248100042018,61,0x19ba2d9666b8a4416c91fda3cfc7f1097703981f9440a0ef811da163040f808f079a34b8183963a003602906eb0c650204083817a016e02ca11980fb8e2710e216e82d3859a0f8c6820c2198693122635ccfc99f00c8c389476199d22f9e01d867081eb33ea3df473599e2001a682c7608bd4⟩,
⟨427,0xd91e9b41f20f206d03201820a8048021c0e206002c8140080021,17,0x7c610e218ccd079a08341632a8cf18ec31d8206ac006986933f267c05ea19de⟩,
⟨6664,0x36461f808003e41e40e807083601ae0b8,3,0x5f78bcd165f⟩,
⟨6673,0x6f5f3a20a802200e805c02800a0044010005,4,0x11e006c4138167⟩,
⟨6674,0x1bd7d4e852819805c02d01400880300178044010005,8,0x80a33fc13c83b7012034bcc1b189e⟩,
⟨6675,0xdebea773a224b0f005282000e106c03241500a004c01800b805a028011006002800c0044010005,12,0x1d4c16d4b880e9e342468442cd086f1bc204086e299e3⟩,
⟨6675,0x6f5f53b9d1104878033414a09004001c20da06c03241740a804c01800b805a02801100800300108060010005,17,0xe9e287034bc37f80900b0e006c05d0165342650dc5ea07ca02043714cf1842a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨6675,0x1b23d37e7441f20f206d03241820a804381c40c00590280100042018,79,0x20e0a5283f50b6a2df8a4914cd2d2a5a847f104051dea35304150b1c1e160ef40cc0cff0b345bd482f0d2f077421bc905905a20a401a018c03373426658ccdd1959336066b8d0411a108543194bc9985c312a371471798aa315662bcc5699fa0b403ef0042800d313c67e4cf80cf92826381433e99e333c01918b2e19222998596c5ea07ca13921de4b2b17301c4a5b3c7609670⟩,
⟨6674,0x1bd7d4ee74444221d07a03a01ca0c905d02c415005c02d014008803a014007803801b00a0044010005,14,0xd0914f62b4c6254925082f308e24f448219db0c90684458e09c9⟩,
⟨6676,0xdd5ea744961fc0fd07003340f907283841b40cc06082800f407102e014008800c,19,0x52a0a1c0fc229245a70a6696952d423f8879f8d4c077a34bcc4f19f9286e5330b679670⟩,
⟨6674,0x6eaf53b9d1125888443a0f907403941c20da06c03241820b1054028010e07403881700b405002200e005001e00e0050022008,19,0x466cb881a14013013d833b1a122fe00034cfc864632445958a66165b2d9e59c0cd999ba⟩,
⟨6677,0x1babd4e87f01f20e106081d00e20680328154088005,11,0x5d3cb4a96a11e7e3f8869781cc0fca07bccfc816b⟩,
⟨6678,0x35921e00cd04001c20da06c035019a0c905d0280136060,4,0x1d4c50e0b880e9e⟩,
⟨6674,0x6d43647a9dce8892c44221d07c83a01c20da06c03241820b1054021c0e807102e01680a004d02200e005002100c8050022008,10,0x77e016b342402b8237846e001a67e4cf807ca⟩,
⟨6679,0x1b23d3788c44420f907603841b40c105f82f01740a404d82600e807103401540a004d02200c005e005,25,0x160b294a4dd4a1c138f29245a547f10d4c12ea24e8bf80ef51df86854b3818d733f267c0cf019f533c264886f099ba⟩,
⟨6680,0x37afa42cffe6eb3460c105f81a40ce0300178084036016,11,0x153851914a50daa10301f908211e2c3c50c3b0b7e⟩,
⟨6674,0x1b23d3783e41e40da064830415009004381c40c005a02c8140080021,84,0x2f3056f89da907020d25c48905919e2dd45e6c7858f0e1dea6860d0b8bbd2b4c5410ad4882f127a676c4138b1c167c67402331a12033034bcd0b196332b26670cd819ae335a68208d08dd618ca3784bc98dc51c5e6278a1b8f7633ea678433e99e333c01918b2e19222998596c5ea07ca065014ac2ec856510de21c003e1a1330d267e4cf809c90ef25958b980e252d9e59c07c38085001a1f18a098ec1⟩,
⟨6680,0x6c8f5921f808003e41e40e807083681b00b8,4,0x2efa5e34d041663⟩,
⟨6681,0x1a9d0a603300b80500250110022005,3,0x2401db8d2f⟩,
⟨6682,0xd64878039019a08003a01c20da06c03341920ba050026c10e060,2,0x8d31a16⟩,
⟨6674,0xd91e9bc1f20f206d03241820a8048021c0e206002c8140080021,56,0x29e45fc0a820efc105e31bc6a50f3f121e68640a48d2f3434658ccd81a1833b6119858e0e420ce219e8d09086f00f8684c4e494cc0ef26488b2e165b0cfa1f18b2b16cf33ea678ca098ec133c23e1ccf01670010a0034c34989e33f267c0323143717a81f287129730⟩,
⟨6675,0x1b23d64ea6f4dc10007c83c81c20da06482e8170098048021c0e206002c81580a004402000c0052021,59,0xff032e0d062334192067e023001200f04bc9803030926254c30001b3434119871798ab315e62b42998a3032c616e82cd19fa0b400b6417502ed336001f04689a181f163ef0008808530d26290cfc99f00c8c50dc5ea07ca19f25970c9116562e6038943e3016500e60034ce919d5⟩,
⟨6683,0x6b235379ba1258780220100070832414009804801e00c005a02c81400880300120060010005,18,0x69700901d3c09e82c606480060612423318ab315e16e82cd05a00c8c389467c99d2⟩,
⟨6683,0xd91eb23537a6e0f007001f20e1064830413009003881800b405902b014008804001800a4042005,52,0x1fd22da8b15065c0aac192040a0b7e309223b45de8b1b315e0f505ae84f6191c0f3428c09e21f023e007bf8dde059c006c03e05650bb214acd0d8fbc010a60d8c34987631f067e4cf8064619f253305ea16cf0f9459c0ceb87c602ca01ccce919d5⟩,
⟨6684,0x1b23cdd092c13007102d80c0052005,7,0x1f02d38e38010a61a4cfc99f0⟩,
⟨6675,0xd91ea6f4dc0f907903841b40c9060824010e07103001640a004402000c0052021,19,0x686cd09965c1c061de4d0e11022998596c3e516562e605b3c7129670286e67545ea000d⟩,
⟨6683,0xd3767444281c00db048022010006082e016209804381cc0c005002000c005202100c0050018008,25,0x152a143656e8b090bbd21f8529451808990a2c194c36a858404f810a82dd05bb0c8c50dc5ea07ca33a467540b2800d⟩,
⟨1497,0x1b23d4d83e41e40e106d03241820a8048021c0e206002c8140080021,68,0x16d43fa440a162a1246155832e15c116fc19205de8b1b0ca62d7427b0518059c15942ec9a1b30b86124c5718af13c43e047c00f7f191c323463281010136684cd0e007302ca21c4ceb87c62204380ca6607793298596cb2b16cf1f7859c0006983630d261d8c7c19f933e01918a1b87ca1c4a33e4b981a0b17a86748cea9a12⟩,
⟨6675,0xd91ea6f4dc24b08003e41e40e006d03241820a8048021c0e206002c8140088021,67,0x52207ba127812ee4e642c60d2e11f408c01ef0a20143a00c0048008f30c0006c87f963a104a1198c5598ad0204083817a02ea05da16e82cd05a003ee389c466007c343801cc0b288710f8c4408a6619283298596cb2c0fbc2ce00044042800d308661a4c6b99f933e050dc3e50e2519f25cc0d0599d233aa3b0c73599e2⟩,
⟨6683,0xdebeb23537a6e11808841e40e806d032415008804382000fe07d03881640aa05001d00c0050008,13,0xd4c1a5c25ec828893c234220a0bbb80521bc20034c6b8e25⟩,
⟨6685,0x37afac8d4de9b84120cc05401f40e205a02801100740300140044010005,9,0x405077820a013c8d4c032e02406971836⟩,
⟨6659,0x1bd7d7a6b23537a6ecd108c044220907c83c81d00da068832415009904382000fe07d03881680b205002200e8060028010806c022008,13,0x1a030d4435c8a42970f229868746e81a1b001a60d8cf1106b⟩,
⟨6659,0x36a1b23d7a6b23537a6ecff668846022110483e41e80f206d03441920a804c821c10007f03e81c40b405902801100740300140084036011,21,0x150529ec34b877e0d4c1e7e3c004bd8977127820c041403ae00e201a0d01800d31ae67e4cf81730⟩,
⟨6683,0xd9183f81f80fa03901c40c005001800a402200a,8,0x146a25c417688cc063061a4cfc99f0⟩,
⟨6659,0xd91ea6f4dc0fe07e03e41e40e006d03241700a804c821c10007103001680b20500220100060021,41,0x1a0333b44190c8e191833942cfc89a19d110e2686c215146730b866d4c5598af206a168083591300c663ef0042800d0c8c50dc5ea07ca1c4a33e4b980ec333ea3df473599e21fc43fa4cf80e27⟩,
⟨6659,0x6c8f537a6e07f03f01f20f207003681920b8054024010e08003881800b40590280110080021,28,0x102823b44bb82ea00a419c846600731bac375043881f70f8c680c006986931ae63c4cfc864634162f50ce919d51cd667887f119f0⟩,
⟨6685,0x1b23d3702a00f007203881800b605902000c0042005,10,0x3e087133f4390c6f8808530d267e4cf80bd4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨6675,0x1b23d4d84001f20f206d03241820a8048021c0e206002c8140080021,19,0x32347018c650ef2684cb2c16701c4a33e4b981a1d1cd61764cf11a0b17a868480068fbc⟩,
⟨427,0x6c8f4da0f907903681820a8048021c0e206002c8140080021,47,0x105013c8b6c085424f0c2e0367315e62b42d006740c6637b86f801f7191a0eb86328075013605a0d018fe91fc45b58b6a8fed3426687473585d93416684867c81ab1f7859c0042800d306c63e0cfc99f00c8c2f50cf119de⟩,
⟨1497,0x3647a6f12583e41b40c105001c40c005a02c8144092005,44,0x2e9e5a54b5094672fd432fc77e161d2f3c6854b1c1668337466bccd9965c33186634cc58eb22eb83758bc98dc51c5e59c0cf814371c4a36b0cf196cf1d82338462c81eb1f0e67d4cf08d2f196635cc65a99e0⟩,
⟨1497,0x6c8f4de0f906d030415009003881800b20510248100042005,15,0x17f872119fa0ce2176423304d51f781918a1b8bd40f943814cf199e0⟩,
⟨1497,0x6c8f4de0f907903681820a8048021c0e206002c8144080021,27,0x34d06b98d2f2eb8685875914cc32445df4b2e165b2cac3a08b980cab0bb25b3ccf18ec133c059c0006943717a81f287128dac⟩,
⟨6659,0x6f5f4db9a208003841b00d706402e013209004381c40c00510220084036014,13,0xeb22eb866406b98caa18a4137026a832408cc67403e50dac⟩,
⟨6674,0x69bb3a223109403e41e00e106d03601ae0c1054028013209004381a0080030,21,0xa3027460bb4a58906f066e50e05ce9034247e4914cab994632446470b38143717a85b3c87d8871⟩,
⟨6675,0x6d43647a6ed3683e41c20da06c035c1900c1054026412008703881a00c00510220100042014,22,0xbcc9a0c1d6466c8cc81a1202ca21c4ce89a032ce00034c3499f933e019183e50f761b58682c5ea16cf⟩,
⟨6675,0xd91eb274da0f907903841b40c806082a012008703881a00c005a02c8110080021,29,0x466079216e800d807c00e6059443887c6342667d40810f7d2f2637147c58085001a61a4cfc99f01c4a682c5ea19d233aa17640d58e2f⟩,
⟨6675,0x6c8f4da0f907903841b40c806082a012008703881a00c005a02c8110080021,42,0x9b7123c16304e489d004581d0043e82dd02f4026421c4ce88b3e33a035c82330d2e196a135403b0cb31954678cd099670001a61a4cfc99f0286e67783e50e251b58682c5ea19d233aa17640d596cf⟩,
⟨6686,0xd7b69bb4da0f907083681900c105401c40d206002c8144080021,19,0x13706b984472eb82344bc999e31d641de4655165c2cac32dc79b96700f9438946d616cf⟩,
⟨6675,0x1b23d3683e41e40e106d03201820a8048021c0e206002d0164080021,10,0xcf18dc51954319462c9a13343c38bc2ec81ab⟩,
⟨6685,0xd91e9b815007803881800b605902000c0042005,2,0xd0e8e38⟩,
⟨6675,0x6c8f4da0f907903681900c1054024010e0710300164080021,56,0x16304e8048b86a1078a0f34c14001b1a4e616887d0533146a10a82dd02f405b20d60099016510e2674459f19d01aea119865a8c5909aa338403b0cb31954678c7358ec334260214c3499f933e01918a1b99e233bc3dd871299d233aa6874d058bd40bb206ac0068fbc⟩,
⟨6686,0x1b23d64e69013009003881680a204401800a4042005,14,0x1e48466003616e8081007c1b8a3e2c042986933f267c00b28073⟩,
⟨6687,0x6b235379a40f004001c20c9050026012007803881800b205102200a4030005,11,0x3a782c60d2e01741368c5584660b4016e87128cf9⟩,
⟨6688,0xd91ebdb58e0e106f83500e205101800a4032005,16,0x1fd25e6072d0da71b4c3e0c7c08f80026401f0042986931f067e4cf80e5f⟩,
⟨6687,0x1b23d4de6903c0100070832413009003c01c40c005a02c81440880300148084030005,3,0x687cd0f07ca⟩,
⟨6275,0x1b23d4de6901f20e807083681920c104c024010e07103001680b205102000c0052021,28,0x191a31546329a1f31061368c5684660b4016e8d100e031d641de4b2e16561d045b3c7de1670001a2f50cf107ca1c4a36b07178cf9⟩,
⟨427,0x3647a6d07c83c81b40c1054024010e0710300164080021,36,0x792119800d85ba18ca040803e01f71cd6620c039816510e21f18898173034266874ce91a0b33aa17646d601ab1c4a3ef0b380085001a61a4cfc99f017a86788cef07ca⟩,
⟨1497,0x1a6f0a603e41e80f206d030415009004381c40d006002d01600a0049023810004200c,42,0x1db8d2f19fe5d1472b8c741d0a3ac878717992fe840b4c4a965529986634c2d10fb206840cc81a842a2eb20cdcbc981cd06a003c81390e2f2ce00214006943717a81f287378fbc33c66780b678ec1⟩,
⟨6275,0x1ac9125852015009003881a00b60580280124088005,5,0xe4210de11980c700ec⟩,
⟨1497,0xd91e9bc1f20f206d03201820a8048021c0e206002c0140080021,52,0x1fc4257cb1604bf290e3a842330e3e1c843a000d9961d146a5d046888d731aea321463a0ef51a5e07400e718830ce21a0472185d903ae02700f58ce12d9e67d4cf18cab1cde3b04cf08f8733c03ef00069891313c635ccfc99f00c8c50dc5ea07ca⟩,
⟨6275,0x1bd7d4ee7404960e106c030413205802a81400880300108044010005,10,0x3f9001b0a420f3432a14e6306c19183e50102⟩,
⟨6675,0xdd5ea774dc24b0fe07e838019a07c83941c20da066030416c0a805002040fe07603881b40ce05c028011007403801b80c805000c,9,0x8110ff020a04878b7d342834bcc3b19f9⟩,
⟨6654,0xd91eb274dda6dce8092c1f20f207483841b40d806b83201820a804c821c0e206002c01540a004401800a0042011,53,0x17451d64684c4f18b040a4225d44bb8e571e2e3a14cff0fe91e1c5f78bcc963a30045e78bfa0f98341866c8cdd99b5331a647c8151033206a01c40340337310632a80760f372ce06244c6b99f933e050dc3e516cf02040034cfa8f7d1f165a3059f90fb⟩,
⟨6675,0x37af9a212588c41b40d806b82e81700990438110042014,6,0x19b8c5220541918a1b87ca⟩,
⟨6275,0xd91eb274dda6dce8092c1f20f207083681b00d7064030415009004381c40c005802a8140088021,22,0xc418caa063003b0cff0f372cb0684c23319d02d181f18ce89670010a6244cfc99f034165b3c081000d⟩,
⟨6654,0x6c8f593a6ece883e41e40e106d03601ae0c1054028013209004381c4088040,24,0xfa228c0787163a2fe86830b2c19b2342459c0c3499f933e03dd8d058bd42d9e67d47be8165001a23304388f8b⟩,
⟨6275,0xd91eb274da0f907903841b40d8064030415009004381c40c005a0280110080021,45,0x19af2d9266ec7f11a150fca3bd840308ed2c74023c58202f408cc006c16c82ea0b3416e803999fe195401f0466018e02ca21c4c4181022f2637147c58085001a61a4cfc99f00f94682c5ea19d233aa17640d58e2f⟩,
⟨6275,0x6c8f4da0f907903841b40d8064030415009004381c40c005a0280110080021,34,0x629053a1b7a48eca0187c633a237e06ef08712cac338445a8f37061801d865519e3310659c0006989133f267c03230bd433c467783e50f760bb206ac71796cf⟩,
⟨6275,0x3647a6d07c83c81c20da064030415009004381c40c005a0280110080021,18,0x670830c1f065d6465717952f0e5088c418085001a6244cfc99f033c467780d58e2f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨6275,0x1b23d3683e41e40da064030415009004381c40c005a0280110080021,16,0x618338403b0caa33c639ac7619883001a6244cfc99f033c467782ec81ab⟩,
⟨6675,0x8c02000f207083781b00d4066828013e060,4,0x2e8a3ad47529990⟩,
⟨6676,0x3647ac908003e41e40ec07403941c20da06c03101700a4,4,0x29e066b8d0c17f0⟩,
⟨6685,0xd91eb273a00f907903941c20da06c035c1a80cd0608264120087038819c0c00500228100060021,45,0x198f337a3ad4b48974f1ee825dc79b8f173428569853594a21fd24b04961110c0b7e1de4c97191c342652c421106d704f209f023319d02d186744b38183631ae67e4cf80bd40f9431bc04d8075001a5b3c31990fb⟩,
⟨6685,0xd91eb274dc0f907903941c20da06c035c1a80cd06082a013209004381c40ce0600280114080021,20,0x2c7066c85181a1205da23304389a1d30d267e4cf807ca1eec682c5ea0075001a5b3c7c597f0⟩,
⟨6685,0x6c8f593a6d07c83c81c20da06c03201820a8048021c0e206002d0140080021,51,0x653050f99b2294a58e0b1d10ff0daa209451805bb05d40bb403e08cc04f8119843881a20f8c6874bf80d2f1df83bb465519f503a207500e78de11efa5e4c6e28f8b010a60d8c3499f933e06754d0585d903562f50717809b00ea620c00696cf⟩,
⟨6661,0xd3767404cc17008003c81c20d806a03341820b8054028013e07f03881a00c806002d01580a8050026010006002c014006002200f,15,0x63286d988fd1f8e3e044ba8d0a1a221054d02882810e42cfcce50bd4⟩,
⟨6661,0x3757a9bd3767401f20f207083681b00cd06082a0140099048021c0e206803001680b0056028012408a040,47,0x1044473816e06aa681448b8a6b2c3a52887f4907d25824b08c971a132962108836b827921f65e1413e046634126740ce50b3f2d186744b380085306c61a4c6b99f9286e682c5ea0e2f013601d4b6781cf039c07400068633⟩,
⟨6661,0xd91eb23537a6e07c83c81c20da06c03041500a004c824010e07103401800b4058028012408a040,41,0x13e51fc4116079d827912ea25dc20d0c7f2eae35d46868d111f0236b840f8a30146a05b81aa8871340a01700eb8085306c61a4c4898d733f267c0d058bd4013601d4b6781cf03a034b80e7000d⟩,
⟨6661,0x6c8f591a9bd3703e41e40e106d03601820a804c824010e07103001680b00500248114080021,40,0x12461014a5102791ae42ef4a1c04471d2e6728a6605bf247e1de4c91087210e25970b2d9656116a3cdcd0286332ce060d8cfc99f0286e67883e50f7634162f5004d80752d9e34b80e7000d⟩,
⟨6661,0x3647a6d07c83c81c20da06c03201820a8048021c0e206002d0140080021,46,0x68686d51f0209f02330dae0b7416ec40f8a30146a01700eb9a0f02dc0d5445a88710f8c68140e801ce039e32a8cf19a1d010a60d8c34989133f267c0cf119de1eec682c5ea19d233aa17640d5809b00ea620c00696cf⟩,
⟨6661,0x1b23d3683e41e40e106d03201820a8048021c0e206002d0140080021,23,0x688776846603a03e0c0798cae2f2a5e1ca111a05001a61a4cfc99f033c46778d0585d903562f507179883⟩,
⟨6275,0xd91e9b41f20f206d03201820a8048021c0e206002d0140080021,15,0x1706d68ce1039e32a8cf18e6b1d86681403a9883001a6788cef01ab⟩,
⟨6661,0x1bd7d36e6e84cc24b08003f41b00c806082dc14009904381e80e206803001700b0050025011004801e00e0050022008,17,0xe810daa343cbab974f2ade3b0c6889a1933c60240655001b01d80034c48989e⟩,
⟨1497,0x6c8f4da0f907903681900c1054024010e0710300140080021,68,0x16d41b1c41184111dda09e4635809b340a2e087f10f3b1fda25d44bb823031f661dcc300a3530b6615cc2d02ea05e8226429985871d240c60069007c119868700b2846610e2390833886810cf419fc36006610cfc390c71c1883341667542ec8fbc00220214006983630d2635cc7c19f933e01918a1b8bd433c467783e501ab⟩,
⟨6275,0x1ac912588743f81c007c83841820b105001740b404d,7,0x5134ad194cd1a7e395cb381437⟩,
⟨6661,0x3647a9d12583e41e40e106d03601920c1058828013006002d0160088005,37,0x13712a083e58b0794a5271e50e0a4915a3289a5334b508fe21bc01484c418d2f33746858cd719ad02043784d0c0dc533c667e4cf814372cb86488b2b14cc2cb65cc0b679670⟩,
⟨6685,0x1b23d64ea6f4dd9d107c83c81c20da06c03241820ba058828013609004381c40c005a02c0140088029,53,0x15a31ee825b872b944d1a0c28800480521143e58e88cd10ff08cc2c104128a303374006cd0b05ba05b20ba817699ae335a04086f0807c11a25e4cd0c0dc51f160214c3499f933e038bcb2e194c324427240b28073001a4408b2b17302d9e59c0ce919d5⟩,
⟨6687,0x6f5f591a9bcd207802000e106c032413009003401800880300148084036005,15,0x3a782c60d2e079a024000d84660a6616e816c813230d21f280b28073⟩,
⟨6689,0x1bd7cdd092c13005002681100600240108044010005,9,0x5840a5c09e800d80ae012060d83231437⟩,
⟨6690,0x35edac708003e41d00e106d036019a0c905d02e014009b04381800ac054,10,0x6de94b11d043ac8a1c17101d3c5970c911656⟩,
⟨6685,0x6c8f5360f907903841b40c906082a012008703881800b40580280110080021,47,0xf34326801b007c179807f05ba08cc68846971a221bbc2354d0f9a1d00e60594ce9087133aa6780d0287c62204380c4e494cc0ef25970b2d96562d9e3eb07de1670001a610ccfc99f00c8c50dc5ea19e20f943dd8b980e2f⟩,
⟨6687,0x12584001f20f207403681b00c90608280132087,7,0x4408a661658286e40cc8359670⟩,
⟨6689,0x1b2307e02000fe07203881a00a0030,7,0x3bb478b897212ee635ccfc99f0⟩,
⟨6691,0x37afa6e05402000fa07102801340740300140044010005,9,0x41504f225ec41400901a98065cc1b18d7⟩,
⟨1400,0x1b23d7a6a6f3a024b07f03f01f20f207003681b00c905c02a0140099048021c10007103001600a0008,49,0x55f0af035f45248a352c3037a46c20d0a2e105c146438d722eae4144b878d2e34463e60d0d964b334e1198832191c322e674059f913433a2021400698f833f23b0c73599e234163b0489817301fc4519ca1b99b5206a41ac7f499f0⟩,
⟨1400,0xd91ebd353624b07c83c81c00da06c03241820a8050026412008703881800b0050,45,0x150529ec34b877e0d4c1e083cfc4bd893c106020a01d7007100d0676883219180af0672859f913410e22354d108fe91fc45b58b6a8fed343e41acb38000d31ae67e4cf80f762e603b0cd058ec133ea3df473599e2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨6683,0xd91ea6c4960f907903801b40d8064830415009004381c40c005a02c0140088021,57,0x19ba335c5b30b330fe21e7e3fb43f2897512ee3bb440a03f411da395c32d808f078214842c2046616080f342cd05ba05b20ba800d807c119801cc0b2810210e207dc3e305782ce00214006986931ae67e4cf80646286e1f28b980e2734163b04ce917cf33ea3df473599e2⟩,
⟨6683,0x3647a9b07c83c81b40c906082a012008703881800b40580280110080021,12,0x41c5c787491a1b1c4e6874006984333f267c05ea19e2⟩,
⟨1692,0x32ee24b05402600e205b,3,0x1a7072106c0⟩,
⟨6685,0xd4e85302000f907403841b40d806482e81700a004d821c0c005c0280128088011,9,0xe82342c5c40d0c99e3001a5970c911656⟩,
⟨6685,0x3647ac707c83c81c20da064830415009004381c40c005b0280110080021,29,0x1a1c10e26754cf01a1d08cc1a704e48779343e5330b2d96562d9e3eb07de1670001a6278cfc99f0286e1f28b980e430cfc19e83230bd4⟩,
⟨1742,0x1b23d4d83e41e40da064830415009004381c40c00580280110080021,36,0x1fc40b9cb6a8fed343e3a4818c08cc34380594233087134161b38be78ec1343a37043308e431be2376471c1a1b010a0034c3498f133f267c0323143717a867883e51730⟩,
⟨6683,0x6a743c019a08003841b40d806482e814009b030016808a005,6,0x6979a1603a237846e299e3⟩,
⟨6685,0x3757a6ece8892c3800e106082e014009803881a008a030014807801e005,19,0x3f88a6683ae294a23b436a8411146016682dd82ea05da04c8c3499f902d0026c03a99d5⟩,
⟨6691,0x1bd7d37674449619e0708330182098047021c0e6045014808403c018,19,0x52b8bab907d1f8828c051a88990a30194c36a85840b761918a1b816802020034cea8f81⟩,
⟨6685,0x6c8f5edac7d3767444960f907403841b40c9060826010e07103001580a004501800a4042011,37,0x8ed08221b1816704f60a301798d119a221efe377846a9a1d084409e813c983630d267e4cf80646286e3dd80b4009b020201d400694cc2cb61f28c9716562d9e3eb07de1670⟩,
⟨6685,0x3647ac712583e41d00e106d03241820a804c024010e07103001680b00560280114060021,37,0x6530c9a146001f05e600f816e82331a1d33a421c4cea99e0343638bc042984330d267e4cf80646286e05a00808075001a5970a66165b0f946488b2b16cf1f583ef0b3807c6⟩,
⟨6676,0xda86c8f53a24b07c83c81c20da06c03241820b1050021c0e206002e0140094045,32,0x2b8253349250fe234283bf06a60f3f03a60f006979a1a32c666c0cd69a1833c66278cfc99f0286e31bc04d800d2cb85330b2d99222cac5cc0b679670⟩,
⟨6676,0x3647ac707c83c81c20da064830415009004381c40c00580280114080021,26,0xd0e087133aa6780d0a19f51efa19e833f0e38343a380c4e487c60ef2687cb2b16cf1f583ef0b38000d0c8c2f503e51730⟩,
⟨6685,0xd91eb1c49610007c83c81c00da06c03241820a8048021c0e20600280084018008,38,0xa528a1f0daa58e887f827c08cc2094518020e0b7416ec17502ed1c4e01f04661a1c10e21f18ca61a1f2cb059c0042800d306c610cc3499f933e01f28b980e6b34163b04ce917cf⟩,
⟨1400,0xd91ea6c4960f907903801b40d8064830415009004381c40c00580280084018008,19,0x389c2bc0e430f8c21c446a9a211fd25b58b6a8fed343a67c03e50f761cd66788d058ec1⟩,
⟨1400,0x3647a6d07c83c81b40c1054024010e0710300140080021,24,0x3438389c438820e0f8c5c78749057834165f3c7609a1400ea026c36705d9001a610ccfc99f017a86788cef01ab⟩,
⟨1497,0xd91ebdb4de24b07c83c81c20da06c03201820a003881800a2005,36,0x2e9e5a58b5094672fbc32fcbcf17f42c3a59a0b1c19ba335e66ccb2e198c331a662c759175c1ae634bcbc981eb196a32cccfa99e3195667847c399e02ce050dc6d616cf⟩,
⟨1742,0x6f5f5eda6dcd104001c20d806402e013209004381c40c005a028811004201b,10,0xd0181022f263714cf18caa09aa1198ce8000d⟩,
⟨6654,0x6c8f5edac9d3767441f20f207083681b00c1054028013209004381c4088040,2,0xcff1793⟩,
⟨6659,0xdeb849821806802c013009204401b00c005202100d8040010005,14,0x48203c5045c0f3400d8533103e0b64184016e002261a4c488165⟩,
⟨1742,0x6c8f4da0f907903841b40d80640304150099048021c0e206002d0110080021,35,0x22c4d01982830c06168215035809aa01d86598caa33c667f843899d10d9c18ccb38008530d267e4cf8064633c467787bb01ab2d9e682c2ec8e2f0af01f280068bd4⟩,
⟨1742,0x3647a6d07c83c81c20da06c03201820a8048021c0e206002d0110080021,22,0x2dd0466341e135465519e3343c21c43e306ce33a4682ccea85d91c5e0034c3499f933e02f503e50578⟩,
⟨6676,0x24b06402a012007102d814409200a,10,0x1b60e42146a119865e04d50d0219c43231437⟩,
⟨6685,0xdebe9b44960c805402400e205b0288110042005,19,0x14cc00d80d207920c9023308d102ca3908cf18871341667546550cab3428390c0429869⟩,
⟨1742,0xd91e9b41f20f207083681900c1054024010e0710300110080021,29,0x5ba00f8119843899d21f0603cc3e31a0b33aa32b8bca9787284439bc3670e2f343a3ef0042800d30d267e4cf80bd433c467780d58578⟩,
⟨6685,0x1b23d37892c1f20f207083681b00c806082a014009003881800a2005,5,0xe2f342817646558085⟩,
⟨6691,0xd91ebdb4db9d012584001f20f207083601900a004c824010e07103001680a2045,39,0x519c272979e2d225874cdd13b5336616fc9d1998c33166640bf80eb21df867d4bae11a321f607507be97931b8a3e2c69799e31ae632a826e04d509b41198ce819d1001a50dc6d60633⟩,
⟨6692,0x1af6d3769b73a212807c83841b40d806403041500a004c824010e0710300144080011,17,0xeb233205d70d0908d12f26678c6b98caa09b813547bb0dac2d9e682c5ea0871⟩,
⟨6693,0xd91eb274dd9d107c83c81c20da06c03041500a004c824010e07102d011408003a,24,0x2c705fc0cd90efc33ea0bd0d0901d41efa2344bc98dc51f1661a4cfc99f01eec5b3c03a800d34162f507178871⟩,
⟨6691,0xd91e9b41f20f207083681b00c806082a0140099048021c0e206002d014408a040,37,0x136e24782c609c913a028d23a0087d0d7205e834b865a8c5a196632a8cf19a25167c1198d120871344659c0c3499f933e050dccef0dac2d9e01d4cea9a0b343a00345ea0e2f⟩,
⟨6692,0x6bdb4dda6dce884a02000f907083601900a004381c40c005101800a4022008,17,0x13b52c7443fccc58a301d640bb4bae11a311a25e4ccf18d731954137026a8dac⟩,
⟨6694,0x1b23d3683e41e40e106d03601900c1054024010e0710300168080021,27,0x678c7c58caa00f8683c2dd0466344821c43e31a231c5e0214c3499f933e05b3c03a86ce34166748cea9a1d0af01f285ea000d⟩,
⟨6694,0xd91e9b41f20f207083681b00c806082a01200870388180080021,22,0x51a84e405f011984388e420ce21a047218e38344c6754d0e8646286e2f503e50f760af001d4367000d⟩,
⟨1742,0x6c8f4da0f907903841b40c806082a01200870388180080021,22,0x2dd013208cc21c4ce90c5a09aa1f18d0599d5195c50887379a260d9c3ef0006986933f267c05ea0578⟩,
⟨6694,0x6a743c019a08003841b40d806a03241740a004d81c40c0051,9,0xd341ae634bcbae1a162efa678c7590dac⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨6686,0x1b23d4de6903c0100070836019209804801c40c005a02881300880300148084018005,10,0x74f01031a5c006cd0f19f933e01f280b28073⟩,
⟨1742,0x3647a6d07c83c81c20da06082a01200870388180080021,45,0x19b12cba6590cb09960233c31bcd0f04da079211982dd1a201c5e6870ce9087133aa6780d1309c90f8c3ac8a6607793244687cb2e165b2cac3a087d617300d9c5b3c7de1670001a50dc5ea19e233bc1f286d60578⟩,
⟨6659,0x1babd3683e41e40e006d03201820a8048021c0e206002c0144080021,47,0x4fa4d010e032f0a37046e801cf340660a0c30185a1d24349c21505ba146a683c1ac087133a267407138d7508cc685065a8cbb09aa01d86598caa010a0034c3499f90c8c6788cef07ca1eec682c7608bd433c63b0cce917cf⟩,
⟨6686,0x1b23d3766e84960f907903681b00c906082a012008703901c40a2021,31,0x31bc8cf001b2cf00f242728466146a14cc2dd02ed05b201f0466007302ca21c43e187c6226059c0042800d30d267e4cf807ca1b58682cce91730⟩,
⟨427,0x1b23d3683e41e40da06082a01200870388180080021,23,0x68707138871041c1f18b8f0e92343c680cd0597cf1cd63b04367057803560034c2199f933e02f50cf119de⟩,
⟨1400,0x4960f904801c40c2021,3,0x1ec07660ee4⟩,
⟨1742,0x6f5f4de2250e004001f20db06c03201820a805002400fa0710300140080005,34,0x9f58bb70b2a27244af8c85060e3194079020b170c373c18c8ce833ea678c1a80cab33c26780b3800853122635cbc48e412f2e1a1ca1b864608b05240a5a8bd4⟩,
⟨1742,0x37560f9070836c1b00c806082a01200870388140080021,42,0x4b88a352c540bd01768bbd1e6e4fac89c03180f882ce443889bd33aa1b387f116cd337466bccab991c33186634cc80e9b2ce00214006986933f21f282bc17ba28cc5188a1b8458292052d45ea16cf⟩,
⟨1742,0x1bab07c83841b60c806082a01200870388140080021,13,0x36f0f88508871286ce010a003472094b529205198a1b8bd4⟩,
⟨1742,0x1b2307c83c81c20db06082a01200870388140080021,19,0x67543e219e02488678c74d8b862e465cc036716cf33e01f282bc14b50d0e50dc3230bd4⟩,
⟨6659,0xda86c8f4dc24b07c836c1b00cf06081c80e2050027812408803a01800a4022005,36,0x337466b8a2996681fc459083f288fa1fda3c40776808f12b831fc17e001b060e59c0c4898d728cc50dc17a17ba0a660b640b28a3505da233018c008530d267e4cf801eb⟩,
⟨6659,0x1b50d91ebdb58fa6e07c836c18209603901c40c005002481000740300148084022005,51,0x66f8a2987cb13d63dd07f695c4176412e44918e03084010446de827918ca026cd0197571aea389468500f3014807acc1b07ca2f125e5ca3319d716361a1ca1b864605e85ee85ea053305b2059451a82ed104a0ba8466186933f267c018c0085⟩,
⟨1742,0xd91e9b41f20f206082a01200870388140080021,46,0x25d16d61fda476c835940f2e6032a8d0190fa146a0bd017699f506301f104660f7d33c621c44de8b312f9e3b147358ec31d821b38042800d30d267e4cf819e233bc1f28bdd17bb28cc50dc22c1490296a06ac2bc0bd4⟩,
⟨6659,0x69b41f20e106f03701a00ca0608280132096043818009c048,11,0x35786b999711954662c8358eb41d0a3260b678fbc⟩,
⟨427,0x6c8f4da0f9079030415009004381c4080021,33,0x2f810e239ac7609a0321f42cf43e204e72c3a28d426e04d5064813946d606ce08b05178a31946228cc5240bdd14b5035615e07bb143717a86788cef07ca⟩,
⟨1400,0xf907903c41d00da06c0304080021,11,0x29acad115c229981de4b2d96582ce02f503e516d2⟩,
⟨1742,0x11804001f20e807083681b20b8,2,0xb291795⟩,
⟨6659,0x3647ac7cdd092c1c00da04c01800b005002480a4010005,16,0xbcc0d782d38eed03ee07400e781d706180214c34989133f267c04598e6b⟩,
⟨6686,0x6b235362300a404001e40f107402c00d00580288124022005,5,0x15e31ae434b826980ee⟩,
⟨6688,0x1b23d3683e41e40da06082a01200700300100042005,37,0x26f0bcc16e82331a1e340622cc65519e31cd63b0c36717210ef201ccafd08710f861f18ce90e921eba39bc71285781f7859c0c4899f933e02f50b6917fd1ec667b8cf119de⟩,
⟨6695,0x4001f20e8070836c1b00c10480180080021,13,0x19d533c01f10cf19244170c3a6c3e514b50d0e50dc3230bd4⟩,
⟨6695,0x7c83c41d00e106d830412007d0300100042005,18,0x5c3820d2bf267543e21422344e59c03e516d22f125e5c343864628c4518ca1b8bd4⟩,
⟨6696,0xd91e9bb3a210007c83a01b00ba05b82c0080021,4,0x32ae66c83bb963f⟩,
⟨6697,0x1b23d3767440e403a01b80a4022005,14,0x476880401a00b38776889901a261a4cfc99f002ca0c6004284ac⟩,
⟨6688,0xd91e9b41f20f206082a01200700300100042005,50,0x6d681cf00b80c30d0f08b31954503c712995734501ddc5181a2906301198bdc07c433c657e84388b312f9e39ac7618ec1344e3f885df946228cc1a1cbdd97ba1c826880042989133f267c0323143717a81f28b6917fd1ec667b8cf119de⟩,
⟨427,0x3647a6d07c83c81820a8048021c080021,23,0x5de874794180ef215e0a1191350f681ecc3d80ee434405ff4b690f6303561f28b38000d33dc2f50cf119de⟩,
⟨6688,0x6f5f4df9d008003841b00c104c82400e20600280100040005,25,0xb8513921a88a73002c0cfa03c818c81cf020411986e299d01c86674404298360c8c2f50cf199e027e033a06559413⟩,
⟨6695,0x3647a6fce8e6e84620f907483841b40d806082e815009904381c40c0059028013008804001800b0050011,55,0x6328c1d08fd044825d44af854e190c321440f8eff2b90375841c0dc5294a2df8a6c06ff177a5df4a1c139b226c48fc91d995732446470b38001130ec635ca1b8bd42d9e3814cf199e00c664fc00f58f8733ea6784183989133f267c018c8085001a33a06559413⟩,
⟨6696,0x1b23d3788c02000f907a03c81d20e106d0264118071028013008e030,24,0x1fc45d3c4af8d1d190a5fa8b7a0f102fbc5fd0a1399b232e065a8c6b99f933e067d4cf08ce81956504c69799e0⟩,
⟨6695,0x1b23d37e6e81f20f207483841b40d806082a013209004381c40c004001800a0040011,33,0xb9d344e655cca31a28060e023c04e009b07bc00d013f9670306c62447bb0ce803d63e1ccfa99e1344068749f80bd42d9e67e4cf80319010a00346559413⟩,
⟨2869,0x1b2307c83c81c20da06c0304160099048021c0c0040,8,0x166a655c5dc93e92ce02f50b6793f0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨6695,0x6c8f4df9ba07c83c81d20e106d03601820a804c824010e0710300100040011,30,0xae4081f16080ba816c9a2730d207ac7c399f533c20260183809b04fe272459a9836312267e4cf81a1d27e02f5018c8085001a33a06559413⟩,
⟨6695,0x3647a6fcdd03e41e40e106d03601820a804c824010e0710300100040011,43,0x3c4063a13ac21f635cca1c177d1d2e533091f9922226a5970b2d9658344e0c1c697809b006809fc18c9670010a60d8c4899f933e050dcb6799e333c067d4cf09a1d27e02f500068ce81956504c4e48b35⟩,
⟨6698,0x1bd7d4e88c42000fd07283841b00d706782f01740b8050026c132087030012403a008,10,0xcc799bd1d2e5a44697804602d86488c8e000d⟩,
⟨6698,0x3647a6fcd2092c1f20f207483841b00d7060826412008703881800b40500180080020008,48,0xfe001180a50d2f342668a834286a108b04f94b508fe22eb8257c6b98efc190a31d077f95c81bac0c1c1391670010a6140c4898d733f267c032314372d9e4fc067401eb1f0e67d4cf084661bc2073c6e299e333c000346559413⟩,
⟨6397,0x1b23d37e74737424b07c83c81d20e106d03601820b105402641200870388180040010,62,0x4e50b7d13c62c107e201da12c235d474c8e57190a31d074288382c3a3fa478817992c745e78bfa01d7205a63f4c8e14cc323e47a4819903506380cdcd151670010a61d8c4898d733f267c0a1b96cf33a468749f80ce803d632aca098f87001a67d4cf089c91b8a43ecbc98e2f1c841198cf199e0⟩,
⟨6397,0x1b23d37e6e81f20f207083681b00c105402641200870388180080020,38,0x69797451d6a011875314b10d42116019b923f23d205b0b2e16582caa63f46f097931b8a38bc7210466344e2cd4d101a1d1956504c9f81670001a67e4cf80bd42d9e678ccf019d2⟩,
⟨6688,0x69bf3a024b0cc0360182088038814009200a,3,0xd402d70e43⟩,
⟨6695,0x6f5f3a39ba12582a01300440140070030014008803c010005,6,0x2011a110b0816683231437⟩,
⟨5336,0x6c8f4df9d1cdd08c41f20f207483841b40d806082e81620a8050026010e07103001640a004402000c005001c00a004401e008,17,0x19db34202c70a6c06710d020d40d138085001a67e4cf80646286e2f506559730⟩,
⟨6672,0xd91e9bc1f20f407483841b00c1038811c0880300148090010005,9,0x15c8103e2c1017502d930d267e4cf80f37⟩,
⟨5336,0x1b23d37e74737423107c83c81d20e106d03601820ba054028013008703881800a00400180080022008,38,0xced882f163856a433894c206a05360d139a10060e023c04e008e0130026c04a027f014059c00429836312267e4cf80646286e2f50b678f3703d632acb980f87001a67d4cf09957⟩,
⟨5336,0x1b23d37e6e84620f907903a41c20da06c03041500a0048021c0e20600280100040011,20,0x341c1654a6c1a20173a4860cab994632006470b380bd41eec5b3cbac8cab2e6063f4042800d⟩,
⟨6688,0xd37e740496098038814009200a,4,0x6a016ec72199d1⟩,
⟨6670,0x33a224b0540260120071028012406200a,2,0xd070595⟩,
⟨5336,0x6c8f4df9ba07c83c81d20e106d03601820a8048021c0e20600280100040011,56,0x2d225f787f115a92fe8257c4179668082a676ccdf19b234222c70a6c068c0ce238fc3308350344e68401838d2f011e023804c009b012800d013f80a0341c6880bac81eb19565cc079b9670010a0034c1b189131ae67e4cf80646286e2f50b6799e01f0e67d4cf098fd⟩,
⟨6698,0x37afa6fcdd092c3c019a08003841b00ba054028013009003881800a00490180080022005,23,0x19c44138350341e1610202828d1ae63a5c697808f011c00d013f9a202eb20214c348646286e67800501836⟩,
⟨5336,0x3647a6fcdd03e41e40e106d03601820a8048021c0e20600280100040011,53,0x405105406606b98b1c31065c482d7059a0b4e41680348075066e09fc04800c71a5e68686559a2a014027245dc944c32c666e85ce99af336066b8cd6994632446860b2e165b2cb05954a6c1670001a60d8c4f19f933e050dc5ea0f762d9e678ccf018fd⟩,
⟨5336,0x1b23d37e6e81f20f207083681b00c1054024010e0710300100040011,22,0x74b944c173a6518c91165c2cb65960b980d731a5e32ac26e04da09aa5360b38143717a83dd8b6799e0⟩,
⟨6698,0x3757ac9cd265dc3f80f907603841980bc03881640aa050026811004001b00a0030010005,11,0x5a54a4906a11fc405286a607f00742006cc2819f9⟩,
⟨3195,0x6f5f4de0cc03881a40b805a02c814008e03e01800bc05002000f806c032005,25,0x22c0ac40fc81f2841618f431ec67f8149312661886a5188631143bd411a8c840022615870299e306a0021469799e0⟩,
⟨6699,0x35921e008003841b00cf064828013a060,2,0x7509712⟩,
⟨3195,0x1b23d37e6eb2ee24b0f0072038810007c83c81c20da06c033014008703881a40c005c02c814007c0300178080038019,43,0x41a49da105e2f363c2c7590f101dea397c41083fb07e4103c49c0d73345631ec32686a131481918a1b99f533c267486f08dc52e60468465583502f2638bc72119e333c001f0c3499f933e03e1c042800d⟩,
⟨3195,0x1b23d37e6e81f20f207083681b00c1054024010e0710300140080020,82,0x11e1a0a066e4b84a5290fd3454116004b86c418f62df8d0b8bbd2a085698ad4893d105e20a80cc007c1bac620c4e49a0533b634bc5dc996333746564d0d8b1c342c66bccd899b0335c66b4a66193a32a26488d0c165c2cb659608d0973019560d40b380011010a61a4c4f19f933e01918a1b96cf1f0e535859f19d133a003f82dd18fd33a40034bc98e2f1bc23714721046629b02f50cf199e0⟩,
⟨3195,0xd91e9bf3740f907903841b40d806082a01200870388180080020,23,0x6898a6619222cb8596cb2c17300bb231ec6f08dc51c5e3908a6b046629b059c0006943717a85b3ccf199e0⟩,
⟨5336,0x6c8f4de0f907a03a41c20d806081c40a00490148080022005,13,0x3073420026c13f84ae306c6244cfc99f002ca234018e0085⟩,
⟨6397,0x359223107c83841b40b7050026410e036,5,0x177d2c7444d8502991c⟩,
⟨6666,0x3647a6fcdd83e41e40e907083681b00c1054026412008703881800a0040,37,0xfe2225e257cb7a0f171e205f787f4977d2fe858f89fe9427336463f44c0836a13922cd49f81670010a635ccfc99f02d9e678ccf019f533c223404378cab04205cc07bb000d⟩,
⟨6666,0x1b23d3783e41e40e907083681b00c1054024010e0710300140080020,27,0xc1cd0801cf1b8a1a70d071a0a08cc536018e021019565cc0042989133f267c05ea0f7633c66780ce98165001a23404378c7b⟩,
⟨6679,0x353b9bb133092c3c019a08804001c20d805d02800e206002801240600290138080022005,15,0x3444bab86761d2e23b0697808f082200d013f809f0c8c50dc18e0085⟩,
⟨6397,0x3757a6fcdd892c4621fc0f003e41c20da06c03201820ba054024010e0710300140060020,32,0x103e3bd41839a15039e371434e0466342e63f451a8b0402dc0c704c0836a033432ac042800d306c61a4c4899f92d9e678ccf008d010de5130a1b9922⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨3195,0xd91e9bc1f20f207083681b00c1054024010e0710300140080020,86,0x1f2840f0dc223b07f486d60cec5e60a588e5f1f884ed06b99757044a58e88cd10ff307828bc51a98af0fa2168077a91a1033068140f78de12f26620cd0d8dc51c5e16e834e0466018e34bcd0d110219f263f403e09c917725130cb199ba173a66bccd819ae335a6518c911a182cb8596cb2c1a0a1f7859c00088085306c6158c34989e33f267c0323143717a83dd8b678f871c0a678ccf00165001a23404378c7b⟩,
⟨6275,0xd91e9bc4960f907903841b40d8064030415009003881800a2005,6,0x22c1478293e1354d0e8cab⟩,
⟨3195,0x6c8f4de0f907903841b40d806082a01200870388180080020,20,0x344c3a08a260b9d328c6488b2e165b2cb05cc0c418dac18f66780b38000d286e2f507bb16cf⟩,
⟨6275,0x6b1f4dc23109404001e00da06c03041740b80540280132087024810006001c,20,0x6b028b8a52887133ae52885de99d128704e6c350123f21cc0214006943717a86470c911957⟩,
⟨6397,0xd37092c15002c014007002200f,5,0x40210501a3459f8871⟩,
⟨6661,0x37afac7d37092c1e00a804801a00a00490180080022005,31,0x1068bab821c1a2260b832f067630c2085c1170411103e28d40b7035831fa0c1c047808e013600d013f807600220214c3498910c8c50dc0501836⟩,
⟨6666,0x1bd7d4ee9b84620f907803841b40d806082a0140099048021c0d005002000c0040011,20,0x29cc0238d09027f2efa0cdc89b102a001a60d8c34943717a8678cc8e0b9d328c5b3cb381957⟩,
⟨6679,0xdebe9b849619806c030413008803881a00a00300148080022005,8,0x91a16b82dd059a026461a4ce919d5⟩,
⟨6666,0xdebea774dc23107c83841b40d806403041500a0048021c0e20680280100040011,20,0x31fa023c047028300d267402d719d110e2685c90c1a0a320064707bb00a0306c682c5ea000d⟩,
⟨5350,0x1b23d4ee9b81f20f207083681b00c1054028013209004381c40d00500200080022008,23,0x23b433884111c5e0ba8cff18fd29cc023c047009b04fe61a43231437014060d8cfc99f034162f5000699e3⟩,
⟨5350,0xd91ea741f20f207483841b40d806082a0140099048021c0e20600280100040011,43,0x5490a950238326a6818b1c10fb3230645cbc998022fe847a8ce59a0c10e201d40388318066e539859a967000220214b678422014060d8d058bd4001a67d47be8f8b33c666c8d0517301e6e31eccfc99f0⟩,
⟨6666,0xdebe9b84960a804c01a00a00300100044010005,17,0x6ff11e410442c205bb05d404c8c7e808f011c09fcc348646286e67540501836⟩,
⟨5350,0x3647a6d07c83c81d20e106d03601820a8050024010e0710300140080011,22,0xce885bb10e201a418c1a0a29cc32a8d028085001a67e4cf819e233bc3dd8d058c7b03562f5079b9730⟩,
⟨6654,0x6c8f593a6ece883e41e40e106d03601820a80500264120087038816808003a,3,0x6894cff0e2f⟩,
⟨6679,0x49623106c03041700b7053028013209604801c406c010,7,0x529450d8458273248fc91d994c⟩,
⟨6682,0xd3767443f010007c83841b40d806b82e016e0a6050026410e036,7,0x645c8731a01273e58e8b1c10fa⟩,
⟨6665,0xdebeb23537a6e12583e41e40e106d03601820a8050024010e0710340158092010,49,0x461a5c1a849c2964124f40f78c8c19172478006cb28914b27286824bbd9a1a3364685c29990fa104a0b6417a016e06b001d8b380085286e67887bb16cf2d162cf87178e4202ca16e8099087133a267400069a0b30d26748cea8466⟩,
⟨5350,0x1b23d3683e41e40e907083681b00c1054028012008703881800a0040,28,0x19546824cf199fe1c062cd42dd013210e2674459f0e4233a01198a73000d30d267e4cf819de34162f50ce919d518f606ac79b9730⟩,
⟨6683,0x6f5f4dc24b07083041500a103400c004000a,5,0x34a10e216f0a6b99d5⟩,
⟨6668,0x3647a6dce803e41e40e907083681b00c105402641200870388180080011,48,0x2b7e5e78ae197f2341835c00b610fb34462cd4b3814371eec67d47be8f8b1c865a308d1991c33206670cc599af331a3ac8bae17933396678c6b984dc19541354b9816cf1b585398d0d8f37341631ec0d58bd433f267c0042800d⟩,
⟨6685,0x1bd7d64e9b84960a802200c005002000c8044018005,16,0x5863f433e81660692006c13b8085306c610c32301021b8a390c4388069⟩,
⟨6691,0x69b849611807c83841bc0d806b834019a0c6054028010e060014006402200d,11,0x3a34b1d10ff290e20e4351008d011c0034ce88871⟩,
⟨6685,0x1b23d3683e41e40e907083681b00c1054024010e0710300100050011,47,0x58e02fc97f001cc3bf063281d4343a688c2dd9a0c335e6634759175c23465e4c6e299cb1c86674443898432d9e36b069784da1ae61370cfa8f7d1f16678c65504d529cc686c79b9a0b18f606ac5ea19f933e002140069730⟩,
⟨5350,0xd91e9b41f20f207483841b40d806082a01200870388180080011,27,0x16ecd0619d1344838bc34084e4146a0bb418c0132343a61a432316cf2e605398d0d8f37341631ec0d58bd433f267c0042800d⟩,
⟨5350,0x6c8f4da0f907903a41c20da06c030415009004381c40c0040,30,0x6551a0933c6380ccff0b350b7404c843899d1167c3908ce8046629cc686cb980f37010a0034c3499f933e06778d058bd433a4675463d81ab⟩,
⟨6665,0x19d012584401f20f207403841b40d806082e813208703000c0040011,23,0x36b0759027f296244dc0471438066e66b4350123f206e44e000696552cb85130a1b99222cb05b3cb3819d1⟩,
⟨6668,0x69b849611005401400600280100044010005,5,0x18fd011e023813f80a0⟩,
⟨6685,0xd4e878033410007083601740a004d818009c04c,3,0x3a5c6b98d2f⟩,
⟨6678,0x35edac9d4d8780334100070837c1b40d806a03241740a004d818009c04c,4,0x1a0c5d70d0b1793⟩,
⟨6678,0x1af6d4d8780334100070837c1b40d806a03241740a004d818009c04c,4,0x1d2e35c86971a16⟩,
⟨6693,0xd3769b449611007c83c81d00e106d03601820ba054021c0e206001800a0040011,25,0x1a161d0432a8d0e8eb209b813546d61a0c00d211dc2dd9a0933966744438800d33bc5970a26143732445960b679670⟩,
⟨6694,0x6f5f4dda6d07c83c81d00e106d03601820a804c824010e0710300100040011,28,0x33c632a846888b5342444dccd69a092270687cc3499e233bc5954a261437324468945ce99462cb03dd8b2d96cf2ce0682c5ea1836⟩,
⟨6698,0x3647af6d36e74049610007c83a01c20da06c02e81700a004c021c0e206001800a4040011,23,0x68886550d2e33c637784689a0f00f80d2823b811c0b766744042800d306c610cc3499f933e050dccf119de⟩,
⟨6690,0x6c8f4dda6d12584001f20e807083681b00ba05c02a014009804381c40c005001800a4040011,24,0x344432a869719e31bf0377846888d5116a031cd05183633f267c0a1b99e233bc3dd818c00851c5e6870cea800d⟩,
⟨6690,0x6c8f4da0f907903841b40d806082a01200870388180080011,38,0xd0b0e821d64689026e04da1b586888d150e2f3438689818c1a25010a0034c1b186933f267c0cef19d5341631ec0d5965c28982e74ca30f762cb650dc5ea19222cb05398b679670⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨6654,0x6c8f4dda6dce883e41e40e807083681b00c10540264120087038816808003a,28,0x116a6848655113733c666b4cff1138343e61a4cfc99f033c46778d05965528982e74ca30f762cb650dc5ea19222cb05b3cb380871⟩,
⟨5350,0x3647a6d07c83c81c20da06c030415009004381c40c0040,65,0x6ab044e1a480978917124660f0a2695c1335a62b0c5794cd2d9053107f38c8e0ba0146014c0dde341e179803e011d023803f82dd007333fc059443899d71636674459f0e4233a01198d11144c173a6518c91165b2cb05398ce91a0b33aa31ecb678fbc2ce00044042800d308661a4cfc99f0286e2f500d58f76⟩,
⟨6654,0x3647a9cd3769b44960f907903a41500900388080022005,11,0x681426a8caa2e603cdccfc99f033c467787bb1a0b⟩,
⟨6674,0xd91eb1f4dc24b05402400e40710248080022005,7,0x681426a8ce133f267c07bb1a0b⟩,
⟨6397,0xdd5e9b84960f907903a01c00da06c03241820a8050026410e07101800a0040011,41,0xe5116e425ec1c88414082a1ad441418fd1f300eb8038806d00d059887f48fe23418028083219b22dac5b547f68dac226841ac8811a1f226059c0006983630a0635cc7c19f9286e5a3059f8871⟩,
⟨6690,0x1b50d91ebd358f9fece804001f20f207403681b00d7068033c19a0c906082a014009004381c40aa04001800a0040019,50,0xa4414671a400b20ad30a3510601a88b9c10f827680234047808e07bc41c0834801b20b65e6c0ea016b1772658ccb619b32fbc3bf0cd799b0335c66b48cd96662ce0610ca1b8de1020411dcc1b19f933e02f50034800d08cc6740ce891a1⟩,
⟨6397,0x6c8f4da0f907903681b00c105402801200870388180080028,50,0xd8c65023002341360a351a4e68886b90d7509b836b0d060d2e00d211dc081020e0b7607dcc7e8caa342467f823319da1c4e6740ce50e4333a221c4042800d306c610ccfc99f00356682c7608bd433c63b0ccfa8f7d1cd65398cf119de⟩,
⟨6690,0xd91892c1f20f207403681b00c9060828013208703901c40d0030,10,0x7f49a212dac5b547f68dac343e44c0b3819f0⟩,
⟨6692,0x3647a6d12583e41e40e006d03601820a8050024010e07103000a4040011,70,0xb6614881e7e16d4a3381cc295866e8cd98efc18de43e09da19ae335a466cb6c163a21fe58fc8d08fcd2cf035c869702f4041c139027284dc09b436b0ce88de11c4e68282cd05bb03ee16d8d0e1a22146a2c101768caa01a40c60d0919fe2ce0610ca1b97cf33c63b0ccfa8f7d119801f0c3499f933e039accf119de34163b04042800d⟩,
⟨6655,0x3647af4d63892c3f00f907903a41b40d806082dc14009904381c80e20680280124060008,10,0xd06805c340437a49fe99ff03d60034cfa8f7d⟩,
⟨6655,0x3647af4d4e69bb4da24b07c83c81d20da06c03041500a004c824010e07203880e8052010,37,0x13e91c0668086f493fd1f9a32f065f99ff3364685c87d0825146a0bd00f5816e06b001d865517302ce00214006986933f267c0cf119de1eec682ccfa8f7d11986744ce80466⟩,
⟨6397,0x3647a6d07c83c81b40d806082a014009004381c40c0040,50,0xd108cbd1fd23f88b6b0fed2d905960cd91a1721f4209451a82f402dc0d6003b0caa344467fc71399d10b742cf872119d008cc689003e08cc31fa59c0042800d30d267e4cf801ab1eec39accf119de34163b045ea19e31d866748be794e6⟩,
⟨6655,0x36a1b23d7a6b1f3fd9d012584001f20f207403681b00d7068033c19a0c905c02a014209004381c40aa0300140080032011,44,0x2b5e519c69002c8288028d441806a22e7043e09da008d011e02381ef107020d2006c82d979b03a805accb1996c33665f7877e19b0335c66b48cd9666308650dcce880fe08ee60d8cfc99f000d200346f091a1⟩,
⟨6655,0xd91ea6c4960f907903a01c00da06c03241820a8050824010e07103000a0040011,40,0x36319408c008d04d828d469399ff1ae435d426e0dac341834b8107006908ee03f8ced0e2703ee16f8ce50e4327e221c4b380085001a60d8c2199f933e03b0cd058ec133ea3df473599e2⟩,
⟨6669,0x36a1b23d63e7472ec26612583e41d00e006d03601920c1050826410e07103000a4040011,19,0x59e0a29105b09ca36b02468e27167238f883593e627c267e4cf814371d825f3c4660e6b⟩,
⟨6654,0x1b23d36892c1f20f207003681b00c105402841200870388180040011,70,0xa3c94672a10497ca6805b5336628744fc175d289266b8cd6994c27685998b2c105b2c7443fc8d08fcd2cf035c8697020e09c8139426e04da1b5837847139a0a03ee16d8d0e1a0d104a28c051a85bd0b7c0ba8176831800f82330cff8caa342467f8b380085001a610cc3499f933e050dcbe79a0b1d82678c76199f51efa39accf119de⟩,
⟨5350,0x1b23d3683e41e40da06c030415009004381c40c0040,22,0x43899d100f86740219046633fc63f4d0597cf1cd63b04a730085001a61a4cfc99f017a86788cef01ab⟩,
⟨6397,0x4622240e004001e20da06082e0140040,6,0x53595a22b842ee4a660bd4⟩,
⟨6654,0x6f5f59224b0db03e41c20da06082ec1500a104380a0040011,25,0x2c0d18319433e80a804d820d8bc98dc51c5e01a40818e3f0b7867484379670010a0034c218646286e535c9f81478⟩,
⟨6655,0x6f5f4de24b08003e81f20e807083681900c1054028410e06001800a4040011,24,0x23345e4cbab8e2f130234282d305bc146a04c801a035a11c232acc1b186933c66780a4f93f028f00c60042800d⟩,
⟨6669,0x3647a9d08003e41e40f107083681b00c906302e01620a6050825811808702d0090022008,29,0xd2129c058189d913b42a425e6cbef119b1a5e024000d81021bc25e4c6e28e2f001a67e4cf819b118de4678b8b996333606860cf197fd⟩,
⟨6654,0x6c8f4de24b07c83c81e20e106d03601820b1054028411808703000c0040011,49,0x12f11d828bc04788870036179807f05a61c7e6834637906f20da41a48cf105a2e2e67fc18c016533fc0214006986933f267c0ca619f533c2658ccd81a1833c667809f8143a28f0527c59e144e28a05130c9116582da45ff4b381437⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨6654,0x6c8f4de24b07c83c81e20e106d03601820b105402841200870380180060020,77,0xb6b1fd23d10bc10e5f0ade54749da0a2f2f36465c7858fe21e202080412829b0b0446748d0976e05b00b3814c08b711c23784bc981650234179818d034d01fc3714717886f0b6838f4a6b046633fc3ef0042800d308661a4c7c19f933e01918ca60f8733ea678470299ad335c6860cf199e027e050e8a4f944e28a04a48ad4144c324450dcc8316582da45ff4b381478⟩,
⟨6654,0x3647a6f12583e41e40f107083681b00c105882a014209004381c00c0020,2,0x4e499fe⟩,
⟨6654,0xd91e9bc1f20f207883841b40d806082a01200870380180080020,16,0x33fc2eb4a2618fd335e6860cf199e0286e2f50b2d99222cb05b48bfe9670⟩,
⟨6655,0x364622508003e41e40e807083681b00b8,5,0x17782f1a6820b3199af⟩,
⟨6654,0x6c8c1f20f207883841b40d806082a01200870380180080020,51,0x1b184798518025e02a0d1489e5104a160816702981392059423305e606345140a270bad02062ce443899d729ac16f0a26147827e0527ca6b98fd33fe6748cea99dd33fc0214006984330d267e4cf8143717a8596cca619222cb05b48bfe9670⟩,
⟨6655,0x1b2311284001f20f207403681b00b8,8,0x2f365de0bef178d2f42597cb3199af⟩,
⟨6669,0x1b23d646a6f3a024b0f804001e40f107402c00920300100044010005,8,0x2bc434b86b90034019860d8cfc99f0⟩,
⟨6674,0x3647a6d12583e41e40f107003681b00c1054028410e06001800a0040011,43,0x48b4b7517de2dea46786551a0d2bdc658ccac8dac336066b8cd69a0c1bc2599803481f71c4e16f8b460e4327e221e0438800d306c67e4cf80ec133c63b0ccfa8f7d1cd66788cef19a333fe5ff4b691670⟩,
⟨6692,0x1b23d63870036c19a08003e41c00da06082841320870300100052011,21,0x163a141437a45180e031c4e68a45d68e3e16724f749f313f127c259c0006943717a83b0473597cf⟩,
⟨6693,0xd91eb23537a6e12587c02000f207883a01600a804c01c80920300148080022005,12,0x1ae457882698d2e341400d0459983633f267c018c0085⟩,
⟨6693,0x6c8f4da0f907903681b00c1054024010e06002000c0030011,62,0x5e3962a28fe526c97a1449276846588d08caa344a658c87f963a336066b45180de12ccc0838d1481f71c4e57e82cd05b60b4e16f8006984333f267c0a1b99341d825f3ccf18ec333ea3df4735998833466890d090bd431fa67fccff01ab32446530b2c165b2ffa59c0b690f6329cc67b8cf119de⟩,
⟨6694,0x1b50d91eb1f3a024b08003e41e20e807383801b40d806302e014c09804b0180038005,12,0x275066b4bcd9666041c1bfc713868d1c86610ccfc99f0⟩,
⟨6674,0x3647a6d07c83c81b40d806082a01200870300100060011,69,0x122d29a02828cd685722c8458fc5181a29344c5c44697008e015c006c8d10c6a19543c4041008250b0422cc16c02ce09ec0a60099834a0bcc03f8d129a2406300594d090fbc010a0034c21986933f267c0323143717a86530c910ec133c63b0ccfa8f7d1cd667f80d599a331fa67fcb2d96582ffa5b487b194e633dc6788cef1670⟩,
⟨6674,0x1b23d3683e41e40da06c03041500900438180080030,55,0x51249d413b5104a16081670298335a5e6c8d285e600e605acb33020e10e23c407768e2733a203f80d10e4233a010c8233846634240034c21986933f267c0a1b8bd41d826748be799f51efa39accff01ab31fa67fcb2d96582ffa5b487b194e633dc6788cef1670⟩,
⟨6692,0xd91eb23537a6e10e87c03800f907903c41c00d806b830415005502481000620280100064022005,38,0x9d48c872c540c18af10bc7079434b8b1d147f0dfe160800d80a410721a88346829906920488087860a039e59c00429843312267e4cf8064617a85b48bfe89c933a221c407f0069⟩,
⟨6693,0x10e87783801a008003e41c00da06c035c19c0c606082dc1600a104c024010e040,12,0x178e51fcb1512f4293651249da963a21fe59c0a1b8bd4⟩,
⟨6692,0x3647a6d07c83c81b40d806082a01200870300100050011,58,0xd8c65023002341360839344a46588d08caa3448658ccd819ad2ccc083803480fe03ee389c2df0e4310e20214006984333f267c0c9a0ec133c63b0ccfa8f7d1cd667f80d5998833464f745d689c934246488a1b8bd431fa67fcb2d96582ffa5b487b194e633dc6788cef1670⟩,
⟨6694,0x69b84960c10540284062018,2,0x2cc05be⟩,
⟨6698,0x3647a6dce803e41e40f107003681b00c1058024010e06002c810005c02c0120064022008,49,0x1a2511ce46588d09963011a32a8cd819ad002a31943051666041c0d900fb8e2733942cfc7218085308667e4cf819341d82678c76199f51efa39accf119de3310668c9ee8bad324450dc5ea18fd33fe596cb2c17fd2da459c007f000d⟩,
⟨6692,0x1b23d3683e41e40da06c03041500900438180080011,43,0x7dc3ed06710cda2c782561a2a023a179825404a606300594d120085001a610ccfc99f00c8c4f745d689c9324450dcd131a1231fa67fcb2d96582ffa5b48b380ec133fc3d8ccf719e233bc53980d58bd4⟩,
⟨5350,0xd91e9b41f20f206d03601820a8048021c0c0040,71,0x15e8a520a3111f468941e991962342006c655196318ca182814c19b0335a04742f3007302ca5998107087133ae2c6c0fb8e2733a22cf872119d008cc689007f1a2627ba2eb44e49a1231fa668ccc419ff33ea67487be99e32f9e39ac7618ec133fc64d0c91165b2cb05ff4b690f6329cc59c000699ee308667e4cf8143717a86788cef01ab⟩,
⟨6674,0x6c8f4de24b07c83c81d20a8048018404000a,17,0x66804e65d6465c126319563b30b980f471e6e3ef0c6019f933e019187710f87⟩,
⟨6692,0x37af9ba12582a013005001800a004001800a0044010005,8,0x344e023804d827f014060d8ce885bb⟩,
⟨6698,0xdd5eb244621c008003e41820b1054028012007103081000600280100060022005,42,0xc0e93752c1e3f889c794a5072a1b1036a85840182541049212fc2b822ef41c40068344821c00810de1163867446e2859a0b76169cc1b185033f21918a1b99d21dc83dd8766194629982f50b3804de⟩,
⟨6700,0x6b273a024b08c018404001c00c805001e008,6,0x14c84090c361a347218646⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨6701,0x6eaf4de1fc0e004001f20e806082c414007103081680880400100064022005,28,0x2b4c5a68a268e57335a2ef4290945b2d4260745820fe2195602a82790dc506a0186cb380085308667e4a1b8bd433c6678026f00fe⟩,
⟨6698,0x1babd3788c43f81c008003e41d00c105882a014009003881840800300140080022005,37,0x161d2c5434405de8d752d4210147f10fe934223b2876586710d021708d169a2c0120023804d827f00d203f8d1500a009bc59c0c1b1843318067e432314371dc42f50cf199e0⟩,
⟨6701,0x3757a6f12586d833810007c83a01b40d806082c41500a0048021c0e20610140080020008,57,0xe570ebe49e076592a908b04e647f4944d294a57f050e0a2013f041b48290e5f32c634bc9da99b0335a07b8b1d163c23421608582083819560a64020026c04e859c00429843318067e4a1b8ee233a2674030d8dc501fc16e8ce90ecc001a5e4c7178e4208cc3b90cf199e0⟩,
⟨6698,0x3757a6f11887f03b810007c83a01b40d806082c41500a0048021c0e206102000c0050020,58,0x2b484ea0c9a2c1036207560a4250f072b8d9f20a45b30cb195a633604bf0a2d95c123423f885de8cab09e40e6c037807500d00cdcd168de12f2603f86e2861b1c5e16e8721046634540034c2198c033f21918a1b8ee217a8674877219e333c03dd8766165b2ce06530c941946⟩,
⟨6701,0x6c8f4df9ba12582400e206101800a4040005,45,0xb131d943b2c68818e80ea235d41b3808f081c0a34061027f0140161006404de0178119857d0a351b8a16e82cd02d905da687003985e511a00594042983630d26300cfc99f00c8c50dc77119d233c667807bb0ecc⟩,
⟨6698,0x1b23d3784001f20f206d03601820a8050024010e0710308100060020,14,0xd150bb93376660ccff96582ce067c0d090085345a3b905ea000d⟩,
⟨6702,0xdebeb2737424b04001f40e20610180080022005,16,0xb08175405f040e1b8a199c3ad80a009bc60d8c2818c00c8c50dc7710ecc⟩,
⟨6698,0xd91e9bc1f20f206d03601820a8050024010e0710308100060020,30,0x37e064d0ebe053030d8dc50b7439082331a2e1c9c3fa47f116d62daa3fb4d15000d318067e4cf80646286e3b885ea19d21dc8678ccf00ecc⟩,
⟨6703,0x6c8c2000f907903a01b40d806082c0140040,3,0x2ee4cff9670⟩,
⟨6704,0x1ac9125858010007d0308140040019,4,0x1b8a17543ad8ee2⟩,
⟨6698,0x6c8f4de0f907903681b00c105402801200870388184080020,42,0x2b1064d09d4186c51a86b515f439086938b4c08cc35d44d704de1af234e4d180e4e1fd23f88b6b16d51fda68bc07f0595139268a87661843318067e4cf80646286e3b90cf199e034242f50042800d⟩,
⟨6698,0x6c8f58fa6f07c83c81b40d806082a01400900438184080020,15,0x63f4cff965b2cb03d147b19a2a34243e1c7de1670010a0034cf70bd4⟩,
⟨6666,0x6f5f4dc24b05401c40d00610180080022005,9,0x19d10b7621c40348318341413780428ecc⟩,
⟨6666,0x6f5f4dd9a412582a01200710340184040005,10,0x438813233a216e8ce80466341461a47661a0b⟩,
⟨6705,0x1a6ecdd092c2200a804c02400a00300100060022005,13,0x8e0b0809fc019007310e267442dd059a0b761918a1b99d2⟩,
⟨6706,0x6c8f4dd9ba12582a01200710308080022005,30,0x3238411081213d816702981efe023c04705e6343823300b2827f341801a407f1a3101401378c1b184330d219187661a0b34146748cfc99f0⟩,
⟨6707,0xd91e9bb3a210007c83c81b40d806082a014007103481000740300100064020005,39,0x58a87e10a302d3c04bcad30923289a5704cd68bbd2d9060745ae85d00a303e046ef0b1b0bcc23300b28447337666d4a661a2f33fe596cb38184330d267e4cf8143717a83cdc07f19d7⟩,
⟨6666,0x6c8f4dc0f907903681b00c105402801200710308100040005,22,0x6ef05d011985b544389a3333a216e859f19d008cc68c8d051a0b1d98610cc3499f933e02f50ce90ee4⟩,
⟨6666,0x3647ac707c83c81b40d806082a01400900438184080020,12,0x31fa67fcb2d96582ffa5b487b19a0a345459c000699ee⟩,
⟨6698,0x6eaf593a00ce887f02000f907903a01b40d806b83501920c606082f01740b1054028413609803080a004001d00a0044018005,23,0x582cb1d1375335c4ed0a82145b303a51249e1882f1fc44e3ca1c06af01780e54362185033f26488b2c1670⟩,
⟨6707,0x3757a6f12587f03d810007c83a01b40d806082a014208703881840600280100070030011,50,0xb7a95962882607490590521fc459e01d70917162c1d444139440081c03082c6058431801918a1b8ee233a43dd805018360b6c1668ced08700b7c0cdc0340071234232ac0359a240204371426f19f9001a5e4c71785a71d983b90cf199e0⟩,
⟨6698,0xd91e9bc49610007c83c81d00da06c03041500a104381c40c20300140080030011,39,0x5290a1c1a2a0d8868cccdd9999324467fcb2d96582ce050dc2df0de133b62c702cd05b6071001a0ce911a1195601acd1201021b8a1378cfc99f0001a5e4c71785a71d983b90cf199e0⟩,
⟨6702,0xdd5eb2449610107c83040e20610180080022005,6,0x7f11a2e2daa3fb4cfc8ee4⟩,
⟨6707,0x3757a6fce887f036c0f907403681b00cd06082f815009b04381c40c205a02200a0032011,24,0x20a4658c4fc19b02c74516c41c11a11fc40ce4655979309e437141a80e2f010a610ccfc99e333c0137807f000d⟩,
⟨5864,0x1babd37e7444961fc0e706d833410007c83a01b40d806683041740b1054028410e0710308110058028010006402200f,42,0xa2492cf28705ba08cf14412d98658cb8791a02b4c66c06b98d75105e6074b32840533b63f887f4882716383b2876592630ce217083341a3329a059c0c6019f90c8c50dc77119e333c03b3026f0422⟩,
⟨6707,0x3757a6fce888c43f810007c83a01c00da06c03341820ba054028413609004381c40c205a02200a0032011,23,0x56bc53594412b884bd0c0e883828903f8819c9a3309e43714042984333f2678ccf00ecc329864d007f000d⟩,
⟨5864,0x1b23d3783e41e40da06c03041500a1048021c0e206102000c0040011,52,0x1a2035d45e584051fc4209c76506710d021708d1996e81a5e68b0048008f011c026c13f8b9d00d203f8cdd9973328c6488ca61a2a33fe596cb2c1a2e01401378b38183630866300cfc99f00c8c50dc7711a12010a678ccf00f76345a3b905ea000d⟩,
⟨6698,0x6f5f4df9d10db04001f20e806d036017c0a804381c40c205a0140080032008,24,0x20a4658c69789f8336007b8b1d163c23422c1041c0cab008009b013a0085001a610c6e2861b2f2638bccf199e0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨6702,0x1babd37892c3f80f907403601ae0c1050821c0e206102d0080020009,37,0x43a0ad214ec1c8875616082d686a3051a1a5e41486cf99633360516c8d08fe2195613c8037807500d00cdcc2818c033f21918a1b8ee201fc00346e2861b33c667802190ee4⟩,
⟨6707,0x1b23d3784001f20f206d03601820a8050824010e0710308100060020,65,0x15af288260745a7881e07e43b2c204829d1a5e24f05358fe90daa11600f7091e2b8858a8a240b7e16082be841c1a2a053201001361a2e173a66ecca3194c33fe596cb2c1670308663e0cfc99f00c8c50dcd0900851eec2cf807f0dc50c3610c843819d133a068b400697931c5e390823316e817a83b90cf199e0⟩,
⟨5864,0xd91e9bc1f20f206d03601820a8050824010e0710308100060020,26,0x37e043a0ebe05307270fe91fc45b58b6a8fed3466186c6e28e4208641198b74000d318067e4cf80ee41dc42f50cf199e0⟩,
⟨6707,0x6c8f4df9d012587f03801a008003041700a104801c40c20310100064022005,52,0x1df85a403f18fe2136c26e004d87580cce09e0a200d2f044c68b097a01ee30740a6408994a416081fbc1b3861b1b8a082418181b5167e390cce88011010a60d8c2198c033f267c032314371dc4678ccf019f533c23b304e480fe09bc12d825a0069⟩,
⟨6670,0x3647a6f12584001f20f206d03601820a8050824010e07103080c4040011,49,0x7511cbe3b2c9da8fe9335a58e8b15163c0b0420e08d0829906725e4cd15061b1b8a38bc3388cab097e6838d1999bb32686530cff965b2cb059c0c2198c033f267c032314371dc4684804299e333c003f826f04ae00d200342ca8ecc⟩,
⟨6670,0x1b23d37892c1f20f206d03601820a8050824010e07103080c4040011,13,0xfe234605b547f69a0e09bc6300cfc99f033c667802ca8ecc⟩,
⟨6698,0x1b23d37e68c49610007c83c81d00da06c03041500a104381c40c205a0188080032010,59,0x1f8c77e0c66135a26b88cd875f0cce5c3c765829d1a5e4ea47f499ad0daa07b8b1d162a2c784684a240582160820e06559a2a053201001360274345c66ecca619ff2cb059c0c600646286e3b9077119f533c203f8ce88dc52f2638bc08e83490c36678ccf0184333f267c0042800d⟩,
⟨5864,0x6c8f4de0f907903681b00c105402841200870388184080020,31,0x1bf021d075f029839387f48fe22dac5b547f69a2a0c36371472119d008cc68382ca96e81d986300cfc99f01dc83b88d090bd4010a0034cf199e0⟩,
⟨6670,0x3647ac912587702000fd07d03e41e20e807003601a80bc05d82e0138099,5,0x143c28023e907de1437⟩,
⟨6698,0x19d108802a00c205001d00c005002000f8044010005,4,0x104e023c060827f⟩,
⟨6702,0x34de10007c83a01b40d804c81840a2011,3,0x328826a0dac⟩,
⟨6670,0xd91e9bf3a224b0ee06682000f907883a01b40d806a03041500a104c82400c20300140080022005,27,0x5c4c6510cab1ae601ac2021a2a014068b836a8208341c5a0c59e143a27ba4f989f09670306c67e4cf814371dc83b88cf199e0⟩,
⟨6707,0x23107883041740b1,3,0x29acad115c2⟩,
⟨6670,0x1b23d37892c2000f907903c41b40d806082a014209004381840aa0300140080030011,38,0x8cb19631ae666c0cd6840b2d7c5290655838800d601a0d1200a009c068cc2db1a0e02043784c1b19f933e0674877219e333c0596cc9116583306668ccff9a12010a0034b3805be⟩,
⟨6708,0xcdd092c3340da06082840b6018,7,0x4f7434605a70d8019843231437⟩,
⟨6702,0x34de10007c83c41d00da06c033413206102d00a402200a,5,0xca22e2233e41b01a2e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<105 then (if page<52 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then 0x6e680001b0035341a00d0d060033006468a80188030005e00b8d02002d342200b0d12002b344e00a80148028004e0098012802400460084010001f003c007400e001b0034006400c0017002c005400a001300240044008000f001a0030005800a001200201250007000c00140020003051c00080008000 else (if page<2 then 0xe801cc039007100e001bc037006d00d801ac035006900d0019c033006500c8018c031006100c0017c02f005d00b8016c02d005900b0015c02b005500a8014c029005134060140027804e009a6840026004b009401240240047008c01140220043008409bc23f0040007e00f801e803c007600e801c19fc else 0x16602c805880b0015e02b805680ac015602a805480a8014e0298d1880a50148028c05100a10140027c04f009d0138026c04d00990130025c04b00950128024804980910120023c047156f011a0230045808a011202200438086010a021004180820102020003f807e00fa01f003d807900f001dc03b0075)) else (if page<4 then 0x343203b007580ea01d203a007380e601ca039007180e201c2038006f80de01ba037006d94b801b4036406c1a2901ae035806a80d401a6034806880d03464033c06700cd340a033006590890194536006480c8018e031806280c40186030806080c0017e02f805e80bc017602e805c80b8016e02d805a80b4 else (if page<5 then 0x25804ac09501290250049c09301250248048c09101210240047c08f011d0238046c08d01190230045c08b01150228044c08901110220043c087010d0218042c08501090210041c08301050208040c0810101020003fc07f00fd01f803ec07d00f901f003dc07b00f501e603c807880f001de687807700ed else 0x2d205a00b3816602ca05900b1816202c2057c0af015d02b8056c0ad015902b0055c0ab1a2d02aa05500a9815202a205400a7814e029a05300a5814a029205200a38146028a05100a181420282050009f813e027a04f009d9270027404e409c0137297804d809a8134026604c8d078131026004bc097012d))) else (if page<9 then (if page<7 then 0x350069c0d301a4034606880d081a0033e06780ce819c24ca066c0cd01990330065c0cb01950328064c0c901910320063c0c7018d0318062c0c501890310061c0c301850308060c0c11a1c030206000bf817e02fa05f00bd817a02f205e00bb817602ea05d00b9817202e205c00b7816e02da05b00b5816a else (if page<8 then 0x3c8078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d103a0073c0e701cd2b9007300e59a07342a07280e481c8034a071c0e301c50388070c0e11264038207000df81be33fa06f00dd81ba037206e00db81b6036a06d00d981b2036206c00d781ae035a06b00d501a9 else 0x4440884110021f043c087410e021b0434086410c0217042c085410a021304240844108020f041c0834106020b04140824104126f040c081c102820404060808100820003fe07f80fe81fc03f607e80fc81f803ee07d82ec81f503e807cc0f901f103e007bc0f701ed03d807ac0f501e903d0079c0f301e5)) else (if page<11 then (if page<10 then 0x4c8098c130826004be097812e825c04b6096812c825804ae095812a825404a609481288250049e0938126824c049609241240247048c0914122024304840904120023f047c08f411e023b047408e411c0237046c08d411a0233046408c4118022f045c08b4116022b045408a41140227044c08941120223 else 0x5480a8c15102a105400a7c14f029d05380eec14d829a05320a6014b829505280a4c1490290051e0a34146028b05140a24144028734580a18142828405060a08140828004fe09f813e827c04f609e813c827804ee09d813a827404e609c843b827104e009b80de826d04d809ac135026904d0099c1330265) else (if page<12 then 0x5c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4416802cf059c0b3416602cb05940b2416402c7058c0b1416202c305840b041600262057e0af815e82bc05760ae815c82b8056e0ad815a82b405660ac815882b0055e0ab815682ac18a40aac15502a905500a9c15302a5 else 0x6400c7c18f0a0d063a5d6418e031b06340c6418c0317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307060c0c14182030306040c0418002ff05fc0bf417e02fb05f40be417c02f705ec0bd417a02f305e40bc417802ef05dc0bb417602eb05d40ba417402e705cc0b9417202e3)))) else (if page<19 then (if page<16 then (if page<14 then 0x6b80d6c1ad035906b00d5c1ab035506a80d4c1a91a1234360d441a8034f069c0d341a6034b06940d241a40347068c0d141a20343068405801a09a2e06800cfc19f033d06780cec19d033906700cdc19b033506680ccc199033106600cbc197032d06580cac195032906500c9c193032506480c8c1910321 else (if page<15 then 0x7360e681cc8398072e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388070e0e181c2838407060e081c0838006fe0df81be837c06f60de81bc037706ec0dd41ba037306e40dc41b8036f06dc6850d10036d06d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d else 0x7b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f18d1183c507880f0c1e103c107800efc1df03bd07780ee81dc83b8076e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c)) else (if page<17 then 0x836106820c8418082e105820a8414082610482088410081e1038206840c081610282048408080e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f807ee0fd81fa83f407e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc else (if page<18 then 0x8b6116822c845808ae115822a845408a611482288450089e1138d0b844d0898112c22504490890111c22304450888110c2210441088010fc21f043d087810e821c8438086e10d821a8434086610c82188430085e10b8216842c085610a82148428084e10982128424084610882108420083e107820e841c else 0x932126024b8496092a12502499a09092412442480379091e1238246848c091612282448488090e1218242848409061208240848008fe11f423e047b08f411e423c047708ec11d423a047308e411c4238046f08dc6838236846c08c611ac235046908d0119c231046608ca1190230046108be117822e845c))) else (if page<22 then (if page<20 then 0x9b0135c26b04d509a8134c26904d109a0133c14884ce099a133026584ca099249a826384c6098a131026184c20982130025f84be097a12f025d84ba097212e025b84b6096a12d025984b2096212c025784ae095a12b025584aa095212a025384a6094a129025184a20942128024f849e093a127024d849a else (if page<21 then 0xa30145c28b05150a28144c28905110a20143c287050d0a18142c28505090a10141c28305050a08140c28105010a0013fc27f04fd09f813ec27d04f909f013dc27b04f509e813cc27904f109e013bc27704ed09d813ac27504e909d0139c27304e509c8138c27104e109c0137c26f04dd09b8136c26d04d9 else 0xab0155c2ab05550aa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a105410a8014fc29f053d0a7814ec29d05390a7014dc29b05350a6814cc29905310a6014bc297052d0a5814ac29505290a50149c29305250a48148c29105210a40147c28f051d0a38146c28d0519)) else (if page<24 then (if page<23 then 0x344c165c2cb05950b28164c2c905910b20163c2c719fa0b1a16302c5858a0b1216202c385860b0a16102c185820b0216002bf857e0afa15f02bd857a0af215dc2bb05750ae815cc2b905710ae015bc2b7056d0ad815ac2b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d0ab8156c2ad0559 else 0xbac17542ea05d30ba417442e805cf0b9c17342e605cb0b9417242e405c70b8c17142e205c30b8417042e005bf0b7c16f42de05bb0b7416e42dc05b70b6c16d42da05b30b6416c42d805af0b5c16b42d605ab0b5416a42d41a340b4e16982d285a40b4616882d085a00b3e16782ce859c0b3616682cc8598) else (if page<25 then 0xc2c185430a06130c241844308060f0c1c1834306060b0c14182430406070c0c181430206030c04180430005ff0bfc17f42fe05fb0bf417e42fc05f70bec17d42fa05f30be417c42f805ef0bdc17b42f605eb0bd417a42f405e70bcc17942f205e30bc417842f005df0bbc17742ee05db0bb41760d1805d7 else 0xcac195432a06530ca41944328064f0c9c1934326064b0c94192432406470c8c191432206430c841904320063f0c7c18f431e063b0c7418e431c06370c6c18d431a06330c6418c4318062f0c5c18b4316062b0c5418a431406270c4c189431206230c441884310061f0c3c187430e061b0c34186430c0617))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then 0x31061a5434a06930d241a44348068f0d1c1a34346068b0d141a2434406870d0c1a1434206830d041a04340067f0cfc19f433e067b0cf419e433c06770cec19d433a06730ce419c4338066f0cdc19b4336066b0cd419a433406670ccc199433206630cc41984330065f0cbc197432e065b0cb4196432c0657 else (if page<28 then 0xdac1b5436a06d30da41b4436806cf0d9a1b3036586ca0d921b2036386c60d8a1b1036186c20d821b0035f86be0d7a1af035d86ba0d721ae035b800e0d6c1ad435a06b30d641ac435806af0d5c1ab435606ab0d541aa435406a70d4c1a9435206a30d441a84350069f0d3c1a7434d869a0d321a6034b8696 else 0xe2a1c5038987120e221c40387870e0e1a4ac8386070b0e141c2438407070e0c1c1438207030e041c0438006ff0dfc1bf437e06fb0df41be437c06f70dec1bd437a06f30de41bc437806ef0ddc1bb437606eb0dd41ba437406e70dcc1b9437206e30dc41b8437006df0dbc1b7436e06db0db41b6436c06d7)) else (if page<30 then 0xea21d403a7874e0e9a1d303a5874a0e921d203a3874634145ba063d99fe0e8a1d103a187420e821d0039f873e0e7a1cf039d873a0e721ce039b87360e6a1cd039987320e621cc0397872e0e5a1cb0395872a0e521ca039387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a0e321c6038b8716 else (if page<31 then 0xf1e1e383c6878c0f161e283c487880f0e1e183c287840f061e083c087800efe1df83be877c0ef61de82bc07790ef01ddc3bb077503561dd03b987720ee21dc03b7876e0eda1db03b5876a0ed21da03b387660eca1d903b187620ec21d803af875e0eba1d703ad875a0eb21d603ab87560eaa1d503a98752 else 0xfa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c3e107c10f801efc3df07bd0f781eec3dd07b90f701ed83da87b40f661ec83d887b00f5e1eb83d687ac0f561ea83d487a80f4e1e983d287a40f461e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e583ca87940f261e483c88790))) else (if page<35 then (if page<33 then 0x1020203c407080d1018202c40508091010201c40308051008200c401080110001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d1 else (if page<34 then 0x10a0213c427084d1098212c42508491090211c42308451088210c4210841108020fc41f083d107820ec41d0839107020dc41b0835106820cc4190831106020bc417082d105820ac41508291050209c41308251048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c4090811 else 0x11222240447888e111a2230445888a111222204438886110a221044188821102220043f887e10fa21f043d887a10f221e043b087510e821cc439087110e021bc437086d10d821ac435086910d0219c433086510c8218c431086110c0217c42f085d10b8216c42d085910b0215c42b085510a8214c4290851)) else (if page<37 then (if page<36 then 0x11a2234046788ce119a233046588ca1192232046388c6118a231046188c21182230045f88be117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a21142228044f889e113a227044d889a1132226044b8896112a22504498892 else 0x12222440487890e121a2430485890a121224204838906120a241048189021202240047f88fe11fa23f047d88fa11f223e047b88f611ea23d047988f211e223c047788ee11da23b047588ea11d223a047388e611ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d611aa235046988d2) else (if page<38 then 0x12a225404a7894e129a25304a5894a129225204a38946128a25104a189421282250049f893e127a24f049d893a127224e049b8936126a24d04998932126224c0497892e125a24b0495892a125224a04938926124a249049189221242248048f891e123a247048d891a1232246048b8916122a24504898912 else 0x1318262c4c509891310261c4c309851308260c4c10981130025fcd11097e12fa25f0934926b12f649b04bd0979344225e04bb897612ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af895e12b8256cd14095a12b225604ab895612aa25504a98952)))) else (if page<45 then (if page<42 then (if page<40 then 0x139427244e409c7138c27144e209c3138427044e009bf137c26f44de1a0b099026ec4dd09b9137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a51348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c909911320263c4c7098d else (if page<41 then 0x141228205038a06140a28105018a021402686850009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb else 0x149429245240a47148c29145220a43148429045200a3f147c28f451e0a3b147428e451c0a37146c28d451a0a33146428c45180a2f145c28b45160a2b145428a45140a27144c28945120a23340228845100a1f143c287450e0a1b1434286450c0a13142e285850a8a14142428445080a0f141c28305058a0a)) else (if page<43 then 0x15162a285448a88150e2a185428a8415062a085408a8014fe29f853e8a7c14f629e853c8a7824da29dc53a8a7414e629c85388a7014de29b85368a6c14d429a45340a6714cc29945320a6314c429845300a5f14bc297452e0a5b14b4296452c0a5714ac295452a0a5314a429445280a4f149c29345260a4b else (if page<44 then 0x15982b2c5650ac915902b1c5630ac515882b0c5610ac115802afc55f0abd15782aec55d0ab915702adc55b0ab515682acc5590ab115602abc5568aac15562aa85548aa8154e2a945520aa315442a845500a9f153c2a7454e0a9b15342a6454c0a97152c2a5454a126715262a485488a90151e2a385468a8c else 0x16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae515c82b8c5710ae115c02b7c56f0add15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3c5670acd))) else (if page<48 then (if page<46 then 0x169a2d305a58b4a16922d205a38b46168a2d105a18b4216822d0059f8b3e167a2cf059d8b3a16722ce059b8b3616682ccc5990b3116602cbc5970b2d16582cac5950b2916502c9c5930b2516482c8c5910b2116402c7c58f0b1d16382c6c58d0b1916302c5c58b0b1516282c4c5890b1116202c3c5870b0d else (if page<47 then 0x17162e285c48b88170e2e185c28b841706539859a8b8217022e005bf8b7e16fa2df05bd8b7a16f22de09330b7716ec2dd45ba0b7216e22dc05b78b6e16da2db05b58b6a16d22da05b38b6616ca2d905b18b6216c22d805af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e else 0x17922f205e38bc6178a2f105e18bc217822e685e00bbf31fa2ef85de8bbc177668bc5dd0b9917722ee05db8bb6176a2ed05d98bb217622ec05d78bae175a2eb05d58baa17522ea05d38ba6174a2e905d18ba217422e605d00b9f173c2e745ce0b9b172e2e585ca8b9417262e485c88b90344a2e3c5c70b8d)) else (if page<50 then (if page<49 then 0x24dc30206038c06180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf217e22fc05f78bee17da2fb05f58bea17d22fa05f38be617ca2f905f18be217c22f805ef8bde17ba2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca else 0x188e31186228c44188630ec6210c41188030fc61f0c3d187830e861c8c38186e30d861a8c34186630c86188c30185e30b86168c2c185630a86148c28184e30986128c24184630886108c2028fc307c60f0c1d1838306c60d0c191830305c60b0c151828304c6090c111820303c6070c0d1818302c6050c09) else (if page<51 then 0x191232206438c86190a32106418c821902320063f8c7e18fa31f063d0c7918f031dc63b0c7518e831cc6390c7118e031bc6370c6d18d831ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6288c50189e31386268c4c189631286248c48 else 0x199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb2196232c06578cae195a32b06558caa195232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a1932326064b8c96192a32506498c92192232406478c8e191a32306458c8a)))))) else (if page<78 then (if page<65 then (if page<58 then (if page<55 then (if page<53 then 0x1a0e3418d0e9a161a0a34106818d021a02340067f8cfe19fa33f067d8cfa19f233e067b8cf619ea33d06798cf219e233c06778cee19da33b06758cea19d233a06738ce619ca33906718ce219c2338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd219a233406678cce199a33306658cca else (if page<54 then 0x1a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c1a5634a86948d281a4e34986928d241a4634886908d201a3e347868e8d1c1a36346868c8d181a2e345868a8d141a2634486888d101a1e34386868d0c1a1634286848d08 else 0x1b0c36146c20d831b0436046c00d7f1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d731ae435c46b80d6f1adc35b46b60d6b1ad410ec6b48d681ace35986b28d641ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d48)) else (if page<56 then 0x1b8c37146e20dc31b8437046e00dbf1b7c36f46de0dbb1b7436e46dc0db71b6c36d46da0db31b6436c46d80daf1b5c36b46d60dab1b5436a46d40da71b4c36946d20da31b4436846d00d9f1b3c36746ce0d9b1b3436646cc0d971b2c36546ca0d931b2436446c80d8f1b1c36346c60d8b1b1436246c40d87 else (if page<57 then 0x1c0c38147020e031c0438047000dff1bfc37f46fe0dfb1bf437e46fc0df71bec37d46fa0df31be437c46f80def1bdc37b46f60deb1bd437a46f40de71bcc37946f20de31bc437846f00ddf1bbc37746ee0ddb1bb437646ec0dd71bac37546ea0dd31ba437446e80dcf1b9c37346e60dcb1b9437246e40dc7 else 0x1c8639087208e401c7e38f871e8e3c1c7638e871c8e380d3838dc71b0e351c6838cc7190e311c6038bc7170e2d1c5838ac7150e291c50389c7130e251c48388c7110e211c40387c70f0e1d24c6387070d8e1a1c32386070b8e161c2a38507098e121c2238407078e0e1c1a38307058e0a1e4a38247040e07))) else (if page<61 then (if page<59 then 0x1d0a3a100110e821d023a0073f8e7e1cfa39f073d8e791cf039dc73b0e751ce839cc7390e711ce039bc7370e6c1cd639a87348e681cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288e501c9e39387268e4c1c9639287248e481c8e39187228e44 else (if page<60 then 0x1d863b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e010475b0eb51d683acc7590eb11d603abc7570ead1d583aac7550ea91d503a9c7438ea61d4a684c7520ea31d443a847500e9f34563a7874e8e9c1d363a6874c8e981d2e3a5874a8e941d263a487488e901d1c3a347460e8b1d143a247440e86 else 0x1e063c087808f001dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee81dce3b987728ee41dc63b887708ee01dbe3b7876e8edc1db63b6876c8ed81dae3b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b287648ec81d8e3b187628ec4)) else (if page<63 then (if page<62 then 0x1e883d0c7a10f411e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f351e683ccc7990f311e603cbc7970f2d1e583cac7950f291e503c9c7930f241e463c887908f201e3e3c7878e8f1c1e363c6878c8f181e2e3c5878a8f141e263c487888f101e1e3c387868f0c1e163c287848f081e0e3c187828f04 else 0x1f063e087c08f801efe3df87be8f7c1ef63de87bc8f781eee3dd87ba80f41ee83dcc7b90f711ee03dbc7b70f6d1ed83dac7b50f691ed03d9c7b30f651ec83d8c7b10f611ec03d7c7af0f5d1eb83d6c7ad0f591eb03d5c7ab0f551ea83d4c7a90f511ea03d3c7a70f4d1e983d2c7a50f491e903d1c7a30f45) else (if page<64 then 0x1f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f881f0e3e187c28f84 else 0x201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fc87f88ff01fde3fb87f68fec1fd63fa87f48fe81fce3f987f28fe41fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc4)))) else (if page<71 then (if page<68 then (if page<66 then 0x2084410403d1040207e40f881e903c207640e881c9038206e40d881a9034206640c88189030205e40b8816902c205640a88149028204e40988129024204640888109020203e407880e901c2036406880c9018202e405880a9014202640488089010201e40385110ff316e639e87418e6d17184034806100b else (if page<67 then 0x21044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f20bc417482e105b20b4416482c105720ac415482a105320a44144828104f209c4134826104b209441248241047208c41148221043 else 0x2186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c885890b0215e42b885690ac215642a885490a8214e429885290a42146428885090a0213e427884e909c2136426884c9098212e425884a9094212642488489090211e4238846908c211642288441087210c42148421083)) else (if page<69 then 0x22064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e821ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c4 else (if page<70 then 0x2282450089f913e227a44f089d913a227244e0d011137226c44d489a1133226444c4d0f9130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c2236446888c9118222e445888a9114222644488889110221e4438886910c221644288849108220e44188829104 else 0x230045fc8bf117d22f845ec8bd117922f045dc8bb117522e845cc8b9117122e045bc8b7116d22d845ac8b5116922d0459c8b3116522c8458c8b1116122c0457c8af115d22b8456c8ad115922b0455c8ab115522a8454c8a9115122a0453c8a7114d2298452c8a511492290451c8a3114528ea45108a19142))) else (if page<74 then (if page<72 then 0x238647088e091a7238046fc8df11bd237846ec8dd11b9237046dc8db11b5236846cc8d911b1236046bc8d711ad235846988d291a4234646888d091a0233e46788ce919c233668188cd11992330465c8cb11952328464c8c911912320463c8c7118d2318462c8c511892310461c8c311852308460c8c11181 else (if page<73 then 0x23fe47f88fe91fc23f647e88fc91ab23f047dc8fb11f523e847cc8f911f123e047bc8f711ed23d847ac8f511e923d0479c8f311aa23ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb91d623aa47508e991d223a247408e791ce239a46a48e611a8239647288e491c8238e47188e291c4 else 0x25084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b127524e849cc9391271245648a89149228244e48989129224244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210241e4838906920c241648289049208240e48189029204240648089009200)) else (if page<76 then (if page<75 then 0x25824b0091712bf257c4af47fa12bc25764ae895c92b8256e4ad895a92b425664ac495812af255c4ab4956029625564aa895492a8254e4a9895292a425464a8895092a0253e4a7894e929c25364a6894c9298252e4a5894a929425264a489489290251e4a38946928c251648b0945128925104a1c9431285 else 0x26024c0097f92fe25fa4bf097d92fa25f24be097b92f625ea4bd097992f225e24bc097792ee25da4bb097592ea25d24ba097392e625ca4b9097192e225c24b8096f92de25ba4b7096d92da25b24b6096b92d625aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c2) else (if page<77 then 0x267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996123126564ca8918132926504c9c993132526484c8c991132126404c7c98f131d26384c6c98d131926304c5c98b131526284c4c989122f26224c40987930e261a4c30985930a26124c209839306260a4c109819302 else 0x26e44dc49b8136f26dc4db49b6123d26d648f091d936a1ff048e491c136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ad135926b04d5c9ab135526a84d4c9a9135126a04d3c9a7134d269848dc91b134b26944d249a41347268c4d149a21343268448d491a1341246648c89a0133f))))) else (if page<91 then (if page<84 then (if page<81 then (if page<79 then 0x27644ec49d813af275c4eb49d613ab27544ea49d413a7274c4e949d213a327444e849d0139f273c4e749ce139b27344e649cc1397272c4e549ca139327244e449c8138f271c4e349c6138b27144e249c41387270c4e149c2138327044e049c0137f26fc4df49be137b26f44de49bc137726ec4dd49ba1373 else (if page<80 then 0x27d8490c9f5924227d44fa492093e824804f9c9f313e527c84f8c9f113e1247e48f89f013df27bc4f749ee13db27b44f649ec13d727ac4f549ea13d327a44f449e813cf279c4f349e613cb27944f249e413c7278c4f149e213c327844f049e013bf277c4ef49de13bb27744ee49dc13b7276c4ed49da13b3 else 0x2850509ca1314252848508ccfd942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f249189fc13f727ec4fd49fa13f327e44fc49f813ef27dc491492213ed)) else (if page<82 then 0x28ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149247 else (if page<83 then 0x2950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3e947c28f649a0a3d147928f051dca3b147428e651c8a38947028de51b8a36946c28d651a8a349468 else 0x29d44924a7494e829ce5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52eca5d1248297252dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a9))) else (if page<87 then (if page<85 then 0x2a4a4938a9215232a445484a90151f2a3c5474a8e151b2a345464a8c124c1fee545ca8b124b2a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a83924a2a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb else (if page<86 then 0x2aac5554aaa15532aa45544aa8154f2a9c4974aa6954c2a965528aa495482a8e3fe4aa3154524b655107fb12592a86496092b954224ac48e892a0ff524a449449281541249e5500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a939526 else 0x2b1a5630ac5958a14d6257455707b7154c29d8ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab012602abe5578aae955c0072556c92f125a2ab45564aac1557)) else (if page<89 then (if page<88 then 0x2b98572cae515c92b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e892695b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac9125f2b225640ac7958e else 0x2c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4d198e8f2bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d524b8495491692532ba8574cae915d12ba0573cae715cd) else (if page<90 then 0x2c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a24c458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b041607 else 0x2d004984b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd21b38b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c19ff2cae5958d0c16552ca8594cd0416522ca25940b27964e2c9a5930b25964a2c925920b239646)))) else (if page<98 then (if page<94 then (if page<92 then 0x2d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb411681 else (if page<93 then 0x2e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c1 else 0x2e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b819702)) else (if page<96 then (if page<95 then 0x2f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba19742 else 0x2f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc21783) else (if page<97 then 0x30046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c3 else 0x30846104c20183f307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c021803))) else (if page<101 then (if page<99 then 0x31046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b30946124c241847308c6114c221843 else (if page<100 then 0x31866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c429884 else 0x3208640cc811901320063fcc7f18fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c4)) else (if page<103 then (if page<102 then 0x3288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc831905 else 0x3308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca31945) else (if page<104 then 0x3388670cce119c1338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc31985 else 0x19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c5))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6592 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6656 : ∀ i : Fin 53, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6709) : wantedMask i=outRhs i := by
  by_cases hh52 : i<3328
  · by_cases hh26 : i<1664
    · by_cases hh13 : i<832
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
          · by_cases hh11 : i<704
            · by_cases hh10 : i<640
              · have h := outPg576 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := outPg640 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
            · by_cases hh12 : i<768
              · have h := outPg704 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
              · have h := outPg768 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
      · by_cases hh19 : i<1216
        · by_cases hh16 : i<1024
          · by_cases hh14 : i<896
            · have h := outPg832 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · by_cases hh15 : i<960
              · have h := outPg896 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · have h := outPg960 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
          · by_cases hh17 : i<1088
            · have h := outPg1024 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · by_cases hh18 : i<1152
              · have h := outPg1088 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
              · have h := outPg1152 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
        · by_cases hh22 : i<1408
          · by_cases hh20 : i<1280
            · have h := outPg1216 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · by_cases hh21 : i<1344
              · have h := outPg1280 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := outPg1344 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
          · by_cases hh24 : i<1536
            · by_cases hh23 : i<1472
              · have h := outPg1408 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := outPg1472 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
            · by_cases hh25 : i<1600
              · have h := outPg1536 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · have h := outPg1600 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
    · by_cases hh39 : i<2496
      · by_cases hh32 : i<2048
        · by_cases hh29 : i<1856
          · by_cases hh27 : i<1728
            · have h := outPg1664 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · by_cases hh28 : i<1792
              · have h := outPg1728 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
              · have h := outPg1792 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
          · by_cases hh30 : i<1920
            · have h := outPg1856 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · by_cases hh31 : i<1984
              · have h := outPg1920 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · have h := outPg1984 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
        · by_cases hh35 : i<2240
          · by_cases hh33 : i<2112
            · have h := outPg2048 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · by_cases hh34 : i<2176
              · have h := outPg2112 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · have h := outPg2176 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
          · by_cases hh37 : i<2368
            · by_cases hh36 : i<2304
              · have h := outPg2240 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · have h := outPg2304 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
            · by_cases hh38 : i<2432
              · have h := outPg2368 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := outPg2432 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
      · by_cases hh45 : i<2880
        · by_cases hh42 : i<2688
          · by_cases hh40 : i<2560
            · have h := outPg2496 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · by_cases hh41 : i<2624
              · have h := outPg2560 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
              · have h := outPg2624 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
          · by_cases hh43 : i<2752
            · have h := outPg2688 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · by_cases hh44 : i<2816
              · have h := outPg2752 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · have h := outPg2816 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
        · by_cases hh48 : i<3072
          · by_cases hh46 : i<2944
            · have h := outPg2880 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · by_cases hh47 : i<3008
              · have h := outPg2944 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := outPg3008 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
          · by_cases hh50 : i<3200
            · by_cases hh49 : i<3136
              · have h := outPg3072 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := outPg3136 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
            · by_cases hh51 : i<3264
              · have h := outPg3200 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · have h := outPg3264 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
  · by_cases hh78 : i<4992
    · by_cases hh65 : i<4160
      · by_cases hh58 : i<3712
        · by_cases hh55 : i<3520
          · by_cases hh53 : i<3392
            · have h := outPg3328 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
            · by_cases hh54 : i<3456
              · have h := outPg3392 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · have h := outPg3456 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
          · by_cases hh56 : i<3584
            · have h := outPg3520 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
            · by_cases hh57 : i<3648
              · have h := outPg3584 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
              · have h := outPg3648 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
        · by_cases hh61 : i<3904
          · by_cases hh59 : i<3776
            · have h := outPg3712 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h
            · by_cases hh60 : i<3840
              · have h := outPg3776 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · have h := outPg3840 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
          · by_cases hh63 : i<4032
            · by_cases hh62 : i<3968
              · have h := outPg3904 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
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
      · by_cases hh71 : i<4544
        · by_cases hh68 : i<4352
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
        · by_cases hh74 : i<4736
          · by_cases hh72 : i<4608
            · have h := outPg4544 ⟨i-4544,by omega⟩
              rw [show 4544+(i-4544)=i by omega] at h
              exact h
            · by_cases hh73 : i<4672
              · have h := outPg4608 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · have h := outPg4672 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
          · by_cases hh76 : i<4864
            · by_cases hh75 : i<4800
              · have h := outPg4736 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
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
    · by_cases hh91 : i<5824
      · by_cases hh84 : i<5376
        · by_cases hh81 : i<5184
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
        · by_cases hh87 : i<5568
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
          · by_cases hh89 : i<5696
            · by_cases hh88 : i<5632
              · have h := outPg5568 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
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
      · by_cases hh98 : i<6272
        · by_cases hh94 : i<6016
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
          · by_cases hh96 : i<6144
            · by_cases hh95 : i<6080
              · have h := outPg6016 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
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
        · by_cases hh101 : i<6464
          · by_cases hh99 : i<6336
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
          · by_cases hh103 : i<6592
            · by_cases hh102 : i<6528
              · have h := outPg6464 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := outPg6528 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
            · by_cases hh104 : i<6656
              · have h := outPg6592 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · have h := outPg6656 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6650, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117) j)) : ∀ i<6709, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
