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
    let pair : Nat × Nat := if page<105 then (if page<52 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then (0x1b331a101fc0321204311100807380c03038131a918482809031c05330a032f8501eb04400c307f090107201f0c03019d5b2eab02bb552b402008055b2d01cb2f855b01f00e010938670b0601c3041910040430a302bb6858200808070401f630e601c0160a09070f0803019d5b30e6018040160a10080531c1684711160a0808010e0a0336f21c25030503c520020518031d0704042a03061201020c07032d01cb2f8502bb2f091721074920140c041b02a201d920010f040b0803048632a9640a0c0614070436fb182403090504049d2eef03a31048200808080403090c0201b5030903211808080804080b020486172eef03a310541c0c04040302070d025b33a10401a4040c030306090203ad04030c3d050303b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d060330f948496f09010211080301b55b34ed1112130b0d080302bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020535ad01971c0d04060e070501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c030905011868601807090305073f01050c01308801841f1805010218215f210711040e0137a401025b200183051305020402040300,614) else (if page<2 then (0x39d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020133a10204640c050332a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e070301872f34bb0264071110080501cf140d030531b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e003071b028301ce1210010707080301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf051c010e11300b0236d7032404282506023484671040392f06035c028d2eef02eb064238080807200b0333c609073048070a070b0d120e0c0304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e050201b432f6050b080917502a031407051c0e0202a531ab18083d0c2a0c220904318a018040200404318a0180411f1805032eea1b02bb166a40200704028f01cc31d21d192a06082f201110180d02070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d03150702018732e718686018070908072e130c02028d432eac02eb064238080f111f0b03019c31e128561107020f08210a0401c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c190403019d2f32a90b0c04442114090303c8041c09100503038131a918482701091f020314070806070c03051200,595) else (0x4b52ebc1c03a90188050301c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301b632f5306e3a0504019f2138030401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c04455729070301b42eef02bb68100840201008070b0201872d02a52d32a8045c350803378a010603c0010603bc042510040331863b040801991c0c030c090101c020100304019f2127090f05030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f100c050208010231c6041721070188060333e5091728030185060333e50642030e7706033c01031c01030c010331c1090b0c21077d0b08032f8502b301e11e080408070103db2fb103a3105420180702110e050c140b0d070230a40482120e150806021b02bb1601b119100f070330fa01b60c36070901060809030a09080305039b3a080715030507080106010103ac328a081f0907180811260a0233d973450107071f070230da3878082807110719090404b3328804081f101808110904049d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b601410710060302ea33a54b1c072317070f0902049d329c020427281207100904019d31a801e802080707090f09031c0f140d07080705080133c618474004023c04050300,572))) else (if page<4 then (0x32d10180700c0606060301d709100f0533060231863b0410018c050301a01818030433ef0f020634e24f01190f083007025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0a100f11270a023192743b18040432c51b03cd0214100807191f0a0236e605300f1c050233fb300801c7040301af0848030301e333c620205009112e080301cf210b042005035a33de205137050434a601b730030401c027020431e121380718081807035b019d329b7c040401f83291473f040401b5019d32d8073811060301b5019d32df38030e060332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040401c03008030401c1300707040336f22d0b0418050201b501b42eef03a3181f10410803018732ff38019f09110e08210903019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a17080302905930a302db481828180709052f8502bb01c1030636ff01080619050431d0018c351f012228280811100b036001900f091820010f080301b432f6050b080917502107200b0433b62f091728034620080502bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050301c10619030502e9019d32d11f110f07030710010e0c02019f1c440303019f300c24040334e825020432ff506b20051f060303c51b020437241b0a0e0c060301c0201c03040301e11c02041c0e1b010205033a03d61a02010c060201fc0303090c050600,578) else (if page<5 then (0x2d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a2003040187339d021c124e041b070a190b04019f30020501b718020533b101be11030501c00f1217040336de24190a0404019b1c0c1904010512080302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18040436e3380505120106070204872f8503ea0c38050336f60c142404032d3488716c020a070c0803028e34e80722180304070237820c2c0202050236ff201803030114070102a5328804082f202907022f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a040109021809020f038507211c050509150902623707071a1a02040121020f0c010201f72f8502b320600187070231936818405705022d2f33f1026319060433fe090e030501a70a0707020f060334b30198020535b219010e04032d30eb01e8480e010938481007080c0301e0100b0404032d32cf0180602201380c050900,575) else (0x2d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e13080236da28020603a024020636fa081904060e1f0701318604374504082f202109022d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060331850185241802021c0401170a02019d5b30e672020c2f180f0a0a0302eb33ec03300c0a07100802318a018040200f05035c02fd31d9780f19170a0e090301b401b52eef03bb1f10310704328a260e0c171107091b0901318a01801f2216221a070136de180c0c2c050236e313090314050301bb140c240402000636eb3c0204038c0c350c03100602038c0441060e07060236da250335040303ad0403082d050301c708111c0318060133d160100309062f070236de241a03140916070101c0201c0304039538040612030315080131b8019f181804030189018734c802060617070430e11b02eb064219020c1106110b033001cf12120c30060201e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e1203032f8502d80192200a1e060236d70711112e05032d33fb01b7030533fb420273040533f930018601300504182018030301c00120030410570a4f270a0e070334b3774903042d35ae45030401c038020401b72819030436a05f210707050301c039020401f1070106040301b22317030401c12614041014050700,545)))) else (if page<9 then (if page<7 then (0x36f2010603a410020510038c1c09031904062d09012e019d31a93030081878080230b71b02ff4c0601080938090201f730cf018010313706022f853f02fc03053192740c2f04040c0c041804032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a93030206711070231f320700804024331d9021c1f061a0a072b0a0101805b150c030917070236da301d0328050103ad30ce3017100801a0070230a502f160123e0502019d2f8602d3370709212027090332f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c20060234f10807051b05021f01402830050332f003a64107142406032f8502b30180030531b87a064017050331b80180400116050301b7280818040234970807110f050201c11e02042e33e77c0417050401ef010701bd2001b61a0807120e080230a402f1017930050302e92eef03b327160504019d30f12030501f08191f062b0b0331d601ea6901af040402a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030432fd28580827050433df01f8020501c01f0811040330fc019008292f050402850804032d050403860d01021906071108090302e9019d32e0091b0c07020107070b0202a301af301a040331a93001873a04042d33f901df12080624070101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213320050800,575) else (if page<8 then (0x31924f10150338060333a34f0c10180502028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de010503941d07030336da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c010304040202349511020240050101b432f6050b0809174d030b220b0236e3080403040333d9770d060121060234aa07090f0202154d030b110b03028e31a1028318204d030903100a0303a4180403113f060131ca2907107005022ebb02a7287c0408100f30090233d23037030301cc31b850121806082f080331e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a0180083817050232b206083809020c070201f92f8502b301804f050331bc02ec2020490128070333d4371803032f8502b3018040040431b22830081e18020f083c0a01432d32900a1e37210702328908182f2108103b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e940412806022fac028c183f1811401808330a0131b87a060859050201f92f8503b337040303db31d45b09082f2a07023293441b12040233ce06084f04035a31952020210f30070333ce010631b87a0640170a060231b86f0b0e1f3109070204872f8602e940040431b837202069013207012e32d650121e37200b310901038c0c09032904062d050900,575) else (0x2d75028060105040612100a014d0e25020502020f03100a02338c048a020f07050407050e0a011001d0100e04061001d01707010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120c030201de020e020d0504080210260201c601090608030d0f0b1024020206110031c204052801c3050104872eea1c03a9019c05012d30fc02b3423e01930601338e080302035478070133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e1042d0403048931a6600c2f050231865b20081c05032ef102954420180703190803318601800c131c050235a9083851040335d5404504080f5c070132f326020c670953070102b343020402db1b3d41040201b632fc20401822060232df02db16422819060202f63d380952050101b42d5a2f338c08403d06510a01338e08085428050202ba33bd145324050236da180409035006012e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f09012d018730a402d2071107021007212f110f4c0f0133a31812025a18040849090132f3041d137b050236da15020433af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336e31309030805022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012806022d34b2042054111f070236da0105038c0c020435a60b010c040336da1104031c050235a90838601844050700,605))) else (if page<11 then (if page<10 then (0xe0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d060101c0200717010e0a07013801021801020801023e01031e01030e020803010401011e0102300103101002020e0102380103180802030133fe1903050741060233fb42027c30080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0c0335b10a130507300f0201070a0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120102d24010280601050406220a0101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111060600,455) else (0x2bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a10080e0220190b04517f050c1106060301b90739030501c0192004020506022d01b5019e2f8502d20502090f020116190f1216090c020a0705140f09041a0201b2101707110c020203090201c0201f030401c038020501e0180703020c060131d903ca07210f3806025b019d2f8603a32f3f060330e002cb20510f0729070230a102bb01c00f210503019d5a2eac02bb01c0160a10080336d7010803910f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d1003050302eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a060201895b30fc02cd1e064218031c073a0708090f0101f92f8502b301b74104030505070a010a290609060516070201c020100f0306060101ac29040803041d070230e60180402010140602019f28082104042d31fd018e11411e010925410a055b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe1007110403348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080231a2183f0a072a2e170a1e0a0301c0011f18040401c0211707040301c01722030401c0201801060f020808001e01030e0103060240030102a301c11e19072206013e0220070400,604)) else (if page<12 then (0x1af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a70e23030501af30020607051c0f081106044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027110405180703020c0807070333d47a4a030401b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c14210602049d2f9d02ff02040834041c05170b022eea1b02bb166a1f41070330a102bb0180402010060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a0134880180570a18170601328a183f0a071102150801019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060201895b30fc02cd041a60031c090f290c0333d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e001170102041107012d32eb018e2f3b077f0807050d0f0c01338d03944f1e120e13070201b22c040e050e060201c0201807040301e0180304030e060131bc03ee112c040f06045a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060204b52ef102d9011f1f12432306070b0231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f1807050c080700,603) else (0x400103200206030120100f0184040501328c010531b101051008473f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070133fe10090f040301e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d050232f701940f0c050c30070136d70711020c020807122f0a0135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b0602029033cb7c072105052d33a95001a80711100f110f0a02039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c0030533ef071130040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b032d33a95001a807210f20080333ae297738040433ae2901882718050335ad7e12070920060f051c080b00,511))))) else (if page<19 then (if page<16 then (if page<14 then (0x187339f3801a70811060336ef1008071108060333a7019102042d33f901df0305339f3801a7030535b129020501c01f020536ef1008071207071f080101af121e120e050330bd02b81e01402841070401af30081107051a070101b430a402d2070941182f41090202e930a302ea201907393808033192740c1f10311016080133fe170a0730050201e0130507052b060233ef0f1908071917070230a403e3380710050201c0012e030432f004b7020536ef380709040301c0330507040235af019b09030536fb041724040f060102bf01af30200a080d07012f8602b27709404406024330df7a064f110117080301f90c33090107070203040c0b0201c12e0907050a06012d5a2f32f4201828270130300b0233ef0f190f191f060232ef0708090e020b343807310b0334a601af112718050333fe3a020401c0270a030401b70930010e050334a601af1127110718070201f00807030213060235901d04387f0702180f090201b70c1e1e0807060131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad02040847050210100202180840030120023e030138082003012d31f11302b4110f121806080a5e0c03400103041c0240203e060308021e030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e0301083802022018020230100202300103100808030101c020100807090600,522) else (if page<15 then (0x4872d31b6045c41060304872d31b604702d060331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090135f6018023021d02070206090201c020100f03020c070036c6010134e3010133b0010132bd010104a601010492010136b867020130010122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b02002ef002d13207230204081f17024e0c0132dc50301f280502038320181f160a080702019f2f8503b32721073f070103860d0102023330070131f3203737032d060131f3120e78040231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c027203040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e1f0a0700,465) else (0x7c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c020230a302b31f180306010703071e081927380f0804120101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e070133d1600b120b0502027e6010020d0603018060100c03050302bd60120a020109070232d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b02403641009020405170a0236e60c241421050103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad010603a5010603a00106039d01060398300c0309050202fd31d3018104081a1d110203180b01542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060130e11c02d2019f031a1c03040d0a0133fa0920030533fa1a0807051b150702048931e1045c410c080c0800,453))) else (if page<17 then (0x20043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a0108010201bd4101180401201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a010180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010907022f864503c7041a010306080201e01e010504080601021e021c0102030606090130b801c020100906030e0800018001017001031010400d0400,452) else (if page<18 then (0x31b20117020f082807032eef03aa08137605012eac03ad022b040203ad020c1f6105012eef02ea404604022eef03aa083e4b050101e0100f03023c060101e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a2705011a02d917090111060703061f3b260d0132ae01801f08194808200801038a10086f0c050301c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd09681804023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070130a20390030710046e060a0e0a0131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b04032ef002ca2028180713070403bb0a68030301c0201f03020c06011731c2202066200b070131e110019903022eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331cc200f091a6a060301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e02400f0400,494) else (0x200103101010030101b5328d0180184b1c03043a090232bd61020c09085a061f0504380c0232bb7010124e1f09013709020180600718051329070202ff2d2eac02cf0c10601f07201a0b022f8502bb17070a0707021707211227300e036e2f8502bb6858050402a132200717014f20080302a5328604480f09081008026001900f091f1a0f070233fe21020536ef180f18040302e9019d5b3285091816110803309f01a90f300a0e060330b61801a83f0a0806090f090132dc01af180f0a11060240010320020e030132d05c643e0d0501338b394744040201c00f020601c10e3003061b0602338b01802011040430df03d10408070c060236eb3c03090705022004020202a5328a480f05040810030902379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902019f300206120e0a18040302060202040408030101b430a402cb07070117021719071109260c2508080807140101bd12111f0905060101bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4002020382200b02137906012f8501bb01af141d280602318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb01961931280177100a00,569)))) else (if page<22 then (if page<20 then (0x2023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080132ac245b20081949070231f06f1009170a26070133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050131bd1b02cd047a0e010908300a0235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e06025b30a302d2081603176038090233fe102018040234e90103400103100103019d339702043381010432910186020408783e090805020206020201c0300b030304041803012fe13001c0030c09180f0910085f1009170f010f0919110f050336f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c001970303202010110400,416) else (if page<21 then (0x36e4010534d4010503a10105039137020432fc7d033404045e019101f807050c2c070407061b1c040401c30402180414060236e3390301130502039535030404040395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a090507022d31ba4e01f101af3d0408070203100c0132ac245c5f081a070107100a020c3303020202020608040c3303020406020c040c0a01038c0441060e07060250741c1f030e20100f0a27241c0d0336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080301e00b0218041405070333af01fc020a14247e031b0102090c0136e339031404030395380402120907070131860180041b221a0522080201c0201c0303060601028e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090231a769772010050201e32d34c7071148060360019b042216210707024028170505180605080101be1d021c010207070201c02018070302140700368f0101018001012ed41c038a5060050104892fd901c91f0c05070f1a19274f0c011b02d1018903031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e030120010310043c110400,532) else (0x180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070235901b7e07071a1a07080301804d022f04044001883601051c1e060418600b05018040380601051c07014201b60711012906010e0902754b0d280a050108080232f11b03d21230070713080101804038030401804137030401a907030e2a07060301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040336fc010701be0107241d030912050301bd12110f0f0109070101bd061d1e010207070101c0201e030403aa1d030912010504080132f901b221030334e807221807031607000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e01011001013808020104020603013288018302023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0132ef01020c2120101a12140803410d01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424140800,475))) else (if page<24 then (if page<23 then (0x30a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f1907012f85028b43250b370e083f0306080c020f1012060742060330fa5f2020213f0a0718090130a303a317086110060118050203161f09070131e120018503023288010431db047c030201f7319f38060e70060231df40037a0403401073030301c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020238082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a21160a00,420) else (0x30a201eb018018481f050c0803018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f111008022f8602a3101c018b1d2b0907090101804f260a05130602028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d011907002f851a02d0091b01a506012f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030230a3038a02022505022eef03902303022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a201004022f8501b301c01709220579080131fb18087104012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f210694806012eef01b101c019204606022eef03b3020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a3077019180700,530)) else (if page<25 then (0x1ff030e13040220010308043c03015b30fc02f1423e01053b080101f80106121e0502348101042f33d4019a03032001030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040234c2087803030851271f040232f70187161a0402590e20030302ea33bc1f310718060234b377221628050132be0e0377392706012ef003a33737040232c40180402707050232ac01b0103f030202210801329118020333ae0612030333b80e6f0302400102082002012f8602b201c10e111f0601348818103060050334ab08701f2a050201ff050d1e12050201a0070a0720050330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020134a2202001801018060102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f3104025001a807121e20060201872d31bc03a6483818070210010230a402db01c0030335bc03072a040330fe03d2410807050232c401e70a08061006010830481f07120f070132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f0303202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c113007190c00,496) else (0x600103201e02023c01031c0402027c01033c01031c0202030102b001c00204018040201e04024331dc020431df40020431bc207d03030180403c0303018060020401c0201c0303200c020e02011b070004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b1c02011130060134d4350321040136dd0105039f010503920105038f0105038b3c03091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e03040434c9033f02011b03031a090033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070130a502d2083f50050201fb0411074805010232cf01f807110e06025a33d77908100741070134af1301870302028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e190400,412)))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then (0x5930bd028928101602170702100807123e0910141201039d0105039801050394010503900105038d010503883c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271021c070003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f0306083307022020021b0400,453) else (if page<28 then (0x3287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080101e01e01050438060101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101c03f020501fe0105040810060134b1100f0301039023084f20031e07000180010134e801032d33ad01fc0c03444c07031c0440030103f0010220010304023e030134d66b0407390501200103040838030120010304100202020e0202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f070136d703221d031e0601028b01c718201113060131ce01bd0a4651121107011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f1468040230e203ee11074205020180601f060b310602338f6030072a0502038d0242030436d8023f030418060236d7251d0e1105022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090101e01c03030638060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f09151c0700,481) else (0x1807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c5738200a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070201c10e3005050e090701308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c020208083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d23070201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f0303202002030132bd6f20044d1f093808020180601f090906290702019d3191018040480810011f090032b201801e0300,516))) else (if page<30 then (0x180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101b543319742021c3007032d33e960220e0706020180601f0a080629070132d903fe0f030d06030909260a01018901b532ac4808304e31080232ac0180470830050233ac47060209272107015c33ce0718021719081009260b0301b432f607180217190711091610210d0201b432f6071107021719180916110c0334aa070110070217191809171020200e010180400b34031e0601019d319101801828441c070130c0743b141d07180a4c090235f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a018008391f0502432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e040433b301ff21213610300505170a0135f7630c10061d030a11090132e102c908018841050230a102bb01802f18050330e60180430419050235af3c473804032d34e347030530060301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f30040402a532860408400f09070334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030634a5047720040601c31c20030605030180403f05040810200800,627) else (if page<31 then (0x712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328801050204084f040231ef200a1b0312060304080f200a1b03080a090332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f030320202003010701090e02170181070202b1261903050c03140a030c09080803019d309101c046030770070234e70b0769040233862d0b072148060201b632f40731191809471f09010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c02020808100301133810700402338408470908471907080101da01f00f090137070206210a0002e9019d329118101860070132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f401107203909015f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f09013709010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e07040630200c00,483) else (0x35aa1237030434c90f053408010605080101c0300807030224070001c03f0307040302ca4302043f03010607018f06010180010102d0182a0678050132fd40080b020c06022ef01902b12821071709080232b801037131b102032eef02f04303032eef039023086f050102f310020d0207086d0801018b01c0182718050427041418096706014302a50915202202090d0902270414180a66060131c3302047040232b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b0203328a01042eef03b3020430a402f043030428082f030231e40718050c2d060203b101041028020231f0054a0a040340031518030726070203c40103383b0203254002010180023e03010180010320043c030101800802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad02045720210700,405)))) else (if page<35 then (if page<33 then (0x208020132c601c027130505013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f05027032a0043b0408500414090230100202300e0202380802023801030801f702051a082707030806020301030c212001270600432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d080403603030300107070326090001800101500101044002011801011401010e01014008020108040321019b05022d34a107111020018f07023c010238080202040425030033a74f0d071031060135ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060234d80a06110f090f070202cd3e050330050401b70a260a0e050231c2027701051c1d11080301af12020501b70a30070705240700,428) else (if page<34 then (0x6020703023c06015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f02050609020501f80703021c20060132fa310a1307045819080132fd4071030232911868030201b433c30c04590502019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa1076030232a302046d040232ec3f050507100103025f130b0133b209710303370920510612060107051c170a1e080a500f0a0130c702b30130070184060233ad0704057b050233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0131fe01c828010e090315160a080b0132cf30100183040233977902026f32aa20590605012f31e030100185050232d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e0109170602100102300808270400,439) else (0x30a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e7070841050230a402a301af301905022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030133d9018a2e0b04024001031004020236eb042711030429070035b1102001a1040130a102da40030230a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e70502041607056c0a0133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080132ec3f0604170f02670801339001c00f210f0366070130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a096009013288380401050203190c015f0b0133c6225e030101e15b7131f01008081031070809400d01329010043d093f060101f0080703023c280700,488))) else (if page<37 then (if page<36 then (0x34d8010333fe010331d90187020334dd0182020308010335b1010434a901860108040233a102913058040301e334ce090740050110010308023e030110010308043c030132ac018047183805012ef003bb0a0d1e32060132bb0718030333ef0106018732cf01f80711050433cf0870100807073108012d31d701d201f90621060234af020c6407070218080235a307070c0e2f060135a30721012e050135e301032d35b8020301e334de020334860103358c010433d70187020310010335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee0830040233d41f180303308803ee08102005022d33a901f807051c060335aa08091017180601319c435f0302400102081002015c2d33a90180780a023c080201b632f134480721060333cb04086a061018200f090130ce018f100216093107022d33a901f80721050301f807120f040334d231780e0e0c21070201f80106210f12060234a57e0721040435a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f0203019d2f8603bb1f400502083808290400,443) else (0x408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e3584080187040233a7010302be32f408285f050235b2721d030235d3010334d001035c018734ce030333f6010334b301045d34b1020433d701040377020301b633a54f10040234b3010433cf087e030335aa070903022d35b00840290500,390)) else (if page<38 then (0x2f86028a019f08191f29070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607021c028a01c12e1305040180403f03020408070132840f280742050232e15201ff212136103a080201f731e1091b0420283019090235aa080801b0040335ad023c7f04034330b701a2021c050431907f20081905042f9f01f1651d071e080a080530b85868170a1e1101073f0a03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a77c07080918180107300a00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00f020401fe01091820050132be02087d040231d76b3f030232c2142b0c0401338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021008382d0400,460) else (0x329367020333c6184f0303019d32e0020432ca010433c637300709050101800103400808030134a220204838050301f9328f0302050e031509281f0a06310e0031bb0304080903110c0801900a0131c2310f0189040131f3120e780401018858338e104011500701339f1d1040110f060331d802d2070a0e020f082107121501090e0201f00f03020438060132ac0180471831050132e102d10711090404301f1011300c015b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e2807022ef102a138080f210738080332f37c010e1018060231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201e332d701f00f0a18061908011b01db762b4f0f030621090231ff01f00f09180306070201b430bf02b0070502090807410d1b21040517100101811e213f040234a5021b682117060201ff030607040401ff030904110f060202e833f60810180811070132f10e224e220e12070201885832f10e224e22110f0e0a0103db31d260063720050c080101f730e1019f0838110f092e0a300b00,610))))) else (if page<45 then (if page<42 then (if page<40 then (0x1804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a302f04b030330a303902b030330a303a3020418181f0302019d018831b0030431fa17101018050233c622154004011004020202023c03011008020202060202040438030131c201890f30040130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070201bb440908101b060234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a9670709310600,437) else (if page<41 then (0x1c03f11050204140702019d31e9101a150504101a070e040401a33f070710050302b803152a040501cb38071704043c01071e21070704053f070304090504019d2fd901f807180702011f01110607120e0201b7182603057a01b71b230a050401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a100a030302040105020a060a090305040105020a060109560a02071127030205070722470a023e01b70a07070907120e1110180a0d01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb018d02200e3b0705320a00,530) else (0x1fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a30201960265020c080335901b027c0e050435a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e07020404020130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c060020634881810306920060201f8030413020a02041c01370b0004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060231b601f80303120d060232f94307090763060101c335060121050201c0380601051c0602019d2fb42501f80703150722090431b601c3390212050301b706380a040401c03807030402b118040311060601110903019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f060102b2232005110603070a560a0102e70707070310060302cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f0902018701a60f08200a07070a180a0201c03b03011c1451360800,553))) else (if page<43 then (0x1b530bd1302ab0940291018090201fb04080910050208105a06200806025b33cf0f2020292607035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a040401f807070a070702041d09012d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f0502338649781f0a0e12070132f95506570402338c42061f38050271308901a2020c100f30080232f3018308102005023396401918081f060201fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d060201ff0e0a0c040333ef01021f02011a070234a20f31482105032d33a901ff080404348821780e0119060334ba4029101805035c2d33a901807818060434a24048030535a3010633ab01072d33a901f807110504019907070a040433ab01ff020633d801857a080910060334a57e07130e050333cd01831809040301e332cf018078180e0217080234a50185180a1605023485018006731e0c14070232f102047837050335aa1818030333e76007190611060335a307020535a406210f040301ff081a0e040335aa0809130c080a0701400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d0702420180360710020f1a07370a00,531) else (if page<44 then (0x34a24048030401f9020421040318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073005020199071020040233ef071f030301e332cf7a027c07110e110902019d07031e040301ff03110d0f05022e3484018008701018010e110a0132a4200180410f0f050c08010230fd02cc06085719070303f17130cd3c1818103f080201b632cf018601084048070415090b015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a070180090140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b013801c705132005050717620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b30f0840040334b3171030194906012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030132f102047818050235ad020183030335aa103048040335ad018104113105010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134a2103069040234ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b072106022d35a406081921370700,525) else (0x19d309101c0490710055b080231e0370918085106070102bf32f07c010c0233043a090001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020030101ff0c1014140501329b0e67030202f033105704024040020238080201018002060301040101019d31de7a3f013906002c01b531f501970840190741090131bf0450280a3e060131f501882848071031070101f80703020c050231d9780d030301f807060b30050133a748071f040233ef07031504035a34c9020633ef0106018732cf01f80711070722080130a102b301800838050234a20e032f4821060201f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030435a30106110403339e3111710e050301f80705030401ff03020c040301ff060b0303018831bd1b02ce2c08381808090a0333ab01f8070a0710060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a307080b0e050201ff030e030d050235a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07110e02200a0131b801800839040201e332cf01807b04081a070235aa20204811050301f807050c040335802d0183030501fb040809111f380700,502)))) else (if page<48 then (if page<46 then (0x1fc03030618050201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050231d17c7c071110172819240a0301fc01020918011f070101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea401056050131b001d9070907030c0a4c0901020240030135d52020460b35060101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206014c0311110b01020909090101fe011110031a0607016a02140504013c01023e0204030135aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b030801023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101d001fc020141050102ea30c50282011d22391010270a0101807c03030301807e020401fc02012120050131ba081870091816070132ca02022013050131fb18401f0f050101b4019e31d00818395f080709013381067a030232fb4071063a0500,531) else (if page<47 then (0x19d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012ed44302b34828202107010f090703020c0f090810400b0233d0110d0317071a02033b0a0233c93f1113043906020110071108032d07041f090f08030e1f0a080301b632f4071802171918080434aa071107021711170909270b0201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010102043c030103f001020404380301040c02020808300301041c200301019d329b096c040230a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c11070134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005015b31d902c901880339060138010132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d040034a2202047010203033509012f33ff0184067203030e080235af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc0303011d203c0700,537) else (0x2fac02b31020090503020b0109180f0306080301c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e12012ed44202a50f4805023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b08022ed402e70f410704650701030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b07050401fd0f3005020218070234a307070a0e021711080301c03f030e04035d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040207029d071f19071a070330f301f92620040501993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906124e0801019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c67080a09023f1e2001a007190602010908050a070f09080912021f031d0a071111070802019d31d1180e200a07091809031f05020a0f070a110e090147400d00,602))) else (if page<50 then (if page<49 then (0x8018732cf01ff11070719070130850386202048050234cc0c0c0c040235af7d0c120818060133d40104318a018008380402318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a0710070201990711020e050233cd7c0715040334a77c07070e0c17070101fb0411030301ff05030911050201a011070a040234b3010501e332cf01860277210116080134cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070135af018912030335af0197020401ff180414040201ff0903150f050234e04b027c071e0e0c08012d32ab335301ff0513095710250b0c0131fa1937091f050234a506780718050333d85101930418050233ef070204019e32a929061f050333d10197071104022f8502b3018040040334a506780e040434a70183071a040301ff0503190f050203d930d90180030531a831080199040301f90611110e08060134b21001800303104828101807060133ef0711101106410700048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a03014302a403043811060204111017030e70400800,498) else (0x40080202020678030140100202020e0202040c020231a937290707090602080870030140200202021e0202041c020208180202101060030132f93d180657050101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810493f06015b34b60864023e060103105f04040202023c030134a30e6f08040202060202040438030135d806185f0937060131d240330233050135ab027b030334a50477030333d018061a0a36060335b2050c101d031d0713100a02020e0202040c0202080802022d33e0450183030506022d35aa0302033006012f33ff018a7503010d2b080103d931d95047040235d80677030331cd02830816401a200702021e0202041c0202081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f3039070201b630a102db275019060233cd0c2f410711081f080101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f06022e33fb081006591116080234d011070719410600,461)) else (if page<51 then (0x32b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800103100404030110100202100e0202180103080802022d328402a708064257070318010308010302060247040033b507090f19100f0a16030d06150d01018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010f0c0411040131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006021d11050210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010308020245040007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c410400,360) else (0x34da3037070110060101f801061111050201f80712060a050220010308020e03013680361c0d04012001030804020233e9630c19030c06011b02cc02018c04031b02d10189030331d86b01ff063b072807031b03cc020c04031b03d109200402081802021b02d1019903031b03cc021c0403101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07015c34af0a403905023384403703034031060228050101f008020506020703021c06013393014039090f060133964045030201e0180703040612060103020c0701338620403906050132b601e0031c0405018a308d02d0072a10050a03063c04480d00,441))))))) else (if page<78 then (if page<65 then (if page<58 then (if page<55 then (if page<53 then (0x33fa010433cd027e030231bd46019a1f091e06065b31bb46019a1f020502040b0f1a053b12024c110001800101181b02d1018d22050120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b040001f92fae01d61a0f033e160214124a0c000180010101e333d701870302019d31d9503f04025b01b333c6030434aa50221d040235d301032d35a8020333f6010331e17710030232f508780f040233cf06027e040335aa0104038c010433d50277030432fd284f0709050235db01032d35b0020333fe010333cf010432f50187020334dd0182020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820060110010308021e030110010308041c030130fc02d813483f050234f901032f33d47a030302eb2542200402101002021808020233d1010401e333cf019e030333d413018603035b34ce020433e7671f030335bf010434e801045b34e60204348e010433cf0197070110490600,377) else (if page<54 then (0x1010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070120010304020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f410116200802601c020210100202700103100c04030170010915031d050517200f090315030f01018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070132ad1802e5083875060101e7090c0309171c070231fa0201de100216270703031107150309081f0c450a012d31cf4001a01c0606181c090202b510020d0918100c44090102c110020a020141070201e0100c03033e060202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c300a025b33c7030c090c0606030c1124400d0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd02300601181b03d1030218038666030230b71b02ea1057050230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183024c0600,554) else (0x240020201bd23100e014006010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101f30d0304020801090c1f0203480d016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e010905032d31cd01ed060e050401ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b09350340080131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100878030120010310400202083840030101ad4f032e04010c04200301100103040818030135af7c0609101406016010104d0400,419))) else (if page<56 then (0x38804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d0302349901850202349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d101890303020457030331d501e0100f41170603100103038666091010050104a001020180010320020e0301018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012040404f0400,385) else (if page<57 then (0x2f2ec1047c0458060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722070106022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135cd69020235c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f302018003010187328101e007090b0441340901038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d04031110540600,376) else (0x2f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e050131d940103604012eef1a02e120100f09012c090102022003011801012eac03a3102716050135af7c0f0c0a050130ff02c9206107180607011c0102319f01fe070833075607031e020403011e01021c04020202025b0300349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f070108021e03010804020202021c030108100202020e0202040c10030130a403833037040260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c9107821050134a22068041d050101f807030e1005012ef01b018801a70f31181020180a0201ff0305090709580700,416)))) else (if page<61 then (if page<59 then (0x1f0302043807030e2809015b33c7180a0202030a04200a0338182203020711070c050711181909021f050c03071f0908010e0a1818080231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f0803011e0a0737080a0702011e05020b150a10050a0901270d0134c20103135a020230a402cf1b060a10041d0515260b0118039a4d021d050135ab0d12090803111c24090235ab0e1109081401041701090810021c0f0130e31b6b01e003250830261a0a0130fc02d31868040233950161030201e333ed01035e18060134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060135ca67070108090601045a20030335ca6e0c020460060001800101040418030108081003016020025f040001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b06026020020234cc010301f931e1280305090b0703041c0403011c03eb0202018001032001032eea03e7051902025d070035af7c06030301fc03030e10050132ee080877110b025c08002d34ee5b0300,504) else (if page<60 then (0x33e901025b33e70202338f010234af010333d41302025b34dd120180040101e01f020603011107030204087009011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e001270404300702018601ff06030f29060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e028030602b00e1109040430070302b00e11030604072d080302b00e011009040b29013f0a010201fd050705020529023e0a0102ad0c130903080c24080231e901e01f0908012f070301e00f10090b2d060302b00e011009020d070431e901e01f090906060401e01f090b042906030f02a10e030905070208220e030c0231e901e0280831023d070101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f0702080907064002083108011f03020c121e0109082e0a0101a91f060b33112c070132b101be2317071128600800,571) else (0x4020a0208680402020e0a020c0102080802020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c04025d34b10c740a0264070031c2019802010386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301043c0202083802021030400301338e183038040120230e07090109050a260a0101b534a5047720050102021c030135ab027b08040202060202040418030102e9019d329118370502280102020e0202040c0202080810030131c201890f6104001c03ea020134c00102349701022d34950180600400,346))) else (if page<63 then (if page<62 then (0x180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4602026d0c0033d1010301e333cf08018704010180010102bd32fd020301e32b33a408285f0601019d31d93003032e01e033ac28203f0601019d32890f2030050133d70277030233a7010332d451020332fa2b4f10040108020e03010804020202020c030101e333cf0187030233cf050182030232fa2b57030201e32b33d44f04030808020235aa010403940701080401100402020202046904006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102080802020602020131a101fc01021804021e410f0901670d0001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c0408650400,394) else (0x2f33f10261040101f72f8501b301cf1118072608010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040101e333ce1079040134af020a0274050131c21f0169040130ff01f001132319013f08013591010335b1010433ce10020334b109400302359301045d34b8202039050135ba60020201e333de401920050134a9087803025b34ba71030235a920020432eb0e122049050235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f31490602700700,433)) else (if page<64 then (0x1fc020141040201fc03020401fe01212040050103852d133f040102ff330d103505011b02da20401705011b01b201bf110f0a100f0a0d7a0b000180010101e133ad0f04085c06011c03c9020232e1038b3e030232e1018a01c00f58081008080102020479040035b00102358701022d358502022f3583020234ab0102018934a9020203ac31d90180030101b633cf067a040101e333e60701035e060101895a33de20040230fc02ea07011051060131a202a5030418180849080101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b11044009015c2d5a33ca0c040527070307380c0134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e1008013395201110120f78070001800101020602770400018001012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e0261730400,459) else (0x2eef02da400823050101c0300807040201c0010538060121040102cb26190908101a07013f050507110613070101c020180711050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f07020117020f0828060309030418081117070301e9070907080b060101c020100f040201c0201e0109050119072018040201c020100f040201c02018030301c030020401e0100807030186060001800181020030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff527a0500,495))))) else (if page<71 then (if page<68 then (if page<66 then (0x2d32fb020732a101c0020632fb0108018801b60207019f0a3003050289010730a901087901c02e020807060301f10703042105020804030d090204251c09020a350505070709011709020f0402b70a040305072c150a022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c00137030401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f0807083008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f090810060401c00f120f0f0503019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a020b0c2f0703041d040101870a0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e02203207012eef039d022601860500,499) else (if page<67 then (0x801023e010301c03f05042505031e01030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af181910040422070818090f060332fa29080a0e10080703200b0507030503070801019f1031030501c020020501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e080201c1030b0d09020208070d340b025f019907110406019907070a100f11300802010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a07210101870a00,479) else (0x2f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030401913f0a03050707310307050504060e030407090f1907090f070201c31a020501bd0a160a180503019f1038030401af1120070a050301c0200717010e0602028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f300503018d0401cb0424050331d0281703071e060301af121f0304180217030409100f08110504281703070717060302ac2237030402d90820030509100f110810060402e120070305308a01c02804030907070302ca20410304100f39030402ca46030711050412200706040308019f102024050402ca49020501d70a1a04040302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a0906330503038902081a040305070201ac1029081705030a08010a080602080709081a020309090d0138010201c0380601052306022020020218010230010310100801870400,487))) else (if page<69 then (0xa0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a070703029d08081512020902010301210c0201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e06021b01a201af080a100f0704081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090619100f0a01870800,508) else (if page<70 then (0x1c031020502d9210205073012030501cd01db02060e10019f3b070707070301f107030410050201c03807050c0d060201c807180139050301c9010760019807111038060301c801070185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f0524050302cb07070a0e020f082109030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c0010633c907210f0405100801061205041e01a20137040502b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c901061001b038030501e901061001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301c033020401b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e050401c2272103052101fd020903130220051701060c0201cf080a1a041201870700,410) else (0x2d32fb02062e2d32f901df0405338701d00205019f29020501c31c110304030c0c092004080703070402a5030701c107073b04042d32f901df03050a0e02080712060401c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e230602080d100f2005030117020807081807032d32f901df030501af30020502ab1802080a0e020807190707035b31f8087901b73304020906031f0c0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f010417011807010c10030503042c070232f002070509110703130a130b020804215401a801020b1120070307070c16100101c020020501d7091e010513060101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602019f180c14280502050306010f0f0b071e09021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e050302d40e2a07050906032d32fb01c038040402c9070829040432a101df1907101201870700,494)))) else (if page<74 then (if page<72 then (0x1c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060134a30303010809100807083a0b012d34a10714041406040711030d0803041108022901f807071a01100f3109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b07012d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060201f709190f0818060231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e12050301b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302bd1002061f0208071905032001c018070514060301c02b0d030301c0032d08072201870700,503) else (if page<73 then (0x2d32f901c00305018801b60a31040401c50106019f291207072106012d32d901e007090b0422080201a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a080609060202b13f030e0703060702182703020c07050418090101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908032f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050302c9010601bf1001b0102f050402b401071001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c9102f030501a201b20e310e050502c42807030d050301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a060301bb019609111f020f10010e0a02018d0401bc04120a04100b0902308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a010401ab020208291b0703019f2808210404019f1031100f030601880800,590) else (0x2b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301bb0c020501c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b020401bb0c1424040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401db21020501e01c03030608060101c020010f010e05070101c020100f040301cf1810080302018c07000201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c0301103002022010020238081003014004020202020c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050140010320040401890400328101d10f1004050403090403050741080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e06020233c707050c0e060b050c300b0130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c029050208072101880a00,455))) else (if page<76 then (if page<75 then (0x1c02002050183019f0d1e161e060402ca0711101a011d0704019f1e2a17010906022d02bf043a04051902f302072d02df041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004030c0440030120023e03012001031001030408020202063803012101ff0418051b02030e210a014001021001020420020101c00b10081c050108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e0110b0309060201e0100c0303063807010402a606022e0504032b01ff060c0f1502052e0a01030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8300c030918018c0700,420) else (0x1f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050102a70c103003020c030d090101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030120010310010302043c03014001021001020220020101c01f110f051d06010818020101fe01091b040240010320010302040c030120080202040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001cf0e21040501b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e20220908018e0700,454)) else (if page<77 then (0x100103019d32970908040233c90718180404018901b532fa11090f19070331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100305029107090f04042f8502e3100305071910080201c03f0505080f06020e2908030213090f080140010320020e0301050407200a1a0602030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f3003022306021018020230bc02be12030732fa0a0806020f2007032f8502f3270810050201fb04030d040240010320010301c0201908040202d92117030302d90818081005031001b01028070907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e03130702328302ec12020705060101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f0302043801900700,455) else (0x2b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040202cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803015b34a40c0c041808030609020504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e0020402c0010402b337020333ab0104019d3290070920050101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c030101ff090310251b0601319802c927030308040321031806022fd81b4f01fd020903090c20130b0201e130be02e80f020f06027901e702080e0502400103019d31f62a081801910600,425)))))) else (if page<91 then (if page<84 then (if page<81 then (if page<79 then (0x50901060901082908024201b607031e1a07070302aa35020502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a38060201bd061d031b0503241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e030402d61d02010912010504090102b70318071105030f02ab041404060b032d09020705160601110f1e080201b70c1d180403100f1907030607070202cb2817032104030196080060010108010204400201103002012801012401011e01011001013808020140010304020603013c0102380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d280801142501fb04020f27020503230b0102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102b9370414040202bd010602b8010602b43804060e1001940700,450) else (if page<80 then (0x2bd10080729050201e1030c1504030d28080202cd1b1d030202d90f12030302a8071110190701170802018b01c02602171110070202d9210e030302d928020430d60a0e021e0a0709070901400103200206030134a6041844040201bb061f011e0502018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f030204019807002001020801020240020110300201380820030140041c030103c00102081010030133b518080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a0101050418060111082801960a00,436) else (0x221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030102b0030407290502338e010332fe10180302338e0612030231f302b007071811060220010308010301b53393020402af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e02012702ab180719070a17080110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020202a8021e1d0a0e0308080102bc1d020301e1071110380502338e18290701990500,420))) else (if page<82 then (0x1fc020160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101b001bb20030201e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070102b2024105090212019a0800,396) else (if page<83 then (0x3e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02030102cf031d031b01019f070001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c06010303220311050202b41c030809270601019c040709110b0c2408014001020420020101f90309020c0c04290802100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c03211d041b070260019c0328280d0602018101c11d03160503070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160019b0500,449) else (0x2b00c0305070c10190c090102b81138030301c0012f0107070602010e09181908060301c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f03020408300701018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e2005050710070121171803024e01fd3f051305021a02b118270404018b01c31c2011050302b10a3503070502070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2120019f0400,445)))) else (if page<87 then (if page<85 then (0x806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e040434a30e01050616180807090201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202c03d020302cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d01a40900,399) else (if page<86 then (0x804030d0b041107022f8a02c02808090f060102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e0201291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f041908020289180705140502328801cb0806012f060301e130be02e8030401cf29110303080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a070707090101f00f03020736060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e02023801030808020238060201a70400,423) else (0x1f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e06012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a070702200f01a90a00,382))) else (if page<89 then (if page<88 then (0x3001023e010301ff111015021006010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a17101010060102e002080b04011a02b1112e050408040801339001026f32a302020187328d0201ac0400,417) else (0x2023c03011008020202060202040438030110200202021e0202041c02020818200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb30070904010206080301020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e080206080a0f0820060101f00f0504191f060101f00f03061b0502030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c09070c0805030c091305030c11070132ef0f050718040c0d08010303090309150603030c0903090c140702030c09030414110c080101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124040f0a080101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182001af0400,478)) else (if page<90 then (0x6024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d0403020418061a050232ab01ff070a07050401ff11010609050301e404180504170a0701083802023e010302a607031502190208080101fe0105011b05030501050c070320070201fe01061c021d060201fe01051c0719060201f901050107110d16080201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d030801400102080201b7030003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e01b10400,448) else (0x5001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b0071103055a31d101f80308019907070a07070220080101f807050c11050202b0071110040332ab01f807070a0709011f090102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b110701328801c206030513200601b80900,520))))) else (if page<98 then (if page<94 then (if page<92 then (0x1ff0c1c080c050131cd0401f80304121e070231d101f80708171108070101f50a161a0601c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc03180414050201fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f85010201f72eac0390030102024003010401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f060201fc01022107190101bb0800,456) else (if page<93 then (0xe02080301100404030110100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c01f808090e0217070131cd01ff040d0b0b15070101ff0301180c050201fc031113041401c10700,364) else (0x10020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b70718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e020801c70400,340))) else (if page<96 then (if page<95 then (0x2a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c03011c02f10202200802020206020204040801d1040001f00f0302041806016b01e01f0302040801d008000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120010304020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220020201cd0400,338) else (0x4021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f8060111100501040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b0010502a50403111001d40600,354)) else (if page<97 then (0x2020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e10202338901022d358b020334b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01ff0501080d0601de0800,320) else (0x280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e0301040c04030110020201ed040008020e030108040c01e90400,297)))) else (if page<101 then (if page<99 then (0x1c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be02990200,280) else (if page<100 then (0x1a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d002c50200,280) else (0x19c01010197010101940101018f038d020001a8010101a40101019c010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a802e90200,280))) else (if page<103 then (if page<102 then (0x7801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a0038d0200,266) else (0x4b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b03b10200,219)) else (if page<104 then (0x3101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005303dd0200,216) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902002b2ff10200152df702001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b04810200,242)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6709 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6709, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨864,0x6c8f4de24b08003e41e40f106d03601820a8050824010e0610180080030011,32,0xb540aa804c8dac0536586428396310bbe0d806b3833501a812486ff05d030e668d0d15866f289e3c80d0f1a1b32ba5a54cef169406e8023c00796ae⟩,
⟨1170,0x3757ac90fe04001f20f106683040e806102d0110032014,11,0x5b64bc916e030b43a4c80f05480a3268d06ff0644⟩,
⟨6709,0xd91e9bc3f810007c83c41d00d8060821c0c205a0180080032011,27,0x476c6f28f3819c20a6c0f781ea014c12486b38209166e02d83220dfe2d5c61ccc401a3434566878d0d9a303438044403a000f⟩,
⟨864,0x3647a6f12584001f20f207883681b00c1054028412008703080c0040011,42,0xb04981b33d05850ba796fd01fe395c05307840536141cb1886b50d461aa0375068a0d4e68d403a065c06c061ccc6d18fc346868ac337944f1e403c78d0f1a1b2d2a6778cfb169406e8023c00796ae⟩,
⟨6710,0x3757a6fce887f02000f907883a01b40d806082a010e06102d0080032008,23,0x327c249199e1ace67ac1049676166e219c0240287011e04446ff17d01cd404c03221a1e3436003cc401a34⟩,
⟨6711,0xdd5eb1f4de24b0fe07702000f907883a01b40d806082a01420900438184040010,42,0xa4294592dae5cccb94108f333c665092399eb33d261688f096fd203c338428c83bf00f402000398356346c3868be80dfe1cd468300888e7e3416115824416ae001e68d0a278f1e341a3c80d0f1a1b⟩,
⟨43,0x1bd7d64e74737424b05402600c2055028013405002000c0044010005,8,0x560a5001701ec013635f8c398115⟩,
⟨3411,0x6c8f4dfa0012584001f20f207883a01b40d806082a014209804381840620280100060022008,53,0xd5328b0548cba785b22506589404c84022bc2577014a085e086e24c80178c9f333c6650cf599e92d3a5dd4b0e16191ace00acc399a343456513cd0699a33350141c4ff19de2d28179c2e117d01cd4386808a8dfe0ba06574b4a96ae1e406878d0d800f⟩,
⟨6712,0x15409a03a01880a4022005,4,0x12207b004d8115⟩,
⟨6713,0x3647a6f0f804001f20f207883a01b40c105d01840b403a01880a4022005,15,0x606cb0496142e9e359cd1c19e82dfa0e0c047850713fc37f8d0f1a1b⟩,
⟨1488,0x1b23d3783e41e40f106d03601820a8050824010e0610200080030011,62,0x9c11524305a592084d8bc32496493c8ea999e33284e88cf599e933d04bc88f096fd297633841d6007600e60d586a99a39342c0454be80b4f1bfc39a82e105d034563c78d068f20343c686ccb799c333bc5a509f50bdf13fc0d80b4c195d2d2a3e003b90fc31ff068a41ba008f001e5ab8a278c0a⟩,
⟨3011,0x6eaf4de24b0fe04001f20f107403681b00c1054021c0c205a0280080032011,20,0x924359c053020905282cdc1518126016c68d83220dfe30e66200d1a1a1e3436044403a000f⟩,
⟨3411,0x6c8c43a1f008003c81e20e806683241740b0,4,0x30365824b0a174f⟩,
⟨864,0x3647ac7d3783e41e40da06c03041500900438184080020,68,0x17ec4094a82982d1e1a3ce080f0f7a03dc3298600815f01fe40006b38d532f2a4754ccf19eb33d267a0b7e8e570f0817ac35506a30d501a9c5e185d027d4141c5ef89fe06c068dccfb19de337c6574b4a16982d2a3e007cf0772346068781ba1a1c1f86686c7fc16ae011e003cd1498da31f868d0d15866f289e3c786050773⟩,
⟨1488,0x69bb37424b0cd04401b40c105402841200500100060022005,10,0x9f5003c0162513c2f305bf066a22802f3808f⟩,
⟨1906,0x3647a6ece8892c3340c105082640e406102880a4022005,8,0x14d403a02850b6b28a44fd49f8144f⟩,
⟨1906,0x6c8f593a6ecdd092c46222408003c41d00c105c02840c20510148060022005,21,0x15c32bd25b88a3f850a2d7c29a8b12962601d058c42e105df0ee43f1ca27995d33bc67c02f38de5⟩,
⟨1906,0x1b23d3769b44960f907903681b00c105402841200870308080030011,43,0x59f08c496560a14177ca35179e2c665398c0d961923b633806b31a1e1b561dc828104fb1bca174006a08a00b7e179cc399a343456513ccae969533bc5a50b88983a1f3c037c790000f34526874d0c96ae⟩,
⟨3011,0x1b50d91eb274dc24b05401840a00300100064022005,20,0x86a246c28e82eb064002680a3860f02f60a6c01c80ab30e66298d1a1a2b0cde19700888074⟩,
⟨4489,0x6eaf593a6e12588c444810007883a01820b8054026012006102880a0022005,18,0xaf4947f0a14570cb5f0a6a044c5894b1301cb2d96683045308a0289e6778cf80de5⟩,
⟨3011,0xd91eb274dc24b11888902000f207883a01820b805402400c20300100064022005,19,0x1aa86a40644025a04c08c48dae0a0414005e19a301f723f1cc401a34345619bc78f065c⟩,
⟨5858,0x6c8f591a9bd37092c3e010007903c41d00c105401840a00300100064022005,31,0x3520bca869f2c32246c49086b6086a10b46b302eb0564026804c80d4025a183c0bd829b007202acc399880314c68d0d15866f1e3c68600888074⟩,
⟨3011,0xd91ea6f4dc23111204001e40f107403041700a804801840800300100064022005,17,0x50a28d404b4b1888772c3236ac6b305020a005b885e19a343456513c60519de⟩,
⟨5858,0x3647ac9d3703e41e40f106d03601820b005402841300900438184080028,34,0x9da91b023ca606c942929c113867a4cf412f22bf044ecb3b167429762ff443417d0044c072cd031a0c1140003cd15944f1e3c3028b4c196f2d2a5c44c1d16ae⟩,
⟨5858,0x6c8f593a6e07c83c81e20da06c03041500a1048021c0c20400188080032011,19,0x1a6848d86440640133826601300c1e5b88c401a34345619bca278c0a0cb801d000789fe⟩,
⟨6710,0xd91ea6c1f20f206d03601820a8048021c0c20400140080032011,73,0xd7c0f143598786850a2bc24078b31927f28b65938a8f058b236059ecc0d8409086e4a14392895111384094cf599e933d057e0b32167928b04a704340a6a25e407303800bb029762ff41131a05341822844501880312663f0d1a1a2b289e3c78b4c198732de67d832e09fe2dc42f0cb4a169530745c44b570f9e01be3c80605000f34520d803b99a1d⟩,
⟨6711,0x1babce8092c38010007c830416009804801c00c205602a012007002e01600a4010005,23,0xbb066402341eae3d0c0e619021bd852ec1c6038a044c2dc473f9a0c1ff05ab8009008f31006298d1a017b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1906,0xd91e9b41f20f206d03601820a8048021c080011,92,0x1b722e7081295fb17f6520060096561ea03d4817f0f38200007b40f70dab2f2a02e88ea8d66333c354c12219eb33d267a0c3a9a302d4037a87dc8fd20a7e147434d06870d3e1a645a884d2346e338031b863d05641338266013006c6183c0bd9a36343c5b885ef89fe178601d0088865c0ee467f0cf819de32825a50b4c169530745c447cf00df2d5c0048047800f34526200c531934346868ac337944f18143c803b98360176c1e8cd0e9a19⟩,
⟨3011,0x1a6ece886d81fe0f9060829812c036,2,0x52a8a65⟩,
⟨3073,0x69bb3a212801e80e806e030014806402e005,4,0xde0246c2c48142⟩,
⟨5627,0x1b23d3767444961fc0fd06d82000f906d030417407103080f80740300148080032005,34,0xbc710001b5c5b74b860b951ffc40945e18c012dc0616829f8fbd1f7817e404319340c7a04c02d402b202226200096885405d605ec19b808f0c1e6298d1a1a2b⟩,
⟨5858,0x34dd9d1cdd053819c0c1050814009e04d02300e804e01b00b804001a005,6,0x2c8084208bc246c05100a4⟩,
⟨5858,0x3647ac8d4de9bb3a39ba133092c3f41f008003e41e40f106c03241820ba05081c80d206602d01580a805002400e804e02400b8040010005,33,0x170828fe67a0c1998241aa658706b48d662dc436acbca9615003809487a60ca11e8e6310d180f291bd83ee400918e0346868ac337944f02221158bb71633⟩,
⟨6710,0x6eaf4dd9d10db03e418207303801a40cc04801f00e806002900d806402e005,27,0x2e70121824d204a61e4c4f8bc332043004664053f1f7a3ef07a18ff8002464d008885a810a80bac0bd8337011e183cc531a34⟩,
⟨5627,0x6c8f537a6ecbb892c2000f907903681b00c906082a01420610180080020005,62,0x5118596173c40947bf961e2c4c3d306e68dce1bca6460d1816e21bda3ee4d1b16331f3c57ec15a82eb025a0dac0dd0ff834526298c9a066f343a1228b650b7002f60d8c159060f02220cdc047863d0c6e191009808a03418682cc401a34345639f822b0f20330e5a54cef19f033ec5a50bb716ae⟩,
⟨5858,0x6c8f4dd9d108b04001f20f207883801b40d806603241820b0050826012008702b010006c017,32,0x30b4598ca3f977d2cc85e545fe91d528b05258ccf12f233d667a4cf407282cf209105328a6a0024003ca278c0a2d3065bcb4a99de33e05a50bb716ae⟩,
⟨5858,0x1b23d646a6f4dd9ba08b04001f20f207883801b40d806603241820b0050824010e056020008002e010,21,0xa2077c1178a5d85890b405b886b31a2b341a122808884561814003cd061a0b09105a60bb716ae⟩,
⟨6710,0x6c8c3e010007c83c81e20d806683241740b0,8,0x30665f78c0d99e82c28354cb0e176e⟩,
⟨1340,0xd91ea6c2000f907903681b00c906082a01200870308100040010,54,0xa1891b199024cc7ab8f430a7837a8c80187430ea61dcb711a361f3c27c04ff15fb33bc5a507fc16ae3452629878f16ca16e005ec1b182b20c1e044419b808f0c7a18dc322013011406830d058360001e6200d1a1a2b1cfc122022b0f2018141dccd0e976e⟩,
⟨1340,0x6c8f4da0f907903681b00c1054024010e040,28,0xbf23e88b8a17110a78190831e81301140683073f1a0b08ac12203b903600ee63c805db000f31006298d1a1a2b18146874d0c87a3⟩,
⟨1906,0x34da24b08c03e41b40d90300168090005,10,0xbae0ce0045668787310eff19c83b28d0e9a19⟩,
⟨1907,0x1ac907c83681b2060,2,0xbf00eff⟩,
⟨2998,0x3647a6d12583e41e40da06c83041500900438180040018,54,0x42a0a42060e299411588e101d0398875399ea2fbe6778cee19872c3258686d58d662e2258ccc1d0f9e09f400e827e07720162134819a88a0341812202e105e40bbe173c2f196ae011e003cd14987331006298d1a1a2b1d946874d0c9a0d34203aa87fc0773⟩,
⟨59,0x6c8f53624b07c83c81b40d906082a010e060026012406c0300140080022008,40,0x303646c0c168a422d1e08ac73119ea2fbe661ccef19dc2c3400ec453183a1abe3e786d58dae09f8036801c96ae001e68a4c399880346868ac7651a1d1cfe22806b3077314d421a07550ff8⟩,
⟨5627,0xd91ea6c1f20f207883681b20cd06082dc1600a004381800b404902000d8022008,32,0x1e9846c01940a42346013e80f5022b1f7236ac1098e621d4e5868b5319ea33082f945f596ae001e6200c669a34345630287300eca343a1dccb88983a⟩,
⟨59,0x6c8f4da0f907903681820a8048021c0c0040,90,0xc7606c4319c400c6990d42204a10902100dab2f2a287ca9a91b01e9857844ad832810be215ca4b059007dc0f941fb86cb0d6c0070be99741346007d409101ea1c3408ac7dc82131cc43a9ca7695fb30745c447cf09f013fc00ec2d40b3710d029a86b302b3016c04d40578081091068543b91a0b340a2dc473f9a0c11400da80980111176c1dcc7650eaa1ff0023c0079a2931006334c701a34345619bc6051a1d34321e8c730053c⟩,
⟨43,0x1b23d63e9bc1f20f206d03201820a804c02400c20580200080030005,52,0x28b216c8bc90beb33ea00d40c08d6713fc67a8cf4887f005600b4b47901e065001a41c18f801f3c07a808a81fc03f45f4027d9a0c052037f873504880bc8173c2f18ff82d5c68a4c669a343456513cd068f201f860dd06051a1e34360ce8670808f⟩,
⟨45,0x1bd7d64892c15006102c012406002000c8044010005,37,0x69f1a902158bca8429087c094cc62187706460ca0122009a014c10b4151829b01560048c3998cd0cde3c7871f0130056629a809b84fb015e0da8047811101902cb40241880⟩,
⟨1060,0x69bc2c00e003881840b0049010006c014008,2,0x3488290⟩,
⟨2998,0xdd5eb242000f907883a01b40cd06081d00c205a02c0124032005,9,0x19f5092467a40f501fb1bfc39a8b570111⟩,
⟨5627,0x3757a9d08003e41e20e80700368182074030816009202000d8064022005,14,0x3c206a80d4e2ed86b380af09f663f0d0f011106d46200d1a008f⟩,
⟨43,0x3647ac7d3783e41e40da06c83041500900308100040005,33,0xd6704122ed86ff0e7e091057ec7c00f9e08482cdc024002b06743384bb01437343c0dd07e19a1b1ff0023cd14988031f868d0d15866f1cc03c8078f0c0a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨2998,0x1b23d64e9bb4da24b07c83c81b40d906082a01200870308080030011,45,0x181b236060b4521168f33d46778cc396192c34359c6d60ce00a0413ec05880d401d003ac269163311405f40d060e6a0b8417902ef85cf2ec050dc7e396ae30e668d0d15971130743e7806f8f20001e68a4d0e9a19⟩,
⟨1488,0x34dda6d08803e41e40f106d03641820a804c82400c20400100060022005,14,0x5f985d02f6a6648cae84fb285c50b0a1a8cda2d5c30287901711⟩,
⟨1488,0xd91e9b41f20f206d03041500900438100030011,39,0x677cbdb16192eb85d686d58ce00a0413ec6b300b101a81348b1988a0341817082f205df0ba068785db183a2e223e7806f9a2930e668d0d158c0a1e4000ac01d853c0f466874d0c800f⟩,
⟨1488,0x6c8f4da0f907903681820a8048021c080018,24,0x17b25ed4b889633285c50b0a1a1a0c0bc65b28d0584880ba0513c6051a0d1e4000ac01d853c0f466874d0c800f⟩,
⟨45,0x3757ac9d3769b449610007883a01900b005401840b00300100064022005,31,0x524c80f085f0a32359c04d00a619c03794149802d007261ccd0a9a05041237f873f8b37054601d008886cb01902cb405b1a0c114004c0c401a34⟩,
⟨2998,0x3757af6d6489981f20f107403681b20c105e02dc1600740308154092005,16,0x2cc6581cb8619f52cb83a4ccf4901e03ea07ec0fe01fa2d5c68d07301711⟩,
⟨1170,0xdd5eb241f20f607883a01c00cd06082dc0c205e02d01600a002000c804401c005,17,0x19ea33ec59b0249101e014c1e1814a187331f8044403a0b37016c6200d1a1711⟩,
⟨45,0xd91eb274dda6d12583e41e40da06c83041500900308080032005,64,0x2d1e67a8c1691891e7058680f78dac003814081f704921ace33805db002d0b2068c035b02a32fa608247dc80c82fa037f8bb00fc72d5c19bc78f065c06d439fcd030226056604445968b370c4402d8b88983a114c3e7806f8f2034526874d0c8a6a050e01d02441a0b341822800980e60011e6200d1a1a2b⟩,
⟨675,0x1bab11284001f20f2074036817006102c0154092005,8,0x30b45a3c80f17b503ec3868d1a19ea⟩,
⟨1170,0x6c8c44a10007c83c81d00d705c02dc10e036,7,0x606c8d8182d14845a3ccc219ea⟩,
⟨4489,0x49616003901840b405802b01500a004c01b008002e006,12,0xd861e183c206d404860910c3a98ee1bd437ac3378f1e⟩,
⟨5627,0x6c8f4dc24b11283e41e40f106d036419a0c105b82a0130087030814009804901b00a0040017,39,0x4b28b0d15f8235c430cb00979511363520a8d0fbd2a0c4624bc8181b2cf85aacb9797ca1c6c5ed424902a333d45ab8009000f31f868d0d158e601e3c39fcb6588a02e2260e84530a6a⟩,
⟨5627,0x3647ac8d4d83e41e40da06c830416e0a804c024010e061024810006c028012008002e014,45,0x170b28fe57846b4889c28b05e54afc166425e45864a5d960717d667d8cf819de331e65b0afd8d66015e13ecb571a34289e3c781131a2b2e2260e84530f9e01be1220d059a0c11403c80d148c0a005668740078a6a⟩,
⟨45,0x3647a6d07c83c81b40c1054024010e040,61,0x16252bc25d3c6b302091bec0af044e07002bf052ecb0399df33245ed8baf975c2eb43380afd9a1e005a29a8453183a2e22188859b82b3050e3e7805b007401be12201131a0b340c6830450036a0260044432e05d000563c8001d8e600a785ab8047800f34526200d1a1a2b18146874d0c87a3⟩,
⟨59,0x6c8f4de24b07c83c81d20e106d83601820a80388080022005,33,0x426015600bc272867516de00b844f06a601ac041810304fc03d40cd8670976e1ee4023cc399a34345619bca2797f71f8668c0d0e01151bfc6878d0d8e7d⟩,
⟨214,0x6c8f4de0f907903c01b60d806082a00c00400100060022005,34,0x491009a086a0a6c05583070a18240c19a8b4f0a1c22782e089f30bca50145dd003b1f44023cc3998a6346868aca6606b00cde51f8a278c0a1f863bf4d0f1a1b⟩,
⟨1340,0x3647a9dcdd892c2000f907883a01c20de06e03601500490180080022005,15,0x6728bd099ec2f0a59e46b389b4007434bcc399a3434560cd444f008f⟩,
⟨214,0x3647a6f07c83c81b60d806082a00c00400100060022005,31,0x5898b4e99df33d46724ce417a12eaa338429e04d12c6422782e085e5280a2ee8c1d00d62d5c5330358066f28f451eca278c0a343c686cb870efd⟩,
⟨214,0x3647a6f07c83c81b60d806082a01200600200080030005,18,0x5dd14051f04178423e048801ac3fe0a6614a70d60513c3378c0a1f863bf4d0f1a1b⟩,
⟨59,0x3647a6f12583e41e40e9070836c1b00c10540080022005,4,0x763e087fc0fc3⟩,
⟨1340,0x69bc0e205a024806402200a,2,0x1b884fc⟩,
⟨1488,0x1bd7d64892c1b60a803881640600280100064022005,22,0x2860a6a054202d02130675005e00b864e06a630e6620033797f728fc513c08a8dfe1cfa01d05b7889e⟩,
⟨1340,0xd91e9bc4960f907803a01c20db06c03041500a10100064022005,28,0x339467b0bd096792eac219c53502870ba0338429e060e13e63e880479880346868ac73e97f728fc51e8a3d944f343c686cb870074⟩,
⟨1488,0x36479d112584001f40f907883a01c20de06e03601500550248080032005,13,0x19ca33d85e84b3c97ab10ce29a809801350c666200d1a1a2b⟩,
⟨59,0x3647a6f07c83c81b60d806082a00c00400100064022005,31,0x5898b4e99df33d458c4ce499c833965e84baa8ce10ba014f05dd003b2d5c5330bfb86b00cde51f8a3d147b289e3028b870efd1bfc6878d0d8e7d⟩,
⟨59,0x3647ac7d3783e41e40db06c03041500900300100040005,38,0xb13169d33be67a8ce499c82f425d5467085d02c643e087cf17f508f8122001d80d61bfc5c38d0f0efd1f86686c7fc16ae345239f4a6617f7294e1ac0337947e28f451eca278c0a⟩,
⟨214,0x3647a6ece8e5d84960fa07c83c81d203a0148080022008,11,0x14302588a6a1f440c28c1d0f72314c68d0d1584d2⟩,
⟨1340,0x337424b07c83a01c20db06c03040c0018,10,0xa008ef00bca5c38a3d147b289e1778a6614a7⟩,
⟨1488,0x1b23d3767472ec24b07d03c00e403a0148080022008,8,0xa1812c45350903062a3e88d1a1a2b⟩,
⟨5627,0x1b23d646a6c4cc24b0f804001f40f207883a016004c,4,0x2f2a58646b48d66⟩,
⟨5858,0x6c8f4dda6dce8e5d84960fa07c83c81c00d806082e812008703000e8052020,32,0x23aa36ac67004ff01a61d6cafd99df333c67accf4167914ca29a8d0f16332e2203a077f85d01d4e61ccd1a1a2b343a686426900d6066a023c0078488⟩,
⟨1488,0xd91e9b84cc24b078036c1200380148080028005,25,0x67507e400dc14d853f0a1817407d11873346868ac337947e289e05ec19a808f09a41220bfa9a1016d6529ca6617f7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨59,0x6c8f4da0f907903601820a8048021c0c0040,47,0x6094b1317de2d38677ccf519c933906718bd097ab2c661740096860f022214f0b8716e201ac134819a84882fea2dac4501a1000765ab8047800f346868acd0e9a190f465330bfb94a70d6019bca3f147a28f600b4a278c0a⟩,
⟨364,0x6c8f4df9ba125836c1500900388184040005,19,0xd837f007406e405b02f104e50a0a3c200479873346868aca6617f7294e2dbc24417f5⟩,
⟨1488,0x19ba12584401b60a803081400600280100044010005,8,0xcea026401b029b0cde513cbfb8b6f⟩,
⟨5858,0x1b2308003f41f40f907883701b00c1,5,0xfe22e1861687fc16ae⟩,
⟨6711,0x6f5f4de07d0308168092005,5,0x1f61a0237f8d0f1a1b⟩,
⟨6713,0x1ac907001fc0fa061028008003e01b,3,0x1a403928f0d⟩,
⟨6714,0x6c8f59224b08003fc1f20f207883a01b60d80648304160087,18,0xb2b177d2f2a68d88ea966b33be6678cfd19eb33d05a88b5706b00cde51f8a3d944f⟩,
⟨6715,0x3647a6f12584001f40f9074036019208804381840a2011,10,0xcf6199f2cf2424cb2b0d670a1414006f29a1b⟩,
⟨6714,0x3647ac912584001fe0f907903c41d00db06c0324182087,7,0x58c4d1d16a42d5c1ac0a27866f⟩,
⟨6714,0x3647ac7d37892c1f20f206d83601820a8048021c0c2020,43,0x1778854063d34761e34d1c87251e1a4094d1d0ce1346e1bf87450225203c5b887c00f9e02d837f8d0f03741f86686c7fc008f001e68a4c7e1a34345619bc73e94cc294e51f8a3d144f1e3c1220bfa8f20⟩,
⟨59,0x3647a6d07c83c81b00c1054024010e040,49,0x16562cf21428cf5003733bc1bf8d1b0ce0044a3598d0f16e209ae58ccb88817001ac3e7806a04d2066a037c4501a3a09102dbcbfa8f200076023c0079a2930e668d0d159a1d34321e8ca6617f7294e1ac0337947e28f400b4a278c0a⟩,
⟨214,0x69bc49609e04e02400e205a02c0124014008,3,0x13f0147047c⟩,
⟨223,0x6c8f53b9ba12584001e40f107403841b60c105402600b00440100044010005,37,0x19a733ba3560b0c95e12f2a218042f0d692f5610084990d6714d4007001780ba050e0da80981a160bc45fd85b7808f310068d0d1597f728fc51e8a3b144f022a37f8d0f0e7d⟩,
⟨223,0x3647a6f12584001e40f1074036c1900c105402600c00580100044010005,26,0x6a10a6a1b5c0c281f704fa003802bc48781a502f6227806f98a6346868aca3f144f1dfa04540f50ce11bfc6878d0d8e7d⟩,
⟨223,0x3647ac7d37892c1f20f206d83641820a80480180040005,26,0x98089e0bc25fd424400df1f043e7806b033a19c25d84a1c170e1dfa3f0c7fc008f34526200d1a1a2b1cfa5330a538e60⟩,
⟨223,0x1b23d36892c1f20f206d83641820a80480180040005,39,0x13e86d700a71ad2024c01d08e114d433800741a1e1d4e3bfca12943809a40cd42ef048802605fd45b588a03420037c047987331006334d1a1a2b343a6864a6617f7294e51f8a278e60⟩,
⟨1239,0xdebe9bc2000f907883a01b60c105401840b00490200080022005,48,0x295659e8c000bfd33d467e8cc9198c1e8e25accfb19f433f23cc44ff002f2e185b8019405d00706087c0f5033609f634bcb57008f30e66334be317d429985fdc358066f28fc51e8a3d944f16de3c8060501151bfc6878d0d8e7d⟩,
⟨364,0x3647ac7d3783e41e40db06c83041500900308100040005,51,0x40783c3161b057027f86b386750ba0082406417540a142cdc5968a6a016c0d6003a01300bc4509467084d7022a37f87c00f9e343c05b01ba0fc334363fe00479a2930e66200c7e1a34345619bc73e947e28f4513c7300f1e09105fd47900c0a⟩,
⟨45,0x1b23d3683e41e40c1054024010e040,43,0xf986d7029b015635a42850a6a01d03f1cd0f0ce0284a03500b805de09a40cd409808a002d812205b797f51e40037c730003b28fc529cbfb94cc005a1e8c047800f30e66200d1a1a2b289e3028d0e9a19⟩,
⟨59,0x34df9d012583e41c20da06082e81220870388140092018,13,0x141121b45f4022c0391340c6830047800f0a1e6878d0d9332⟩,
⟨223,0x12588941f20f207083681b00c10580264122087,5,0x13fa22ea4368999170e⟩,
⟨364,0x1b23d37e6e81f60f907903a41c20da06c030413e09104381c40a004902000a0042018,38,0xb70137f28fe59149cc97db2ce83868be80dfe1cd4173c06f9526303660c4b5299f333da2fac3d4089100765ab8d0f1a1b26645c381030fc3001e68c0d0e06ab0d5c19bca278c0a⟩,
⟨364,0xd91e9bf3740fb07c83c81d20e106d036018209f048821c0e20500248100050021,32,0x304e5c08c0d97db30623ff47ff16a533f267cccf687a811221aa81c883710cb805b0b57008f343c686cb8702061f86003cd181a1c0d5c19bca278c0a⟩,
⟨884,0xd37e6e81f40f907a03c81b40d8060827c12208703881800a004902000a0042018,26,0x9b596561dbe59d070d17d01bfc39a82e796a501be67b45f587a8112200ecb571a1e34364cc8b870efd0d5c19bca278c0a⟩,
⟨1239,0xd6489984961e008003e81c20d8050027c122060,7,0x5e54bbe94c51d883bb4770136b⟩,
⟨364,0x6c8f4df9ba07c83c81d20da06c030413e09104381c40c00500248100050021,45,0xfaf1d285c08812967217c8595826b98271e94606cc188fd42d4a67e4cf699cb0f50224435506a807220dc432e037402d81ab8b57008f326868d0d15866f289e3028d0f1a1b26645c3877e82061f86003cd181a1c⟩,
⟨223,0x1bd7d37e6e81f20f407903a41c20da06c03041740a804f024410e07103401400920400140084030008,34,0x2ba884e10ce0c90b3a058e0d0807a8be80f4a0dfc37f873518311fa817902e796a501be67b45f587a8112200ecb57000f316663343378c0a343c686c999170e⟩,
⟨223,0xdebe9bf3740f907a03c81d20e106d03601820a804f024410e07103401400920400140084030008,10,0x8ba90da331e177ca7100df2d5c3028999170e⟩,
⟨66,0xd91e9bf3740f907903a41b40d806082a012208703881800a004902000a0042008,51,0x4000b2b17952ce84d909b317b8216449ecb52994c32be67b4cc8998e00841ea05f49a16112252585a786b51cf41a6835506ea0d140e441b881110cb8037c0b616ae011e68d0d15866f289e3028d0d93322e1c3bf468b82061f86003cd181a1c⟩,
⟨223,0x1b23d37e6e81f20f206d036018209104381c40c00510248100050021,29,0xeda1cf4672c75d07a82cac224467906b50d541ba83451a061cd436b01088ceb1bca5ab8007866f289e3028d0f1a1b26645c3877e8d2f⟩,
⟨59,0x1a6fce8092c1f20e106d03041220870388140092018,2,0x1d96cb⟩,
⟨884,0x12584001e40da06c03041700a004c8244110087,3,0x41bc9fd1319⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨59,0x3647a6fcdd03e41e40e906d03601820a8048821c0e20600248100050021,42,0xa3f94a926d63bc0b2b17d62fb659c8b52905333e667b4ce58be90f505f40a4b08911cd417782ef85cf06e800ec03d0356008405b0b57144f18146878d0d93322e1c3bf41030fc3001e68c0d0e00df⟩,
⟨66,0x7c83a01c20da06c0304122040,8,0x29c42f3cb4c16ae289e3028999170e⟩,
⟨223,0x92c2000f206d03601820b80500264122087,4,0x20de4fe898c90a3⟩,
⟨364,0x1b23d37e6e84960f004e02600e204901800a4042005,17,0x1c07e207a82d90dfe0c1c0660d1a1a2b0cde6878d0d817b0672023c08b1a0d⟩,
⟨884,0x3374098030010005c02c010806002000a,5,0x38a312e17082270c0a⟩,
⟨364,0x6c8f4df9ba078027c13007103001400920400148084020005,16,0x31300e2c22d069a0dd40dc41ba08ae115605b03558728011e19bca278c0a⟩,
⟨1239,0x6c8f4df9ba07c83a41b00c104f02600e206002801240800290108060020005,31,0xdd0455841800ac079c19204300d08383c0f506fe00d237f82f205cf319a68d0d15866f18143bf4d0f1a1b1ee408187e19a30343805ec19c808f⟩,
⟨364,0x3647a6fcdd03e41e00e906c030413007103001400920400148084020005,20,0x312e11681c5069a0dd41a28455814306e2183826b816c011e6298d1a1a2b0cde513c6050f72⟩,
⟨59,0x3647a6fcdd03e41e40da06c03041500910438180080021,31,0xe28c4b88ae115611680cc069a0dd41a28735021102d800ec047800f0cde513c287983a1f043f0c7fc0ce12edc010806f970e26643bf460516ae⟩,
⟨364,0x6f5f4df9bb05401e00e2068030016c0a00490200084030005,20,0x1e6221380f5830706580ca84e205b40d346298c66866f289e302871f1a1e34360ce444f008f⟩,
⟨1239,0x1b23d37e6ec1f20e907083681b00c103881680a004902000a4042005,31,0x67b4b3907a814c827f80ce805603ce0c9070781ea2fa001a46ff0e6a2d5c6298c669a3434566878d0d970e1ee408187e19a30343805ec19c808f⟩,
⟨364,0xd91e9bf3760f907483681b00c105401c40c00500248100042005,13,0x62702d81a6826b8ff8346868ac337944f18143bf47b9089e⟩,
⟨59,0x1b23d3783e41e40da06c03041500910438180080021,22,0x535038f19e41a683550e6a042205b001d808f001e19bca278c0a26643e087e18ff819c25db80210efd⟩,
⟨364,0x3757a6fd0067441fc0c105e82a00e206e0340140092028,10,0x49a8dca131a21787d7901e2bb85b80c899a34⟩,
⟨1239,0x3647a6fcdd03e41e80f206d03601820a804c02440c005a028010005000a,48,0x1de067289d1939933224dfc5f4816c1ea654988128f4a30365914beb17db306259c8b5299ea17d668584488b4f0b84177c70d17d006e237f873516ae3456513cd0f1a1b26645c387b9039119c25db87c100421dfa3f0c7fc0c0a⟩,
⟨364,0x1babd37e8033a222507c83dc1e80d706082c81500a404e02600e20680338140092028,8,0x2d83d4c9bf902527325f6cbe116ae⟩,
⟨364,0x3757a6fd00674444a0f907b83d01cc0e106082e816c0b0054029014009f04c02380e206802801240800280100064028008,23,0x6644cb40bed258052fcb28816c0b500ac830b08672c8a6200d1a170e33c83d28d0f1a1b0d56513c3378c0a⟩,
⟨1488,0x1babd6483e41e80ec07083681b00c105b82c014007a038819c0bc040,16,0x1f5e5c0874a19f9204a2f94b3a0be4326868d07ea16a533d42facb57170e⟩,
⟨364,0x3757a6fd0008941f20f707a03981c20c105d02d81500a404f826012208703881a00a004902000a0040019,10,0xb610bb2664044403d089107223028047800f⟩,
⟨364,0x6c8f4df9ba07c83c81b40d806082a01220870300140080028,63,0x3ff49b5970b1dd86728cfa99ee27466644cc7198d26fe2fa4a4b0e7a02d85914b2b05d0304e54987a5181b30625a94cf50beb342c22445a786b50b9e1a6835506a80dd41a2826b8391011e68ac337944f343c686c7b9020619c25db80078f8200843f0c7fc1a303438037cb8713321dfa3028b57003b⟩,
⟨364,0x3647a6fcdd03e41e40da06c03041500910438180080028,34,0x76d0e7a33963ae85f29656112233c835a86aa0dd41a28d030e6a1b5808446758de502d8003c337944f18146878d0d93322e1c3e087e18ff819c25db80210efd⟩,
⟨1239,0x3647a6fcdd03e41d20e106d03601820a004c01c40b40500248100052005,39,0x67a8b390beb123022b845589fe033a01580f38b4f0648383c2e105df03d45f4003483711bfc39a8b5718a6319a68d0d159a1e34365c387b902061f8668c0d0e017b06720e44605008f⟩,
⟨1488,0x6c8f5939ba08003e41e80e906d03601820a004c01c40b604902000a4040005,31,0x3d280ce983104885a94c3b19ea05640e245f5860f022222b845589fe0b9e066034d068a2d5c0048c4018a6346868ac337944f181438f819c808f⟩,
⟨59,0x1b23d37e6e81f20f206d03601820a8048821c0c0040,24,0x422135c73505d002d86878d0d820619c25db80078f8200843f0c7fc1a303438037cb8713321dfa3028b57003b⟩,
⟨86,0x1b23d37e6ec1f20e907083681b00c105001c40b40500248100052005,31,0x67a8b390beb14c827f80ce805603ce0c9070781ea2fa001a46ff0e6a2d5c6298c669a3434566878d0d970e1ee408187e19a30343805ec19c808f⟩,
⟨364,0x24b05d82600b6018,5,0x5ce0d581ab8337944f⟩,
⟨86,0xd91e9bf3760f906d03601900c105402601220710300140080005,41,0x1701133e5ee87ff167233f267cccf50be517c82fac9ab8b4f02d8299053509c4071e189c34d06aa00ac5ab80479a2b0cde513c6051a1e34364cc8b870f7200843bf41030ce11f8668c0d0e089e⟩,
⟨59,0xd91e9bc1f20f206d03601820a8048821c0c0040,25,0xa6a071e33c834d06aa1cd4084402b003b01be33847c1176e00845c389990efd1f863fe0b57008f001e19bca278c0a⟩,
⟨86,0x8c044a10007b83d01e40e106d03601ae0c105c02c81480a004f8270130060,10,0xb70148626fe3bc076f13992fac5f08ce019cb⟩,
⟨529,0xd646a6c4602250a404001ee0f407903981c20da06c03041740b805b029013e09c04c02440d00670300124010005,15,0x36ac9b3032603d23bb46b314cd1d885944bda80562c8a4cc8ce599e7⟩,
⟨529,0x3591a9b11805201f20f407903841b40d806082e81600a404f824410e0670300124080008,27,0xc980f48d661b563b10a6297b5178459c810886ab2176003c337944f01be30287b90beb2664672cc1896a52d5c5c38cf68042⟩,
⟨911,0x11804001ee0f207083681b00a004e826c12a060,6,0xbeb17b81de04e909d199cb⟩,
⟨1239,0x34dda3f11803e41e80f207083681b00c406082e81600a405002740c0040,22,0xa508a53277859c8573954827ac5928b22137f071e6638cc68bea292c513c6050beb2d4a5ab8b8719ed⟩,
⟨1488,0xd91eb23537a6ed1fe7401f20f207083681b00c1058024410e0720388180092040,30,0x36586d409ae1c0010895262e643d30c0d98312d4a0818d180fb9319a68d0d1580422d9667b45eb007a0bc8683006f970e26643028b57000f⟩,
⟨86,0x49623011284001ee0f407903981c20da06c03041740b805b029013e09c04c02440f4060,14,0x9b317951dda4000a668ec42ca25ed402b16452cac4cc8ce599e7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨86,0x1b23d646a6f4dda3fce803e41e80f207083681b00c1058024410e07a03881800a0040,45,0xdca1b0836f46b30faf203c36ac7621701298a5ed47ff1025178459c85f2005621761c0036a06cb09ae5498b99181b30625a94c899a343456037c7b9004234185b2c6050beb2664672ccf699f333f22f58b57170e⟩,
⟨1955,0xd91e9b41f20f207083681b00c1054021c0e20600280124080028,62,0xe00a402f8217c43901e92ef635989829450233e657ccac1744331c6634bdc181b17d460fcc2d17ca305a4eb0a9416e300ac3ef42e80dfe010e01e80889a1533ac1790d0a1a052d9639fc5eb1a0c08d42284450008f001e6334d1a1a2b289e6864287803b1f64010806f970e266400b460516ae⟩,
⟨2144,0x6c8f4dc24b06082c413009103901c4052005,11,0x68309a785e40bbe02184ff008f314c68d0d159a10⟩,
⟨529,0x6a6f4dc14807c83d01e40e106d03601880c105d02c0148091043819c0c004902000d8030008,21,0x2110bbc5f4026b8be52ce468505329a12341839a82f205cf3420037c60519ea17d64cc8b57170e⟩,
⟨2643,0x4600e406002d01580a804001c00d805c02c00c8040010005,17,0x2b208b4091033f868730ea62581c50dea1bd637b0009008f0cde513c6050111⟩,
⟨2643,0x3647a6e03901c40d006703001400920400148064020005,23,0x22ec34d0e7f14a618d40f903811156050c3078087028c6200c66866f289e302819c808f033a6298d1a1a2b⟩,
⟨5078,0x3647a9bd3703e41e40e106d036018209104381c80e20600280124080029,32,0x422177c529819d2a4c5cc87a6181b30625a94cf50beb10c00818d180fb9314c6334d1a1a2b0a1e684006f970e26643028b570f7200840ce4047800f⟩,
⟨5137,0x69b849612806082c41300910388124052005,7,0x68309a785e40bbe05144ff1a10⟩,
⟨6714,0xdd589981f20f407903841b40d806082e816e0b005001e80e20680300140080030,13,0x99f2e025ed47ff167217c867a85f596ae33e667e45f2970e⟩,
⟨6714,0x6eaf58fa6e07c83c81d20e106d03601820ba058028013008703d01c40c00500248100052018,30,0x89d8a522f7060fcbe5164e347421505350be5060e0dec18888bb341817902e118a634683028d080fb21ee40ce4047800f33082facb57170e⟩,
⟨86,0x3647a9bd3703e41e40e106d036018209104381c40c00500248100052019,73,0x127f2b8810088eb001c0af207a4342177b1acc0ac898285890d961ad836f101e2f70606ccaf985a2f9460b49d615282c9c6758cc7005617ac68305f5091b04682e3c28e82ec118622ac29981430c1e05180888012310062cc3378fb21ee401080bd8339011e3d5c7dd8fbc1f7a285c7e393d633082faca0880df18146298d1a1a2b001e4cc8b57170e⟩,
⟨86,0x6c8f4da0f907903841b40d806082a010e0710300140092040,22,0xd1d05df00ac50447de93d60f46003cc531a3434566874d0c9a100076010806f970e266400b460516ae⟩,
⟨1955,0xd91ea6f4dda3fce803e41e40e106f83681b00c1058024410e0720388180092040,14,0xb5297d6040c5f40d1805d01f72003cd030c0a33da2f58b57170e⟩,
⟨1955,0x6c8f4da0f907903841b40d806082a010e0710300124080028,25,0x17b82f323b146d58d661f8e1e8c77699cb34282f5823508a111405ab8d0c850f00764cc8016970e1bca33a46758056⟩,
⟨529,0x3647a9bd3703e41e40e106d036018209104381c80e20600288124080029,48,0x1c7c37b00ab85d007140e0445d88c31156050c307814604221aa834f946a19e433d4535019d2a4c5cc87a6181b30625a941031a301f726334337944f1ee4010819c808f33d42faca0880df18146298d1a1a2b001e4cc8b57170e⟩,
⟨86,0x3647a6d07c83c81c20da06c03041500870388180092040,31,0x5ee0bcc8ec51dda672c5f296561b5635986790fc71f7a0844a0887a319d633a46f2805601be5c3899916ae001e6298d1a1a2b1814686401d802d⟩,
⟨529,0x37afac7d3767402000f907a03c81c00da06c03041500910438180092040,24,0xc440aecb3a06b62d4a01e80910633022a67b411585e404262f5806f96ae001e62003379a0c2668398873f8c0a⟩,
⟨1488,0xd91eb23537a6ecff04041f20e506082c01500a0048821c0e40710280124074028,33,0xacd14d420c06af8dab2f2a4d8c858151a252e577041f8d6610be215c6c209351ef437284d399131a2e40a47a98f2904084078b8a000f34684094b8a9a2b⟩,
⟨1955,0x3c81b40d806682e01600a004c824411c087,3,0x47f483710a3⟩,
⟨1488,0x3647a6d07c83c81b40d806082a010e0710300124080028,51,0xb2435b061600f4048831981150bc8084c3d190be14d436ac6b30cf319d633a42e80f380408409480f17152e280844d0a9a0516e24cd073f9a0c08d42280b571880346868ac3378c0a0a1e00ec0168eff040c68c07dc8ea700ac6874d0c800f⟩,
⟨2144,0x3647a6e125830416209103901c4052005,2,0x4301319⟩,
⟨529,0x6c8f4da10007c83c81b40d806082a01400870388180092040,35,0x22ec0cc0b641cc408acb3a0a65033a3d30c1896a533d408445f58bee01be5ab8c4018a6346868acd08020634603ee443005d01d4e0158d0e9a19007600b4605000f⟩,
⟨529,0x3647a6d07c83c81b40d806082a01400870388180092040,47,0x173c10987a303d442f818c97951b5c357c6b30d841b94294c6798a6a1ea606747948204204a4078b8a971420520844b5718a6319a644cd1a1a2b0a1e684077f8d170672023c43005d01d4e0158d0e9a19007600b4605000f⟩,
⟨86,0x1b23d3683e41e40da06c03041500870388180092040,22,0x5b588bb06d64c8899393340b881fe410885d01a2e3a9c02b008f001e68d0d158c0a343a686401d802d⟩,
⟨529,0x1b2307c83c81e20da06c0304122040,9,0xbdf179e5a609aa183a2e225ab8a278c0a⟩,
⟨1239,0x6c8f4dda3f11803e41e80f207083681b00d706082e81600a004c02440c0040,27,0x4dfcb70139d203c135c81015262e6440947768ef030365914b2b17db2fac60c4b3916a5345630280210be72e1c5ab8ce599ed⟩,
⟨483,0xdd5ea743f80f907083040e807103401940aa005,2,0xf781e3⟩,
⟨1488,0x1b23d3769b747f9d007c83c81c20da06c03041600910438180090040,29,0x1e31e7060b47e904d734603ee4be80dfe1f8e687867019f92edc3dc806f8bd600845c38b57000f34563e881088e7f2d964cd0d030c0a⟩,
⟨2643,0xce803e41e40e807003681b00c906082c013209104381fc0fa040,22,0x5f40ae920b85a7cb2b0a6a327c4284ca919ed203e41c48b8930a20dc41bcb57144f2d964cd060510a5⟩,
⟨5078,0x6b235379d012586402980fe07c83d01d00e006d03601ae0c9058028012208703f81f40e2055,19,0x42ec9db0c8733d035d40f60d842ce244ecb3a0d662cac43fc80f800f2d96429488011e1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨5078,0x6a6f3a024b0a603f81f20f407903a01c00da06c035c1920b0050024410e07f03e81c40c0055,13,0x16561d5e59c484719ea329a65289eb0eff214a5e5488011e1⟩,
⟨6714,0xd3708c41fc0fc07b03c01c80e006d03601ae0ce06483041780b8054029012208703f81f4080028,26,0xbbd99d225064a50a2813b6113852f056e95f82cac29a85f410ff203e6648cae994d289e11a828796cb2668228060511e1⟩,
⟨6714,0xd91e9b41f20f206d03601820a80438180080028,49,0x109b21346680ccc1a3a30b260b4a9416e327ac08ac1098a53204a4078b8a9714179e4400bb710a519c068787310eff0ba0685099a16cb1cfe11a845088a02d5c003cc4018da346868aca278c0a343a6864287803b00ac3e88108802d⟩,
⟨1488,0xd91e9bb4db9d007c83c81c20da06c03041220870300120080029,23,0x51846185e40ba06830c531a343456037cb8713322d5c3dc84300fc7343c3380bb700421f440844605000f⟩,
⟨1239,0xd91e9bb3a20f907a03c81c20da06c035c1820ba05802601220670300100052005,23,0x178003c8bed17d40bf8cc90a6509ae59c8c531a34345630280bd8f72008467a85f593322d5c5c38d0a1a12⟩,
⟨408,0x1b23d376744496098038816c052005,6,0x45d81980d3419bca279a10⟩,
⟨1239,0xda86c8f4dd9d107c83d01e40e106d03601ae0c105802601220600240100052005,22,0x4118837118e277853284d72ce43d30c1896a5314c68d0d158c0a1ee45db802119ea17d64cc8b57170e⟩,
⟨1239,0x6c8f4dda6d07c83c81c20da06c03041220870300120080029,32,0x102807bc80f0f3830b460b426b97d01bfc39a80cc05d0346021807dc8fc7343c3380bb70f7201be0108b8713322d5c68d0d158c0a1f4408440bd800f⟩,
⟨1488,0x3647a9bce803e41e40e006d03601920c105802801220870340180080024,28,0x102807bc79c182d27ac08ac1098e6214a639fc007988031b468d06050fa2042268c07dc8ea7343a4078b8a10252e2a2fb8bb71a2b⟩,
⟨2481,0xd91e9bb3a224b07c83c81b40d80648304140099048821c0fe07d03901c40d0029,13,0xa7a14d422ec80f94d4136241b883796ae10c0003c852976e⟩,
⟨2643,0x37afa6ece881d00e206701b80a4048014,5,0x8bb0a6e200046398a6⟩,
⟨5078,0x133092c1e40e806d03601920c605d02c014009104381fc0fa060,7,0x6534847101f1d5e4294bca9100⟩,
⟨2643,0x3647a6ece882000fa07403901c40dc06801b80a4048014,10,0x7a009b01e5222ec5298537118e644cd1a1a2b⟩,
⟨1488,0x1b23d4de9b81f20f207003681b00c906082801220870300120080029,40,0x13bc26549eb0d5f14d4294c8f08e19022a08ac1098e62033026c42e80dbd204a4078b8a9714205236acbca8bee22006200c899a34345605ec77f890310c03a9cd0e8fa204223028007976e⟩,
⟨86,0x6c8f4da0f907903681b00c1054021c0c0040,28,0x11762dac1b59322264e4cd02e207f90ba033804819a1e1d4e3bfc26b9a3a00ac00ec047800f346868ac6051a1d34323e88108802d⟩,
⟨1239,0x1a6fcdd092c2c00bb0388184092005,10,0x3d04240bbe1f9c047866f1e3c395c6978f08⟩,
⟨1488,0x6eaf4de10007c83dc1cc0da06082c01500a0048821c0e206102d0138092040,36,0x1b326634aa3153d17d2095cb7013db2fac59d080f03562fa068dc1470e6a0024023cd0f0cbd03e4395c6978f0818146334d1a0d1e19dc003ccb90beb2d5c42f86d61a1b⟩,
⟨1488,0xd91e9bc2000f906d03601820b005402801220870388184092040,41,0x165617c8352881280641e0c3c1c03d05eb0b9e17406d70cab1e9860c4b5299ea17d62f3cb57066f289e3c781030fc3346068700f90e571a5e3c20c668d1e19dc135c7900c0a31f868d0d15800f⟩,
⟨1488,0x6c8f4de0f906d03601820a8050024410e0710308124080028,22,0xd1b901e0d485c5081485d01122135c1c88e5719dc34bc047800f31f868d0d15866f1e103c8078f0c0a⟩,
⟨2481,0x1babd64e7401f20e806d03601820980488184080005,23,0x1e347450725204a407835b17152e2840a40930644179e37f82f216cb1cfe1facd0618fc3468513c78f0c0a⟩,
⟨2643,0x24b08003e41d00da06c03041760a0,3,0x5388b4c16ae⟩,
⟨5078,0x1babd64892c1f20e806d03601820bb05002600c2005,24,0xe4a1ad43c681621d14409480f17152e2840a45298dfe0c8839e82ef87e70d581ab8c7e1a340cde513c7900f1e⟩,
⟨6714,0x6c8f4dfa00ce883f01920c105802a014009104382000fe07103701a00a0028,22,0x9ae10b02a344a5caee0f381ace21787a00d84126a3de86e509a7322668d0d0d8fc33460687080f1a2b⟩,
⟨6715,0x6eaf4df9d108083e41e00ce06082a00e205e02800e8060028,19,0x257853508561abe25084ca89ab1306644cd1a10292f2a4078b8a0dbd1b58686c8129715⟩,
⟨1488,0x3647a6f07c83c81b40d806082a01400910438184080028,96,0x24965ca0ccd9993276c44ec1fe05700038288c69903403230633cc308f47318a6308c630f3104a43d487ea0420083e2e742c70728086e255841f85aa10ac1b78499881f165a28585bf09e7347668e88f08c9c022a3868be80dfe1cd4173cd0b0607169e372434e06901d1436f46dc8db2204a40786d617152e2840a48800bcf11224f584d8976e214a33842e80ff80024003cc5998e031f864d0d1a1a2b0cde513c2878f081f4408447900f1e181438f8d0f1a1b⟩,
⟨6241,0x69bc0e206102d012403200a,2,0x1b88cee⟩,
⟨6714,0x10007c83a01b40d806082c0122040,6,0xb031698179e5ab8a278c0a⟩,
⟨6715,0xd91e9bc1f20f206d03601820a10488184080005,34,0x392845e0f1a05887451025203c5c54b8a102934745db867098610c8837f873d1322264e176899807f9011e63f0d1a1a2b0a1e3e881088f201e3c3028d0f1a1b⟩,
⟨6716,0xd37e6e84960710308124052005,9,0x60f0b9e06781c18e5719dc34bc0478f08⟩,
⟨6717,0x69bc1f80e806c03241820ba058824411008003f81c40d0061,8,0x33403760add89a926964d204ff1a1b⟩,
⟨1488,0xd91e9bc1f20f206d03601820a8048821c0c2040,37,0x109926b843986b38d841b9436f46d90dac220068f4812901e2e2a5c508148bcf27ac5db88528ce1347823f82e81a3b343c686c0079913346868aca278c0a1e103e881088f20⟩,
⟨5078,0x6eaf537a6ed1fe6882000f906d03601820ba05b82c014009104381c40c205a02a0124080020,46,0x52a902521543c1c8fe8787217c653065c9795332235205f50fbd078035988c480a70658019009f19841ee42fac5e796ae00246334c7e144f1e3c30286770a6a026e37f82d402b300f418dc088800f0bc83c20c401a34⟩,
⟨5078,0x6c8f537a6e07c83681b00c1054024410e0710308124080028,37,0x6b60e4a1bac812901e0f0e1e14b8a971420524f5843400870c6e04dc2f21a1426685b2c73f87eb341811a845088a0011e003cc4018cd31f868d0d15850f1e103c786050cee⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨6715,0x67402300980308124052005,8,0x9018dc30785e40fd6683019c808f⟩,
⟨6717,0x6b240c205a0280124052005,4,0x34a07a86818dfe⟩,
⟨6718,0xd91e9bb3a210007e83e41e40da06c03041740b005002000fe0710340140080029,31,0x26947a988bb1e521a7c7de8ffe2db6609c7a399f533dc606ccc7198d30622fa8b8416e0322668d0d15866f18146850d090bee33d42facb571026⟩,
⟨6719,0x6c8f58e0fc07803800fe06102480c005200a,16,0x1a903ef46d70a6a1332269c4cf037b314c68d0d158cee11be40987838fa2⟩,
⟨6718,0x6c8f58fa6e08003e41e40f006d03601820ba05802800fe0610248100052005,31,0xe04794832c0a7e18dc30781110b842d4445d9a3f04084078d1f0f07314c63347900f1e181433b80bd88df0672023cd1d8f081f446200d1a1a2b⟩,
⟨3044,0x1b2308003fc1fa0f907903681b00c105d02c0140040,21,0x137e27565b54a9317b5303667d4b2297db306266385f2170829b65b80c2d0c0a17dc67a85f596ae⟩,
⟨6719,0x1bd7d63e9bb3a20f004001f40e205002480e8052005,14,0x11a0942108621444d209a503080dec45d8012011e6298c8988df⟩,
⟨6720,0x6c8f58fa6ecdd092c1e007d0308124052005,25,0x3811e520cb029f86370c1e04442e10b51347e081078318a6319a33b80bd88df0672023cd1d8f081f446200d1a1a2b⟩,
⟨3044,0xd91eb1f4dc0f907903c01b40d806082c01400610248100052005,31,0x40945f21a3e28d45b6cc13981b306267d4b84198e33d42fa85f58bee2d5c513cd0a1a1234763c207d1188034685c50b70101e34803c806051a2b⟩,
⟨3044,0x6c8f4da0f907903681b00c1054021c092040,21,0x637026017103fc8be428224f580079880314c68d0d158c0a343a68647840fa20422174002b002d⟩,
⟨5078,0x3647a6ed3684001f20f206d03601820b005402800c204802000a0032005,28,0x1e700858c16901e2d4a5c20d1816741f7221a0be80dfe1f8e0548d0f064219c067a8bb70beb17dc5ab8d1a1a2b1cfe68184500c0a⟩,
⟨6718,0x1bd7d36e7404960c804001fc0fa0610240080032005,12,0xe4a1ad83c681261d1437f8d0f064219c063f078f0e7f⟩,
⟨2481,0x6c8f4da0f907903681b00c1054021c080028,42,0x84d194d26b843fc6b30d7c0f1436e46d90dab220026c4bb710a5347c409480f17152e2840a49eb05e426681facd06046a1140003cc7e1a34345668642878f081f44084478f0c0a0ba001580168be4⟩,
⟨5078,0x10007c83a01b40d80608280122040,4,0x14a62f3ca278c0a⟩,
⟨2144,0xd91e9bb4da0f907903681b00c105882801220870308120080029,33,0x5f90bbe1f9cadd935521344d706b30d812e2840a49eb176e214a3380d0f0fc71f7a385c430134b2690003cc4018a6346868ac6051a191e103e881088f20⟩,
⟨6721,0x1a6dce8092c2300c804c0184052005,6,0x32101300bc839fc3f59a0c⟩,
⟨6722,0xd64e9bb3a212807c83dc1d20d703880c0052024,5,0x80014ca3d28b3a1831⟩,
⟨6723,0x1b50d9187e02000f907b03601820710340154048005,10,0x40a01ef1e7060b480f16a52e105ab8d1a1a2b⟩,
⟨6722,0x1b23d3769b42000f907903681b00c105802800e20610240100052005,37,0xf070d2e3d4c45d902514ca3d28d2117db2ce860c4d2197d01bfc39a80cc1a4134603ee47e39a1e19c067a8bb70f7217d62fb8b571880314c64d0d1a1a2b0cde3028784017b⟩,
⟨6721,0xd91e9b73a024b08083e41e40d806082c014009104381c40c2029,38,0x2c48a6a0d6c357c3758d7c0f1436e46d90dab2f2a0ac88800644066e183c088976e02601790d208e7f0fd66830047800f310063f0d1a1a191e103c78814901e2e284094b8a9a2b⟩,
⟨6723,0xd91e9bb4db9d108083e41e40f007483040c205a02400a4036005,28,0x11a231c5350d5f1ae236b84d3899e11761a6c70c8dfe1d143f1cd0f0ce02edc3dc8047992d34683e88814901e2e284094b8a9a2b⟩,
⟨6724,0x1b23d64e9bb3a210107c83c018206102d00a4036005,25,0x8d118e29a86af8d711b5c269c4cf08bb0d3638646ff0e8a11fe3f1c047992d34683e88814901e2e284094b8a9a2b⟩,
⟨2144,0x6c8f4dda6d07c83c81b40d806082801220870308120080029,33,0xfbd1d2c240c4d6099e11761a706de8db91b6436ac8800ce0343c6910d21819834824094b8a9029348421800079934346868ac3378c0a34323c207d10211⟩,
⟨86,0x3647a6d07c83c81b40d806082a010e040,27,0x68e8b8a176e0bf2190831e819802604cd02e213300ff221804d88be40ba03c2002b0fa20422003cc4018a6346868ac605002d⟩,
⟨2144,0x6a7444a21d07f03c01d20de06d031816e096048822010e04e,10,0xaf991ae2a96366412b90be1b58004800799d7⟩,
⟨2481,0x1bd70fe03f41f20e006081fc0e206803081600a004f,10,0xb858f7a1d2637286e48dbd1b7263f0c898f07⟩,
⟨2144,0xdebea7444a21d0fe03f41f20e907003781b40c606082a012c091044021c0fe07103401840b0050,14,0xaa3153d2a96366412b90be10c036b04d890260024003c7d91972⟩,
⟨3044,0x1a9dce8892c43a19007f83f41bc0da06883181820ba054028012c091044021c09c028,14,0x949166411345958b01177e1b3247a89b190be1b5836b8a278891⟩,
⟨3044,0x1babd37e7442000f907483681b20c105402801220870388168080028,62,0x6aa92991d263de86b381f52e3e07981058e161e8e3cc46558be4204a2180ca619f5334e66848299991331c66345f496e027b25f4470d0356203c5f400f40dfe052068dc735008f289e3c7865e81f219dc633468f0e60332a2facb57089109ae3384bb01a1e343622787550ff8181463f0d1a000f⟩,
⟨6721,0x3647a6fcdd04001b40d906403041700b0050026012208703881840b6040,52,0x257e52f0b2b0e7a27b25f4485f0d6a293e51e06d60dae32c85b3c655998d1e703cc4b7014db03d64078812806400e20ca8cfc8f061e0e01e83d405eb0b9e1a44c7e066f289e6878d0d9a3034383c7860501f219dc6334d1a1a2b1a3c3384730000f⟩,
⟨1239,0x6c8f4de10007c83681b20c1054028013009104381c4080028,25,0x1fb17c839a8d2099ea17d65ab8730089109ae2278c7e1a3434560e446770eaa1ff03384bb01a1e34363028047800f⟩,
⟨3044,0xdd5e9bc2020f907003040c20580280124036005,7,0x68dc80f06a42e2840a4c7e1a34⟩,
⟨1060,0x1b23d3783e41b40d906082a013009104381c4080028,23,0x1e821205da0ff2135c5f20cee19c25d8078f1a1e1d54686c7fc008f001e63f0d1a1a2b0cde3028730089e⟩,
⟨1239,0x4600f907903841b40d9,3,0x5ee0be917c4⟩,
⟨3044,0x3647a9bd3768ff3a010007c83c81b40d906082c01220870388180092040,31,0x652ccc810b217d44a54a4b0d660d9633a46f28122010e084c26b8bd62d5c023c00798cd346868ac3378e7f266830282f21a0c28683ec8d0e8773⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨345,0xd91e9bb4dba3fce803e41e40da06c830416009104381c40c0040,30,0x30b02bb14d41ad80ac8122204a407810997152e285f905f2007a0ee46200d1a1a2b0cde398073f8c0a02221790d0614341f646874d0c800f⟩,
⟨3044,0x1b23d4de9bb47f9d00db04001f20e906c830416e0b0048821c0c20540280124080036010005c028008,36,0x2b8828b495a105d26c642f8ca61795332266386a40bea1f7a35981e0118900c8029c03397e61ee45ab8009000f319a63f0d1a1a2b1cc0683099a0f1e14d437f873f8c0a⟩,
⟨3044,0x1b23d3684001f20f206d03041500870388124080028,60,0x1bd43ef4c3a8e84048617fc3c38f07204a59fcb5597ca1c6c5ed42490be4330867b45f58bd62d5c0048c7e066f1cfe4cd078f0c0a1a5e021c67718cd011e0acc03d01111cc029a843401370fd60564235050f34282284c401a3434561790d0608a0001e1090a1a0fb2343a686402b002d⟩,
⟨3044,0xd91e9b41f20f206d03041500870388124080028,35,0x1ad83758725204a40782ff87872e2a5c508148be419dc34bcc7e1a34345639802f21a0c1e3c30283f5815908d4143cd0a08a111401090a1a0fb2343a686402b002d⟩,
⟨4489,0x1babd3769b42000f907903681b20c1054024410e0710308120080028,58,0x74992730f1a4a503928f07274c57108128a5114a82954875194c32be6644cc7198d17d4525836586b627b25f4c09308682fa037f80e59a1e19c06610baf8beb17ac5ab800798fc34683980d0a08a108d4143c73f96cb266868182f21a0c1e3c30283f594341f646874d0c88a0⟩,
⟨1060,0x6c8f4da0f907903681820a804381c4080028,40,0x1af835983c710ff20be6534baf9760214a68f8812901e2e2a5c50814918917c81fac0ac85e42668683023508a008486850450800f31f868d0d158c0a0a1e00b473014341f646874d0c8056⟩,
⟨345,0x6c8f4db9d007c83c81b40d9060824410e0710300124080029,17,0x145118617900ac9a0c282250d07d91a1d34323aa87fc0c0a314c68d0d15800f⟩,
⟨3044,0x3647ac7ce884001f20f206d03641820a0048821c0e20600248100074029,34,0x20110b2003837940f5005b0426653026b999117ca2cfc2ad031105ec22eca278e6002f6684046f9411314c68d0d158339011e0660a1a0fb21d543fe0605000f⟩,
⟨4489,0xd91eb1c2000f907903681b20c105801c40c004902000ec052005,28,0xb633c826b859a0f500bb009801170c1e170834f96ae31006298d1a1a2b0cde302873014341f6405ecd080eaa1ff0237c19c808f⟩,
⟨3044,0xd91eb1f3a210007c83c81b40d9060824410e0710300124080029,15,0x17100a28be411764624a0894341f643aa87fc0c0a314c68d0d15800f⟩,
⟨345,0x3647a6d07c83c81b40d9060824410e0710300124080029,29,0x19d14d43ca46798204204a407802d8ea72e2a5c50bf20be402b20ce4047800f314c68d0d158c0a1cc050d07d91a1d343268407550ff8⟩,
⟨345,0x1b23d3683e41e40da06c83041220870388180080029,15,0x66073f877202b23aa87fc000f310068d0d158c0a28683ec8d0e9a19⟩,
⟨2481,0x3647ac7d3767443f81b60c803f41f20e006683041600a0048821c0e206102c0124074029,32,0x214c29548fe9025217c26c4bca8dae1a903ef4794884e10a829a8188818406f622ecc530fb203e401900f5832919dc0ce404788df319a68d0d15800f⟩,
⟨3044,0x37af9ba12582600b4056024811c08a03b014809002800a,7,0x32801c0851d0c1e1708c53066f⟩,
⟨2481,0x3647a9b07c8368182098048821c0e206102c0124080029,45,0x9b132986610cfc999117d62f9459f85c40622051445d8be41acc5c50d1e8114203c0660032032903e4019cd201a3b0672504446f9a3c19dc5ab80479880314c6334d1a1a2b289e68747d9017b001e3c8078f0c0a⟩,
⟨3044,0x67402300980308160052005,4,0x26017903f59a0c⟩,
⟨4489,0x1a6f07c83681b2048,4,0x2ec068786709a1b⟩,
⟨6718,0x19ba12584601760980308160052005,3,0x4c02ef87e7⟩,
⟨6720,0x6f5f53ba6ece8888436c0fd07b03041700b004d825812206803081600aa03a01800a4010005,18,0xaf1127f252e54785a58d6714a429501048854166e0c1c17b0311061462980bd96e0⟩,
⟨2083,0xd64e9bb3a2128078032013006801d00dc060029,6,0x48d8833115820dc41188c7⟩,
⟨2144,0xdd5ea774dc10007e83e41ec0de06d035c18c0c10540280130096048821c0e206803081600aa05002000d8052018,38,0x2ef10f121d459905e1902510c00d58d20194c33ea6590cc8998e331a2fa8b4796e030b4513c78f1a1434246610cf50beb2d5c4d3cd1f08bb0b8430287900a6517c86200d1a000f⟩,
⟨2144,0xdd5eb274da10007c83681b20c1054028012208703881840b40500240100052018,38,0x183885101003cc84d2854b042c3c1880f086010464f64be997412fa2045467017d01bfc23fcbb018a6322639a845d85c218143c808c48be428683ec8d0e9a191cc06200d1a000f⟩,
⟨6720,0x44a0f907903681b20c9,3,0x5ed4bae175a⟩,
⟨2144,0x6eaf4da10007c83681b20c806082a014009104381c40c205a0240100052018,43,0x2d2c95a0a2d3298414ccc890be167e36b06b38a651b6435c46f2882310c022ec2e118a6289e66105f596ae269e68f87900c0a23122f90a1a0fb2343a686473018803468003c47f97d32fa068786700e6a⟩,
⟨2144,0xd91e9b42000f907903681820a8050021c0e2040,69,0xffe2dba2f0cb70182705fc5a3c80f0f381e643f480bc81bf33f267cc28e86960d3e2d4442a07a811760bb00980086066e183c4301a3027b204547dc97d01bfc23fc7e39a1e19c06900cf5198417d65ab804798a60cde05ec7350198269e68f87900c0a231226c45f20159084850d07d91a1d3432398002b1880346868ac007802d⟩,
⟨6721,0xd37046014209102c0100052005,3,0x4c02e207f9⟩,
⟨345,0x3647a6d07c83c81b40c1054021c0e2040,43,0x35b46dc8d661b564398880994d2ebe3380d0f1025203c6910b8a971420522180d20934f347c06608c48be413623c787900159084850d07d9000f310063f0d1a1a2b0cde513c6051a1d343200b47300056⟩,
⟨1060,0x6c8f4db9d007c83c81b40c1054021c0c0040,40,0x924188830b02bb0d6c048811582131cc401e808884d717d61dc82f20bd6266839fcd0616ae001e6200d1a1a2b0cde3028730171130744d507cf0159345200b47550ff81d940158d0e9a19⟩,
⟨1906,0x358e24b0fc04602000fd07c83c81d00da06082e81600a004c01800b4005,7,0x398811594dc2d1e5b80c2d16ae⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨2144,0x44a0f907903841b40d9,3,0x5ed4be917c4⟩,
⟨6722,0xdd5eb1f37424b0fc04001f20f207403801b40d006082c0140098048821c0c00580248090030008,26,0x2d910ae1d260fcc20113ac2dc607d400e168f1c3207a808a822b0426398880f07720bbe173cb57000f310068d03379a0d⟩,
⟨1906,0x3647ac712587e02000f907903a01c00da06082e81600a004c01b00c005a02480a4032005,16,0x1e5208041c0901e02ae1dc8109808f31006298c669a3434562384753860f⟩,
⟨91,0x3647a6d07c83c81b40c1054021c0c0040,73,0xffe2bf658140218951312e246c5a7045a0d341aa837507721ef45894b1319f333c216683ce07a8008c0bb00980143022e183c088814634843794470805b1d4e218019c8ce0348067a85f59a4102f62280d090424343c1dcc7650eaa1ff05ab8047800f31006298d1a1a2b0cde513c605050f1cc03e6002b171130744d507cf015934526874d0c802d⟩,
⟨1060,0x35920fd07c83c81e20e806d03641820ba05802a0140040,20,0x26fe5914a8a13aa2e165970cc717b528f02fa45f9168f2dc06168a278c0a33d42facb8896ae⟩,
⟨1906,0x3647a6f07e03e41e20e806d03641ae0c105d0280122087030816c080019,43,0x17ac7868de5204a42c8c0004021ffa0070ca619fa33dc07ac0c09991331a3ce05f4982d2dc65a3cbe898fc34683c78d0f1a1b34606870cf50beb2e225ab89aa06aa0cde3028088807a2312003c80f1a2b⟩,
⟨6721,0x3647a9d07c83dc1e40f106d030412207d030816c0b00500248100032005,33,0xd672f2007a4b1283281ff43d28c0d9656306a59fccf090250f503c343c205eb2d5c6334c7e1a3434565c44c1d13541e3c687835386a80d5419bc605007a⟩,
⟨1060,0x6c8f4df9ba07c83c81e20da06c83041500a0048821c0c2040,41,0xbe52cac58686a40dac1b5c33a06750ddd34825aacbe517b50ee4407821206b50b9e1aa8375068a1bfc0a8ccf50beb2d5c003cd15866f289e3980b88983a26a83c786050d2f231250dcd0f1a1b⟩,
⟨1906,0x6c8f4df9ba07c83c81e20da06c83041500910438184080028,31,0x5b805db101e166e37f8d1b8e6a0582219c5350e7a00f4044409b9322264e176899a07f9084868788c49a1b001e6200d1a1a2b18143980c1d1354⟩,
⟨1535,0x6c8f4da0f907903681820a80438124080028,58,0x6be05ff2bf63c34677947f203c2fc0812981b2cfe59f0b5597c32f945ed4249086814d404dc0fd800f310063f0d1a1a2b289e3980c1d0f1e2d9668185f5933418144d50cf099ed33e65d7c3f585e4286a2f58b571711341822803b9005b1f303e780ac9a29343a686402b002d⟩,
⟨1170,0x3647a6d07c83c81b40c1054021c080028,30,0x24908682fa0072cd0f0ce00bfe5d7ca1a8beb17ac681899a08a00ee45ab80078c0a1f300158b88983a26a83e780ac9a29343a6864016805b⟩,
⟨1535,0x19ba12584601820a10488160052005,3,0x4c02ed07f9⟩,
⟨1906,0x44a0f907903681b2099,3,0x5ed4a17142c⟩,
⟨2998,0x69bb47e0fd07c83c81e20e806d03641820ba05802a0140040,18,0xb22937f2cb85450b8013aa2f866638bda8bea17e45a3cb70185a33d42facb8896ae⟩,
⟨6721,0x7c032010007883a01a00b00568280122087,3,0x4a9c8591625⟩,
⟨6722,0x3647ac8d4de9bb47f9a407e03e41e40f106d03641ae0c105d02801220870248100052018,48,0x252849f42d911b0009e59586b3136c26ca69047fe8fbd1e5206a0adb19df329867b88e98f5933206644cc7198d30362fa8c1695282dc63f48b4797d32e8268d0d158c0a1cc060e80bd99ea0ee42facb8896ae26a80ce4047800f⟩,
⟨6723,0x69bb47e1c008003041700b00500260080018,4,0xbc02fb45f50c0a⟩,
⟨6724,0x133092c3f41f008003f01ee0f107603a0160091,6,0xa3f984626d858b0b12944f⟩,
⟨6725,0x34dd9d1cdd092c44a22110e87c032010007e03dc1e80f107403041740b805b02a014009804a024410e018,19,0x594c88390a92154177882e05e02bdc52589bf951434885914b2b135433c86590cf7193d⟩,
⟨5627,0x6c8f591a9b133092c3f41f00c804001f80fa07b83c81e20e807282c014009104381fc0c2049,16,0x7c010086be01e921645e407bd15fb26d833bcd22000f31b468d080f1a2b⟩,
⟨6726,0x6b235361f00b004001e20ec074038016009103f81f40c2058,8,0x1ada36e46b30dab26ca5874b128f0d⟩,
⟨6722,0x6c8f4da0f907903681820a80438124080018,70,0x6be0d661d065e407bd1a461f7a3ca40ce8a6a2bf63c347a3947f204a59ecb3f9a4533be6530cf7199033226638cc69a432d564ea8be517b5348437f82e798a631f8513cd068f1e33d440785db1a1434242f90d1f077208480a8cc1d0beb0bfe12487cc0c0a310068d09aa002d2e223e780ac9a29343a686402d8e6000ac68ac00796ae⟩,
⟨6725,0x3647ac9d3767f44961fa0f804001f80f107403681740b004881840b005402480a4032005,30,0xb0097952c4c35209b609510b342d387fe814305d8019034d06aa11c237f87e398a6319a19bca278f1e02f60ce4047860f022e6200d1a1a2b⟩,
⟨6727,0xd3767473741c008003041700b0050010003c01c,9,0x6fe0d9652e4af7149617da2fa8d0a1a12⟩,
⟨6724,0x364626612588944421fa0f804001f80f907a03c81e20da06c82e01640b005402440cc04901c00a4028005,19,0x80479488e10a7e2e3c9bf93aa2a283de8bda9a442d1e5aacd1a183a02f667a880f1a2b⟩,
⟨6724,0xd91e9bb3a224b118089444221d0c804001f80f907903c41b40d905d02e016c0b0054028012208702480e0052014,27,0x3fe87de9a411e5256d80d411d323ca5ee0c0d97e82f9460b47e91a44033a2994b229656001e6298d1a1a2b1cc060e8cf099f3⟩,
⟨5627,0x3647ac8d4d892c44a22110e87e83e019007e03e41e80f207883681b20c105b82a01400910438184092021,29,0x137f0ff42b9cae20a6a2bca5450afd9a46275451fc81297b52cf659f8b4796ab2d5c63f0d1a144f1cc05c44c1d13541e3c67a880f1a2b⟩,
⟨5627,0x3647a6d07c83c81b40c1054021c092040,71,0x5ebcd231a412a6c4094adb11b02262474c8f297b830365fa0be5182d2c9c57ecd22194c33226638cc69a47348a67cccf085f00f5016a015d8130022e183c0889a4205460ce404798fc1e3c661080f0bb6342868485f21a3e0ee42facb8896ae0848016c2ff84921f30398060518803468003c9aa002d30743e780ac9a29343a686402b1a2b⟩,
⟨6722,0x36a1b23d6487e02000f9074036817007d03081680b0005,9,0x182d1e705a3c10b17d01bfc39a8d1a1a2b⟩,
⟨6724,0x34dd9d1133092c46021d0f806402000f207883a01740b0050024410e07a,8,0x2f2a580480015bc2c146904b130ffa⟩,
⟨6725,0x1babd6488743f010007c83d01e40f107402e016e07d03d01840bc03e,9,0xb9b1e1a3d28812967c2cfc5aacc9a1a34⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨86,0x1b23d3683e41e40da06082a010e040,77,0xf0d1d06409479e11311e70606cc16964e348a0bb02d1059a2cac6910cef994c0b506648cc81991331a045c19b860f348e173c35506a80dd41a28d211a301f723a287e39a1e19c057ec80f0bb634286848d1f0be40ee46900cf5198408482fac2ff817b0924016c9aa183a2e223e607cf01591cc00158b57008f001e68a4c4018a6346868ac337944f18146874d0c802d⟩,
⟨91,0x21d06082e8162091,3,0x56d89a59348⟩,
⟨345,0xd91e9bc1f20f206d83601820a00488180080005,37,0x15b62bfa57705f694d800b660c4b52820619c267a8cf119921f045db8ce419c633962ee8778170e3460687877e9a1c1f86686c7fc16ae2fa85330358066f28f451eca278c0a⟩,
⟨1170,0x1a6ece8889425010006c02e01600a004f02701220870340100060029,23,0x20cc3fe891b118e251453291f2226c42fc5f5121b27fa428c2ef014634286848d080b6b181405ec0079954⟩,
⟨2998,0x1b23d3769b73a222508003e81f20f207803601700b005002781380910438180080029,27,0x493c85291e219c04dacc0d9656343c3a9cb4e167911c623fc4818f72092422ec7d118a6346868acd0e9a1916d63028cce99ea⟩,
⟨2998,0xd91e9bb4db9d111284001f40f907903601700b005002781380910438180080029,19,0x677cb13199030664db05f5181b2cac5b8cb4e16792fbc5a80c1d0bb633d43028d0a1a12⟩,
⟨2998,0x3647a6d08003e41e40db06c03041400910438180080029,40,0x2c4c4db0c1d031506ac47c4aff90bc1d4e2994b2b15ee2bb83b4c5f68b3f17d46778ce4198f327c65285db16ae343a6864a3f1a1434242daca6614a7269e056400786b0289e19bcbfb8c0a⟩,
⟨3002,0x6a734da24b07d03e41e40d80580280132097048821c0e2051,10,0x6700cf524a059588ff9136227842fc6f290a3⟩,
⟨345,0x6c8f4da0f907903601820a8050021c0c0040,56,0x133435984b5129712a256d882d10b232966554ca9121b1774428c6f285de134e0218d0f08fa117640947538eff1f445c54b8717142e2240a45db0b4e269e2dac4501a1002b2023c00798a6322668d0d159a1d343200b4a6614a70d6019bca3f144f34245fdc02b0c0a⟩,
⟨2998,0x337424b06d8304162091,11,0x1788307134f11224d5098c89fe2fee1ac0a27866f⟩,
⟨3002,0xda86c8c3f010007c83a01b00c103081600aa005,8,0x42c3ce080f169c2e0e5ab8d1a1a2b⟩,
⟨5627,0x3647a6f12584001f20f206d83601820a0048821c0e2061,25,0x14d821f86648ca0994d33d067b45dd176e19c21910c3085e21e105ab8047800f176c3c80d181a1c1bfc6878d0d8e7d⟩,
⟨5627,0x3647ac7d37892c2000f9079036c1b00c1050024410e061,29,0x169d33d8589882d910326be42946709a37203c5b887c10f9e2bf63fe0b57000f345268d0d158e7d28fc51e8a278bb61e403f0cd0f1a1b⟩,
⟨5627,0x1b23d63e9bc4960f9079036c1b00c1050024410e061,31,0x36c86cb87850c8833843f485e21d1468dc784101e1f005c5081495fb343c3f0cd0d8ff8001e68a4c7e1a34345639f4a3d9476289e3c785db0f20⟩,
⟨6722,0xd91e9b849610007c836c1b00c10388184052005,29,0x19ea33ec5c1ca358b8f0bf23dc829f8e17028c021830781160fd2178878408bb011e6200c531a343456513cbfb94a7341a2dbc790017b⟩,
⟨6724,0x3647a6e12584001f20f2078836c1b00c10500264122087,7,0x486489b16562418428cb57183a⟩,
⟨6724,0x3647a6d08003e41e40db06c03041400910438184080029,29,0x1656167e483099690a50c8404c03f485e2348860e87cf1a422d5c003cd149880346868aca278e7d2fee2dbc5db0f202bf66874d0c8c0a⟩,
⟨345,0x3647a6d07c83c81b00c1054028010e040,28,0x1c2e17e404307e90bc43c2045d8fa22e285c44d2208a02bf62dbc7900159011e003cc4018a6346868acd0e9a19005a5fdc02b0c0a⟩,
⟨5627,0x1b23d3767440e407101d00a4032005,6,0x4308bb011e6298d1a1a2b⟩,
⟨6724,0x6c8c44a10007c83c81e20d806482e0122088,8,0x30365d18b4e17de241e67a8cce976e⟩,
⟨6725,0x3647ac8d4d892c2000fa07c83c81e20d806483041740a1048821c02e00d,23,0x1624535045e2efa0288bca8d66217c68d88f699de32946910b57000f0a1e4cc02ed180c26644294201135f⟩,
⟨5627,0x3647a6dce8892c1f40f907903601820ba05402841220870300168074014,33,0xf80348a3e78afd801c19c0327031982b21bcc0cdc307812f0bfe05ecd0f08a01d4e3bfc77e8ff8011e003cd149880346868acd0e9a190ff21768c061332⟩,
⟨2889,0xd91e9bf48210007d03e41e40e006e03601820ba048821c0e206102d00e8040019,25,0x5fe203c37605a4970c333c67d4cf599e917745db88528ce130c2023c00798fc346868acd181a1c1bfc1910d0f1a1b⟩,
⟨2889,0x6c8f58fa6fd2084001f40f907903801b80d806b03501820ba048821c0c205a01d0080032014,25,0x11de194c66789af851933d6087c80f0bba2dc43e087cf0b491ff0003cd149a3434563f0cd181a1c1bfc1910d0f1a1b⟩,
⟨2889,0x3647ac7d37e7441f40f907903701b00d606a03041740a8050824410e06102d00e8032014,27,0x1c9422f078d02c4384c812901e2e2a5c508148b49342a227c09806441bfc6878d0d800f310063f0d1a1a2b0a1e1fe4c061332⟩,
⟨6722,0xd91ea6f4dc24b08003e41e40db06c03241820a1048821c0c2029,47,0x67b0b3c999f14ca47782c48ca608bc00701dc901e348a4d7cb710f9e348468a4c469a1d0a1e5fdc358066f28fc51e8a27817b0c8817fc73e82b20c1e0cdc04785da0ff26200d1a1a2b022c6834c0613322626003ca53976e⟩,
⟨345,0x1b23d3683e41e40d806082a010e040,40,0xbf23e88b8a17113484190831e85ff11402d24afd81160bb42dbcd06980c26644c4c3fc8159001e6200c531a3434566874d0c802d2f8c39f4bea17f7294e1ac0337947e28f40158a278c0a⟩,
⟨2889,0x37afa6fcdd092c1b60980388160092005,19,0x185815d8a6a0cea33d4091007a06e2178804798800cde51f8a2781151bfc6878d0d8e7d⟩,
⟨421,0x37afa6f12584001b60a8050026012208703881800b0049,28,0x335e67246cf10be1dde32f46d60de5064a0c9c0d28339113c2d2468f008f319a51e8a3d9476289e3bf40f5000f1bfc6878d0d8e7d⟩,
⟨421,0x6c8f4dfa6d07c83c81820a8050021c0c0040,27,0x4da85dd93541f043e780d28ce12ec250e0b870efd1ff05ab8d149a3434566874d0c802d28f451ec02b144f181439800ac8fc3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨5627,0x8003f41f20db06082c0140040,8,0x332467e45f4946b2dc05ab8a278c0a⟩,
⟨6722,0x1bd7d37892c1f20db06c82c014009104381f40e2061,21,0x5fe1e0c36c86cb8ce10bc41fa45a48fb1001e63f0a3d9476289e39806ff1a1e343639f47900f1e⟩,
⟨6725,0x1b23d63e9bc2000f906d83641820a0048821c0c2040,30,0xb0a105b1ace42947cf0f380412087cd2102161c324078afd96ae001e68a4d1a1a2b2f8c5f507301a30343837f8d0f1a1b1cfa2ed87900c0a⟩,
⟨421,0x3647a6fd3683e41e40c1054028010e040,19,0x690880f0f802e2869145db0f20034a3fe0d149a3434563028d0e9a19005a01580ac8fc3⟩,
⟨6722,0xdebeb273740c105081840b405801b8064020005,9,0x45e0b12048c2888616310004546ff07f9⟩,
⟨5001,0x2000fd07c83a01b60c105b82c0130040,19,0x4e24b558bfd33d44e70cc919f633e867e4a3596e030b45ab8be314a70d60513c3378c0a⟩,
⟨2889,0x6c8f4df9ba13304001f20f206d830416e0b004c01c40c20580200080032005,16,0xc023c1880f13892edc33846ed0b4931f868d0d15947e289e3028d0f1a1b⟩,
⟨2889,0x6c8f58fa6fcdd09982000f9079036c1820b705802600c20580200080032005,32,0x334e67746b216141ace3ce010482161c32087c80f13891f043e785a48ff8345268d0d1597c62fa851e8a3b144f18143f0cd181a1c1bfc6878d0d8e7d⟩,
⟨421,0x1b23d37e9b41f20f206082a010e040,42,0x2ff0dda203c3e00b8a10291692219c5351a420bfe176877e980c26644c4c99807f9034a37f8d0f0fc334363fe00079a29310063f0d1a1a2b343a6864287802d1cfa5fdca3f0056289e30287300159⟩,
⟨2889,0x1b23d36892c1f40f906c82640fa07103000c0052005,23,0x7c867a884e1e5229a80c2020406f2338047d1a1e1d4e3bfca129438011e6298c669a3434566874d0c8e60⟩,
⟨2889,0xd91e9bb4da24b07c836c1b207d0388180052005,28,0xcf819d429f8046010c0cdc3078130022c17885a488bb011e6200c531a34345619bcbfb947e289e39805b594cc294e6834d08017b⟩,
⟨5001,0xd91e9bb4da24b08003e41e40db06c830413209104381f40c0029,38,0xd40f451e9806700ce9a3019c029a87dc9a1e2418416c7538eff21465094a1c16ae314c5fe09a786b0289e19bcbfb85ff34203980c401a34345660e87cf0b49001e68a4d0e9a19⟩,
⟨6725,0x10007883a01c20de06e03041700b005002440c0040,2,0x9b50bbb⟩,
⟨6728,0x1b50d91eb234da10007883a01c00d906b03501900c105c02c01400980488100052005,16,0x2c4c06a4cef8bec33243380cdc99b633764f84c669a34345668647301a1e⟩,
⟨5001,0x3647a6ed3684001f20f206d83641820910438180080029,54,0xbc8de60b3a0528b2b0a6a24184294d240eff348a68c07dc853f0dbc19d415d8117066e183c08b05e2271260e87cf0b49203c57ecb57008f34526874d0c97c61cfa5f50a53947a28f64d3c358144f0cde5fdcd06817b0bfe68407300c0a310068d0d15800f⟩,
⟨2889,0x1b23d3769b41f20f206d83641820910438180080029,9,0xb49203c3e88b8a17112712003cd158c0a⟩,
⟨5001,0x19ba12584601b60980308160052005,3,0x4c02f107e9⟩,
⟨6725,0x6f5f4da22507a03c41d00e506402900fa06102c0154028005,8,0x2f2054186b38ce0194c07b00f5054b⟩,
⟨6725,0x3757a6ed3684001f20f207883a01b60c8060828013209104381840b0040,50,0xade10bc2bca47d4d230dfe348a59ecb5613a52758158481292112cd66530c9e99ea32a867e8cc8998e331e663459f91362cac483082d901e2bf65ab800798fc3468686473e947e28f62daca6614a7269e1ac0a27866f2fee3c7860510a3⟩,
⟨6725,0x1babd3769b41f20f207883a01b60c8060828013209104381840b0040,2,0xb889a45⟩,
⟨45,0xd91e9b41f20f206082a010e040,24,0x348a60e87cf14251e104e245a485ff114068400d28e6002b25fdc02b002d343a68640079a29310068d0d158c0a⟩,
⟨86,0x3647a6f07c83c81820a804c021c0c0040,22,0x3b8060e0ee217903fa88a21cc439fcd111a1e343613d0244003b1d543fe0bfb8c0a34166830d09802d⟩,
⟨59,0x1b23d3783e41e40c1054021c0c0040,40,0x64801003b881ea09f83e884878ce1168050a45da8056066a13d02440e6200763aa87fc008f319a68d0d15866f11445fdc5b89a0b34183f0cd1101151bfc6878d0d8e7f342600b4605000f⟩,
⟨43,0x1b23d3783e41e40c1054024010e040,11,0xac1b007e6001e5fdcd09802d18146874d0d003b⟩,
⟨43,0xd91e9bc1f20f206082a010e040,19,0x26c47d114372312398021205d0266800ac01d9a1e3434686c4511a0e2fee684c0168c0a⟩,
⟨59,0x1bd712584980f407103401980600290088030010006,9,0x295086a142c1258a6a060e0c28c3998a6⟩,
⟨64,0x1b23d63e7402000fd07c83c81c20d806082c414009904381c40c005902000c0052011,52,0x2a0a5798a32981b33d267a08a40bf127725a34b4816981ee400ec7de8f571bd46274c7398e91bec172c8b58c9c194c44d400e07000132044836a06cb27e83fe0b570012346868aca279a0c1cfe5fdcd03017b066a023c007865c1c783028c2d16e0⟩,
⟨64,0xd91eb1f4d810007e83e41e40d806082c414009904381c40c005902000c0052011,30,0xcf686c928260264534801c0614327008a8e2211f437987310ea700806168b5718a6346868acd060e7f2fee684c0bd8335011e003c71e0c0a⟩,
⟨86,0x1b23d3601f40e407103401100740290138050022005,11,0x20d448e0f290134205000e1a34345605ec19a808f⟩,
⟨345,0x3647a6c03e81e00e407103401800b405902b00e805202700c0050022005,5,0x18e61bd2172c64e0056⟩,
⟨345,0x6c8f4d824b03e81e00e206803001640ac0300148060022005,27,0x3dd84d189a5049a6274c74850b0b963ef470b81590ab429a818382f606140048c531913346868ac73f8b71342605ec19a808f⟩,
⟨421,0xdd5e7402000fc07c83c81d00e106c030414009904381e80e80710300100060011,26,0x7d78b7f297e19f433e0bf10bd012e0c39992d346819bc32e101e2d301b24d06145032ba513cb6593ef2d2a5ab8bfb8c0a⟩,
⟨64,0x6c8f58fa6c08003e41e40d806082c414009904381c40c005902000c0052011,17,0xea7034a3ef47dd89031ee4056480f00401ff0003cd159a131f64197071e0c0a⟩,
⟨43,0x36a1b2307c83d01e40e906c030415009904381c40b20550248100042011,29,0x1e4109c0ad81920c9c1c1a633473f97f734263028015865c09f806102ad0b3705ec237c0bd8335011e003c45118a6346868ac27a002d⟩,
⟨43,0x36460f907903a41b00c1054026410e07203881800b20560248100042011,20,0x31cc37a42e5802b34603ee473f9a1330b440780ac88df0cb813d0451002d1814003c7fc1a2b⟩,
⟨59,0x6f5c49607c03c01cc0e206803001640ac05002600d80600290138060022005,17,0x92b0134268c01d824d320c6274c7485cb1f7a3d5c7a18e170024644c19a808f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨43,0x1b2308003e41e40d806403041620a8050026412008703881800b2040,47,0x52f0a280bf127de6574b4c1695005600ecb7000af203c1568534815905ec0b901bc818411be13f06711a1d008038f07fc16ae30e66298d1a1a2b289e5b2cbfb8c0a02f613d019a848834166830d09808f001e2288016865c⟩,
⟨59,0x3647a6c08003e41e40d806082c014009904381c4080029,27,0x292ca2808ce215442989d319581ee466109f7106f26e666345f70bd927f45ab8c531a343456513cb6597f71814682cd061a13⟩,
⟨43,0x6c8c2000f907903601820a8050026412008703881800b2040,9,0x116d2edc00ac01d88a22fee684c0168c0a⟩,
⟨64,0x3647af4d36092c1f80f206c02e0140099048021c10007f03881a4060029,33,0xb7f0cfa1b7835b068405c837948b60ce2343a2cf47e20fbd1f76237c4818f7230e664b4d1a066f2fee2dc419a848834166830d09808f001e3ec880f1a2b⟩,
⟨43,0x36460f907903601820a8050026412008703881800b2040,36,0xa1640244d384e01c6229a80ac830a00804094731101e2e2a5c38b8a102900563fe0b5718a6346868ac73f97f7181413d019a848834166830d09808f001e2288016865c⟩,
⟨345,0x1b23ce8092c2000fd07c83c81c20c105b8280132087,14,0xb3919ea22ea663ca7194bc0e001b5036593f42d5c6830bfb985a⟩,
⟨421,0x2000f907a03681b00d706082e816e0a604d826412c036,8,0x274c29449b8198733da504cb3a16ae⟩,
⟨345,0x3647a3ece804001fa0f907903601900c105b82c414c0a004c825810e07103401800b004001b00c0022008,30,0x2130295014e1c004aa04fc297857d46710bf1343a45d471101a51cc40564b70185a2d5c003cc3998cd346868aca278e7f2d965fdc71e0c0a⟩,
⟨86,0xd91e9b049610007903a41b00c8050026412c07d03901c40c005601800a4022005,48,0x1dda36a4bce8de61b564094d0e8dfe20063388c17974403de1430285850309f837947a60f29052a20d421a891c07a4029802b1a301f7261cca278e7f2d965fdc5b89a13060e29a8185055a05ec3dc80bd8335011e6298d1a1a2b⟩,
⟨484,0xdebe9b00fa07102800e80600270120044018008,5,0x43512380a541e91873⟩,
⟨86,0x3647a6c08003e41e40e906c030414009904381c40c005802000c0052011,41,0x1664204a4eb4385891c0d961ad804d809a013207902858fbd00ac40780ac84d810a829a4535030706145db87b91880314c64d0d1a1a2b341805ec5a68b712d96684c19a808f001e38f001d8c0a⟩,
⟨59,0x1b23d3604001f20f206c030414009904381c40c005802000c0052011,35,0x20cc4aa035a2bea231c5f88a4b215442989d413a628a041989b813ef32ba661cb4c169500ac00ecb57008f314c68d0d15944f2fee05ec0078b4d16e25b2cd098c0a⟩,
⟨86,0x6eac4cc24b07f03f01f40710340180060011,2,0x4cf850c⟩,
⟨43,0x1b2307c83c81b00c1054028013209004381c40c0040,47,0x1b241f981e433e62dfc285947f2012015859b8b2d14d40c1c17b030a00804094731101e2e2a5c38b8a1029007600acb5718a6325a68d0d15866f289e39fcbfb8b71181405ec27a03350910682cd061a13011e003c451002d⟩,
⟨43,0xd9183e41e40d806082a014009004381c40c0040,25,0xfbd0a16021809684b70bc81fd4015808f001e61ccc531a34345622885a68b712d96302827a048834166830d09802d⟩,
⟨43,0x6c8c1f20f206c03041500a0048021c0c0040,11,0x2fb85a0183a2e223e8801597f716e2684c0168c0a⟩,
⟨59,0x364626612581c40a20300148064022005,7,0x3ef42858086011e6298d1a1a2b⟩,
⟨64,0x49623108003f41e20ef07683041700b0,3,0x570caf496e0⟩,
⟨345,0x364626612587e81f80f207781e00e407003481980900270120064022005,16,0x1ad25e54a3f979e017460907a60ca11e8e68c04278fb9346868aca278fa2⟩,
⟨43,0x36460f907903601820a8048021c0c0040,57,0x190031d233206620f431c2e056402016262c4a67c0cef16942d2a2d00b888fa2007606341ad0ced1ee43794307813006d604b409784b70bce2f703fc802b1ff05ab8047987331006298d1a1a2b2fee05ec451000f341a68385a68b712d96302827a048834166830d09802d⟩,
⟨59,0x6c8c1f20da06c82640e206002d00a4022005,15,0x37dc0f500fe0206237c7310cd9285c50b0a1c18cd346868ac7300fb2⟩,
⟨345,0x67402300980480160052005,4,0x26017903fa9a0c⟩,
⟨43,0x1b2307c83c81820a8048021c0c0040,32,0x17e63e007d10fc01cc400ec3b91178280c50b8a16143528700564730002b09103fe0b57000f34526200d1a1a2b114439fcbfb8c0a34166830d09802d⟩,
⟨59,0x1b23d3603e41e40d806082641220870388100060029,31,0x269c47d0b3d17602fa06f290e0204a4158c9f19522e2a5c50814906e20de41c42eb80df21461970b571a2b289e5fdc5b8933426a05b2cd098c0a⟩,
⟨59,0xd91e9b01f20f206c03041220870388100060029,33,0x84112382cf449d1025203c5c54b8a1029347414fc7b902eb010c051819b860f0222179001d808f314c68d0d159a0c2fee2dc40bd800f26a05b2cd098c0a⟩,
⟨694,0x6c8f3a00f907903641820b004c824410e0710300100060029,23,0xc706f2902906723f0082f8bd61cc43364851942e285850d4a1c16ae011e003c73f97f7266830287d90e60⟩,
⟨694,0x1b2307c83c81820a804381c40c0040,30,0x35b067c0a7e0aec0980086066e183c08885e4056c398001d89f7011e6200c531a34345619bcd06017b1144003c9a8002b2d96684c605002d⟩,
⟨864,0x1b2303c01c80e004501800a4032005,12,0x1942213c47082eb028c6298d1a1a2b02f6183c19b808f⟩,
⟨1060,0x347c1de09404001e20e006d03641820b0050027c1220870340100052019,27,0x5e4cbe896012152441ccb211f2331a2fb45e614b9128a21504aa092305d8050c0bd860f066e023c00790bb0d56513c3378c0a⟩,
⟨43,0xd9183e41e40c1054021c0c0040,59,0x5a3c115982d343a3ce06710ca111c21090d180fb90a7e19f004b06b60e000fe815d8130066e183c0888e620bc8135cbaf9435338a39805e88bd6042260e8b888fa2056c4d4099a002b2d5c023cc4018a6346868ac3379a0c1cfe5fdc0bd88a2001e68505a68b712d96684c0168c0a⟩,
⟨59,0xd9183e41e40c1054021c0e2040,19,0xec3010e600bc81fac5f209f71e10003cc399880346868ac60508a23418684c016802b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨64,0x1b23ce803e41e40f106c03041780b003081440800300148080022005,24,0x28fe5bc4020050a2c4c589409699f033bc2ff42f396942d305a545f716ae346868aca2797f718145c44c1d0de5⟩,
⟨694,0xce804602000f907903641820b00308100052005,8,0x17b21dc85f20e60289e5b2cbfb8c0a⟩,
⟨43,0x6c8c1f20f206082a010e040,29,0x40096e13d024402260f52084415b0b4030745c447d1003b00562d34d058b712fee5b2cd0608a2342600b4605000f30e66200d1a1a2b⟩,
⟨45,0x1b23ce8099c2000f907903681b00be05e02e0140099048021c082021,22,0x57393812d4a5498c16981b22666608b4a99ed32ac65489f7939f09821ef453511362cac1220d059a0c⟩,
⟨59,0x6d4364626712508c02000f907903a41b00c105f028013208703881a00a0030,13,0xf481ea626904d2902512ee458ccf69913346868ac5351656⟩,
⟨64,0x1b50d91e6884ce24a08003e41e40e906c030417c0a004c821c0e206802800c0040011,14,0x14d83560132486c364995700765ab80079873346868ac89b1656⟩,
⟨64,0xda86c8f4db9a208003e41e40e906c030417c0a004c821c0e20680300104040011,28,0x2cf01ce0cf514022ccc6720ce58eec01fa3bfc6b39a1e19c0140427e0de500805db8007988d317a68d0d158a6a2cac3c0c64184ec⟩,
⟨529,0x1b2308003e41e40e806d036017c0b805b8280132087,13,0x1674277645d09d319e826ea661ccab90aa2cf25a5490c9136⟩,
⟨694,0xd36e6882200d806403041500a004c82400e60710300104040005,15,0x26004c8d66053c1d6c6700077343c3a9c7e39a1d343213b02441a0b⟩,
⟨1060,0xd91e9b73a010007c83c81b40d806082c4150099048021c0e2060,23,0x68c07dc80401ee40ad8bb70211005a31ec63e0c742d5c003cc399a34345659587818c8300561220d059a0c⟩,
⟨1488,0xd91e7404ce10007c83c81b40d806082c0140099048021c082021,7,0xb4a5e07fb0f7c5ab86419656⟩,
⟨1535,0x1babcd1099c1f20d806082fc1400990388104040011,16,0x33da1b24b8404a80e724094b320ae917605ab8c5e9a342cac29c453504ec⟩,
⟨1060,0xd91e9b73a010007c83c81b40d806082a0140099048021c0e2060,22,0x7dc9a30056c0100bb70f72042217fc2e816ae001e61ccd1a1a2b2cac3c0c641802b0910682cd060424⟩,
⟨981,0x6f5c0e206c02080b4018005,2,0x1ea817c⟩,
⟨1060,0x6c8f3a010007c83c81b40d806082a013209004381c40c0028,56,0xa020e986b304262bc4215c42f83d51ef46854b850b4e33ea5120c2d19e933da409480f097718be317833d8679018002643800eff1dfa3a4c4b905b327ea50200ed0c760ff210900079873311a62f4d1a1a2b3432228853516561e06320c32e04ec0910682cd06002b⟩,
⟨1488,0x1b23d4e69b41f80f907903a410007f03901c4060011,5,0x4fc19c0269cbb70f72⟩,
⟨1904,0x1a9cd3683c81d00da06c02e014009904381c40a2011,4,0x19c045b027e0de5⟩,
⟨1060,0x36479d007c83c81b40d806082a013209004381c40c0028,50,0x6b30d84293850804d097b81e98606cb3897dd214242a06700d17134e1dc02e81a3033da3ee4d0f13ef204a3a9c77f84c10f7a4078b8a970e18f01d74b8a102908485ab8c899a3434566874d0c88a22cac3c0c64184ec0910682cd06002b⟩,
⟨1488,0xce8036c1b00bc05c02c414009904b0240082021,5,0x12f028ac1ef43df1a0c⟩,
⟨1905,0x3647a6dce804001f20f2074836c1b00c105882a0140099048021c0e2060,22,0x7dc9a30056c01002e80c7b18f85ab80079873346868ac89b16561e06320c0158488341668307b9176e⟩,
⟨2481,0xce804001b00c105c02dc1600a004c8240082021,8,0x29ac4fb8a5e07fb0f7a1ef86419a0c⟩,
⟨694,0x1b23d36e7402000f907903a41b60d806082a0140099048021c0e2060,21,0xfb934600ad802005ff13621dc4bb70f722d5c003cc399a34345659587818c8300561220d059a0c⟩,
⟨694,0xd91e9b73a010007c83c81b60d806082a0140099048021c0e2060,49,0xd672d9e1ce467005012cf659fc749829e05364eec2ff83b501321b749d413a60ac21304cfa86c926ea661ccab99e933d067b485410aa06ac59e490c82b62d5c003cc39988d346868ac53511362cac3c0c64184ec0910682cd06002b⟩,
⟨1905,0x1babce8099c1f20db06c03041420990388104060005,19,0x5c30cfa97f433d2409480f097718be3178749897203b46234c5e9a34190629a8b2b1a0c⟩,
⟨694,0x1b23ce803e41e40d806082a013209004381c40c0028,30,0xbf693b426f465909b91952273e515826087bd0f7c3204641075d056c1dc421204ec0910682cd0616ae001e68ac45111362cac3c0c641802b⟩,
⟨1060,0x1b50d91e6881f20f207083681b00c105b82641200720388124082021,18,0x7ba969533da4fbc26f898e0f7a1eccb571913346868acb87140509d813f02441a0b⟩,
⟨64,0x6d43647a6dcd103e41e40e106d0360182099048021c0e40710340180092041,13,0x40042217fc21216ae345659587818c832e1c50142441a0b⟩,
⟨62,0x3647a6fd36e6881f20f206c030413209004381c40c0041,33,0xcbb1e620c9001f0c9c09be37f86308e7d008003e827e033609d81220d05808f001e6334d1a1a2b2cac3c0c6418fc3343c686cd181a1c1a3c3384a148efd⟩,
⟨64,0xda86c8f3759a313383e41e40e106d036018209904381c80e20680248104042011,30,0xb3a13bb215445d09d3121b33d04dd4cc399571eea00ec10894bc0dfc137c4c704ac0f665ab8c899a343456320c89b16562e1c501427604fc⟩,
⟨1060,0xdd5e9bc4ce24a11884001f20f407083681b00c605c02801320870388140082030,22,0x4c18a8518be5e6474d902527604ee8bdd10aa27504e988b9921b26ea655c7d90a6a226c5958d0f1a1b⟩,
⟨64,0xd91e9bf3759a313383e41e40e106d036018209904381c4082011,30,0x4c49695084832f419200a608040a7801d004009f80cd827616ae011e61ccc669a343456320cb8714051a3c081867094291f86003cd181a1c⟩,
⟨1535,0x6c8f4de26707c83a41c20da06c03041320870388140082021,27,0x42b090d842432ae67b47ba89a5131c5ab8c899a343456320c89b16562e1c501468f020619c250a47e1800f346068703d9879b⟩,
⟨1905,0xd4ee6e82000e106c0304170099048021c0e20600288124082021,13,0x19cb1db44fbc3de0eba1b5833ac6f296561e06320cd0f1405⟩,
⟨1535,0x6c8f4df9ba07c83c81b40d806082641200870388180082021,24,0x84842b0b4a92190bfe1dc43cd96ae345644d8b2b0f031906686cb871405040c3384a148efd1f86003cd181a1c⟩,
⟨1060,0x6eaf4de26712508c42000f907a03841b40d805c02801320870388140082030,6,0x856121b0848655c89b1656⟩,
⟨59,0xd91e9bc4ce0f907903a41c20da06c03041320870388140082030,20,0x15d250f801d99ed08485ab8d158c8314d45958b8714051a3c081867094291f86003cd181a1c⟩,
⟨2441,0x6eaf37597712508c41f20f207083601a00b805002781320870388180082030,9,0x9ae12e645cc9f79957317a68d05350f03⟩,
⟨59,0xd91e9bf37597707c83c81d20da06c03041320870388180082030,26,0x4b989771db467b4ce589891d7436b06758de500765ab8c5e9a34345629a8b2b0f0319066878d0d970e280a3384a148efd⟩,
⟨2889,0x37afa6fcd265dc4620f906d03601700a004c825810e071028012407c03c01d80e0064020,18,0x4048dfe03040a3829197ba06ac1584365117324364dd49f79957011e003cd0f1a1b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨2997,0x3647ac913388c01f20f407083681b00c105d01c80e203b,15,0x407853d1701204a5ee8b5d96782ce467e4cf999ed345629a8b2b170e⟩,
⟨2889,0x1b23ce8e5dc4ce0f907083681b00c1054026410e07102080c4050020,39,0x5e649d80dac2f7442b0675917324362d24cab8bb5141c21584e489cb12ae275c49a16ae346868acd06889e14e229a889b1656343c686cb871405040c3384a148fc3001e68c0d0e08a0⟩,
⟨59,0x1b2307c83c81b40d806082a013209004381c40c0028,32,0x13123794a5e042404225a5401d8b490bfe122002016ae34562278b2b0f0319065c38a02820619c250a477e8fc3001e68c0d0e003e11400ad8451002b⟩,
⟨62,0xd91e9bc1f20f207083601820b704382000e20550248104060011,29,0x15342cf846c07a38f4c03ce3cc465d8cbd1efe383c19204df01f413f019b16ae011e6334d1a1a2b2e1c34781030fc3346068700f5000f⟩,
⟨64,0x66eb2ee26711885001c20db06c03041700990438200082030,12,0x21745328851097324364fbccb4995714d444d8b2b1405⟩,
⟨1060,0x6d436461f807c83841b00c105b82000e40710340140092030,8,0x1eea26944c71913346868acb3c970e⟩,
⟨1535,0x6c8f4df9ba07c83c81b60d806082641200870388180082030,29,0xde508483ba8cf699cb0080122001f16ae317a68d0d158fc334606870b8714051a3c3384a148c611dfa59587818c831bfc39f4d0f1a1b⟩,
⟨2441,0xdd5e9bf34997713388c41c20d806082e016009904b02000e206702d014008803c01d808002800a,29,0x51a0d2e32ec706902506480a38a69835627501b2890d937527de6648cab988d319a64d0d1a0a6a2cac501468f0ce1285237f8d0f1a1b⟩,
⟨2889,0x1b2313388c01f20f407283841b60d806081c80e203b,15,0x5b50bf716e0304e4078b3c8a7a204a59e0cfc99ed345629a8b2b170e⟩,
⟨59,0xd9183e41e40d806082a013209004381c40c0028,56,0x339467b07750adf1bca4ea04c4937533242d2479c0f31037e283842b04880f3627244ab893409d827f82ff81ea022a37f86308e7d007608186709429280a5c38d181a1e1dfa68707e19a1b11400ad889b16ae011e003cd1a1a2b341a2278b2b0a7114d43c0c641802b⟩,
⟨694,0xdd5ea6c4620e106d030416e0a004f827412c08e04601d80e205002080f8040011,19,0x2e4c62f8dab2f744094a6294c81d3649ec96004b632c665a4c399934346852f02761496⟩,
⟨694,0xd91e6881f20f207083681b00c105b82a014009f04c02580ec071028010407c0370140080022005,34,0xd181a1c1eea215c4d209a50e60035c7b909772d2a67b415b009a0804111814d80ab096a5ab8c3998bd322668d0d158c83343a68644510a7109d801d02f2170e⟩,
⟨694,0x1b23ce803e41e40da06c030415009004381c40c0028,43,0x5a64bb70eec19c003f46d60d3e1d74140c28084fc1bca0ad82d385a203845c3815900740c5a044424411380bc8682c0e607f534185ab80079880311a68d0d159a19114459585388a6a1e06320c015803b⟩,
⟨1535,0x1fe08003fc1f20ee07082f816e09f,3,0x5ba0a66967f⟩,
⟨2441,0x6c8f4de0f907083601820b704f82741000710280124060011,24,0x2da852a44d490250bfe67d4cfd19e933d03de87bf8424131c137c68f1913346868ac7e19a3034385c38a4b14bc⟩,
⟨3054,0xd91e9bf37423107c83c81b40d8060828013009004381c40c005002080c0042011,33,0x14c8278c59d08f097ba24f64a44cf60ed62cf25a64bb70ce113125358a5e1138292c1ee43dc07b32d5c6834b2b0f0319066878d0d970e1dfa658cca09992⟩,
⟨6714,0xdd5e6e81f20f407903841b00cd060828013008103881800920410180080022005,21,0xedb01085efca668ef02ccc5e34cf619e9204a40784bb8c5f18bc023cd1a0a6a2cac3c0c641970e⟩,
⟨6714,0xd91e7441f20f206c03041500a004c02400e206002801240820300140080022005,27,0x215839800d7347402686b3829e00740ce81030d1e011e61ccc5e9913346868ac44f0a6a1e06320cd0d8fc31dfa68c0d0e08a0⟩,
⟨6725,0xdd5ea773742210f006782000f207083601920c1050026012008704081c40c005002080c0040011,23,0x4b0089c042f00e80a6c04d8dac1ace5d40ba70ee5204a407862f8c5e2cac3c0c6418446015661ccd1a000f⟩,
⟨6726,0x1b23ce887f02000fe07c8304150080038814008203701800a004000f,23,0x403cb6e8ba413583de84b5043610ac24e039f16e030b42a1439c90253268320c53888a00e6062f4d1a1a2b⟩,
⟨6728,0x6b1f53b9a20f004402000e106c032414009803001400820380180080022005,7,0x26c6b3829b1dac01d025a85e4⟩,
⟨6729,0xce8850015008002080dc060028010007c02200f,7,0x24e042b073e084c1c505388730⟩,
⟨3054,0x1b2311883e41e40da06c03041500a0048021c0e206002800c0050011,41,0x12c022701bf8d249a48348c6914cf499f62cf25a50b4c976e19c268e822300ab17dc65a4b57000f30e662f4d1a1a2b113c6874d0c88a22cac29c45350f03190600ac01d9a1b2e1c3bf445002b6⟩,
⟨3054,0xd9183e41e40da06c03041500a0048021c0e206002800c0050011,22,0x67084242edc3dc84bb969533da2fb8b571a2b14d459587818c8300563f0cd181a1c2e1c3bf445002b6⟩,
⟨3054,0x6c8c1f20f206d03601820a8050024010e07103000c0050011,21,0x17ba1d784764bb70dac19c2140c27e0de517dc5ab8b2b0f03190600acd0f1a1b2e1c3bf445002b6⟩,
⟨6714,0xd91e9bf3740f907083601820b704c02400e20500248104060021,28,0x2da852a44d490250bfe67d4cfd19e933d03dfc7bd14bc292c10904c7898e0f721ee03d99913346868acd068fc334606870b870d1e⟩,
⟨6725,0x1bab0cf03e41c20d8064030414009f04b024010e0810388180082030,22,0xbc693001de03bb486099ca3366533496019ec33d6409480f097718be31787d90a6a2cac3c0c641970e⟩,
⟨6714,0x6c8f4df9bacbb86781f20d806082a0140098048021c0e20600280124082030,40,0x29525c2c80f06ca33ea2e2436e99e91ef41cf8212098e348a16882d40365056468e819d0d1e1a5e023cc4018bd322668d0d15965614e229a87818c831f863bf4d181a1c0222178cd06800f⟩,
⟨6725,0xd64e6e845a1e00e006703180f907083681b00c906082801300900438180082021,20,0x29904f18b3a11e12f7449ec94894d6297844e076b14960f721ee0b571a0d2cac3c0c641970e⟩,
⟨6730,0x69bc3fc1fc0f7078033c0ff07e83e41e00e806c03381820b7050027c10e060,16,0x2e044ee4bfe95f01de044a8a6085ff299a44e0d0f1a1b2e1c3bf4b3f9664⟩,
⟨6731,0x1ac908e013407802000e8050018005,3,0x37f81dc0160⟩,
⟨6732,0xdd5e9bf37597711087f83f81ee0f0070033c19c0c603e41e40e806c03241820a004c024010e0810388180082020,39,0x5efc778127b29521b28d25807305641680d2512911ace5d40ba70ee629a65b80812901e1714317c62f1880311a68d07d9165614e229a87818c83343c686cb870efd0222178cd06800f⟩,
⟨6733,0x37579d1cbb87f03600fe07c83c01d00e106c030417c0a8050024010004101b80c0050020,19,0x575897d14a912d61b2842b06dd12701cf8a700a850e724094d06889e14e21cc0c5e9a34⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨6730,0x37579d1cbb87f83f81fa0f7078036019e07c83c01d00d806082a014009f048021c10006002080c0050020,15,0x6928a40119823265304a66967f349a52f053516561e06320c77e88a0⟩,
⟨3799,0xd9188c41f20f206d03601820a8050024010e0710300140060028,59,0x575897d14a912d6407842b14d3171224e0387873e1dae525838a09730dfc69283981a4c348a67b0cf499fc33ec67c0cec16792d285a64bb70ce134746648cc0994132c665a4b5718bd346868ac7d9089e2cac29c45350f03190600ac01d9a1e34365c3877e88a0056c682c2440bee⟩,
⟨3799,0x6c8c1f20f206d03601820a8050024010e0710300140060028,22,0x67084242edc3dc84bb969533da3b5cb571a2b14d459587818c8300563f0cd181a1c2e1c3bf445002b6⟩,
⟨6714,0xd4ee6eb2ee11808003841b00c104c024010e0710300144092041,16,0x6ca1ee475d0dac19d6023cb2b0a7114d43c0c64181110bc668340078de5⟩,
⟨3054,0x36460f907903681b00c105402801200870388180060028,41,0x739348a6580c9f1698295225cc77409ae1dc067b07760ebc2cf25a50b4c976e19c268e86f28ed709102fb8b571880317a68d0d15889e14d459587818c83005600ecd0f1a1b2e1c3bf445002b6⟩,
⟨2997,0x1b50d91eb2737597713383e41c20da06c03041740b00500260100072038812407c03b01c0080032005,18,0xa6b199216a852f05da813606ca0818b57008f310068d0d159a0d14d45958b870111⟩,
⟨3799,0x4942240e004001f20e806c03041740b7058028013e087,8,0x218056e095e95dc29ac52f089c16ae⟩,
⟨2997,0x1b2307c83c81b40d806082a014009004381c40c0028,51,0x37f8707856a024e16800b906fe1dae5a50b4c176e19c22ed450701d010ac12202dd879b1392272c4e7895713ae24d027609fe17dc5ab80079880317a68d0d15889e2cac29c45350f03190600ac01d8fc3343c686cd181a1c2e1c3bf445002b6⟩,
⟨132,0x1bd7cdd027813809804801c409203801b80c0040005,7,0x12200420365011e620008b1a0d⟩,
⟨3054,0xd63ea773741e008e046022010007f83f41c20d8064827813809803001400820370180080022005,12,0x1df25e74ba80dac016410a005a06fe015612d4d068a71⟩,
⟨3054,0x3757ac7d37e6e83c01c808003e41e40e806d03601920b704f027013008704081c40c004101b80c0040011,25,0x13c12f3a5c8485610a61b58359c8ef10970a0614046f28bee2cfe409480f0c5f18bc003cc399880311a68d0d0d8efd⟩,
⟨3054,0xdd5eb1f4df9ba0e403e41e40e806d03601820a104c024010e0710300104060011,23,0x1bf805a01e00b6c2fb8c4018bd2cac3384042148f296c1fe45388a6a1e06320cd1a000f2d325c3877e96ae⟩,
⟨3054,0x1b23d63e9bf3740f907903681b00c105082601200870388180082030,37,0xd6734964250039835605641b742d0045508c012205f7199e33d659e4bb70ce101086200c469a34345659585388a6a1e06320cd0f1a1b2e1c1fe4a5b0116291e3bf4d06800f⟩,
⟨694,0xd9183e41e40da06c030415009004381c40c0028,40,0xe60eb415904590b40078042b0460091016ec4e78957126813b05f70116291e52d83fc8bb51dfa228015b000f31006234c5e9a343456683444f1a1d343222885388a6a1e06320c015803b⟩,
⟨2997,0x19ba08003841b60d806082801300900438180082021,14,0xce319641de0464ca6514bc28ac52943dc87b8341a59587818c83⟩,
⟨3054,0x3f2100070836c1b00be050027c12c060,7,0x3b4c9da19ca32d267b0cf694ca⟩,
⟨6714,0xd91e9bf3480f907903841b00c105b826012008704001c40b404902080dc060020,11,0x12202f1803e026c003cc401a34345637f8d0f1a1b⟩,
⟨6725,0x19e070836c1820b7050027c134087,3,0x464ca6514bc⟩,
⟨6728,0x6a773a21e00a004402000e106c03241500a004f0260100060028010406e0300140080022005,9,0x1a490dfc02acd24089e343a68644510a71⟩,
⟨6714,0x6c8f4de0f907903841b00c105402801200870388180060028,46,0xbf8070f1de01c50a5286fe12e6682c2441a4803986914ba80de51dd43b4cce5196933d867b4b3c976e19c268e80079873310062f4d1a1a2b1f6468345350e7d18c26878d0d96561e06320c5da970e056c00ec44f002b⟩,
⟨6714,0x3647a6f07c83c81c20d806082a014009004381c40c0028,45,0x1271c1e1bf80b90ed7332467a8cf69679141c5db842b0ce1341804d80e804880b7627244ab89d7126813b04ff1a3a176a003cc4018bd346868ac44f0a6a00765c386ff0e7d18c26878d0d82b62cac3c0c641802b⟩,
⟨6728,0x19ba0a004601c20c1050824010004101b80c003e005,6,0x24400b412e616d8a5b148f⟩,
⟨6714,0x1b23d3783e41e40e106c030415009004381c40c0028,41,0x51a1c1a19e40b9085608c012204e48957126813b0d2406fe03c0523ca5b01ce0ff268e808a8c611bfc6878d0d800f31006234c5e9a343456683444f165614e229a87818c83005600ec73e82b6⟩,
⟨694,0xd9183e41e40e106c030415009004381c40c0028,34,0xb33101e1de02e24a5281d003c025dc2760bee09105328a5e1138341607080e61a0c114068e8b87000f310062f4d1a1a2b2cac29c45350f03190600ac01d82b6⟩,
⟨59,0x6c8c1f20f206c030415009004381c40c0028,8,0x341822802f20efd0c5a0ad801d802b⟩,
⟨694,0xd91e9bf3440f907903841b40d8060828013e09804801840a00410180080022005,32,0x29905390bd9927b293c5d38cf419631ace5a44b4c969501361008bb7029b19c201d031b822602ec179061c96ae30e66200c469a3434565c38d0f1a1b⟩,
⟨6714,0x34df9d10b80440150090038818409204101d00a0022005,12,0x134215814f04b4067434780478c520f583c20d06889e⟩,
⟨6730,0x3647a6f07c83c81c20da06c030416c0a8050027c12008703880c0050011,54,0x7f8d331afc36b06530e6a1ace5d4092597d02128425c89e113921524b00a6694bf333c6918cf599f632d25a44b4a16952edc3384d1d073010ce683015b044601561414b57000f30e662f4c6d1913346868ac62907ac1e1000ec0159a0d113c5c38d0f1a1b⟩,
⟨6732,0xdebe9bf3a224a05402000c204101b80c005002000f0074032005,16,0x10ac2574050873e075e049436e988d1f8638f8d0f1a1b0c40044439818bd⟩,
⟨6734,0xd91eb1f4de0f0067030417e09f040018409a030,9,0xdb913044094a5f8bb0345268ac6d61a1b⟩,
⟨6733,0x1b23d37e5dc1f20f207803841bc0da06c03441920c1054028013e09d048021c10006101b80c0050020,33,0x13c12fb6478489c97ba24f64a44a6b1a4d349c359cba8174e345600acd0e9a1911446878d0d9a0c34165a60cb1994133025a54cfb16942edc5c38b571496⟩,
⟨6733,0x1b23d37e5dc1f20f207803841bc0da06c03241820a8050027c13a09004382000c203801b80c0050020,20,0xe8a2ec0a5490a929c8425cd269a2b00565a64cb49695333c67acb48976e2e1c6878d0d96ae⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨6730,0x1b23d3783e41e40e106d03601820b6054028013e09004381c4060028,35,0x260c6d90a85204a36b0a6694c51d3669343651a4c19c2219c0aa06203418178cd05848834941ca00079880346868ac6418fb218a41eb0784003b0056683444f1a1b⟩,
⟨6733,0xd91e9bf3a00f907903841b40d8060828013c09804801840a00410180080022005,39,0x5e64bdd14e424f652a4cb187452d325a54201042e2edc5d4014c02b219c236b003a01110c4018dc214022602ec179061c9a0b0e006830b571880311a5c38d0f1a1b015661ccd1a1a2b⟩,
⟨6734,0xd91e9bc1f20f207083681b00c105b02a014009e04801c40c204101800a0022005,44,0x2da81d14a4f0f7a12ba359c21b002f33ec026c04d00a62d280a6cbb70074022233842f2149634741bf804507303492219c5991a4d01561414b57008f30e662f4c899a34345631483d60f08341a2278b871a1b⟩,
⟨6730,0xd91e9bc1f20f207083681b00c105b02a014009004381c4060028,35,0x10d442b0570127028582048e510e7c16800b907300e28219c31006fe3418178cd058488349c69280079880312662ccc5e9a34345631483d60f08007600acd06889e⟩,
⟨6734,0x6f5f59206101f00ec0700320100074032005,3,0x148c0918111⟩,
⟨6735,0xd9189283f81fa08003f81f20e106d02f017409d03901c4076037,9,0xffe201e5b68a54985a203c29e88129a2b⟩,
⟨6730,0x6c8f4de0f907903841b40d806082d81500a0048021c0e2028,49,0x56a0c8816800b906fe297e693ca6b14960d946938cfb19f0141c5a50b4c085610ce5db8d060ce13416055024405bb1374272c4ab89d7126813b04ff1a4a2d5c003cc401a343456320c3d60f08007600acd06889e2e1c3f0cd0f1a1b⟩,
⟨139,0x3647a6f08003e41e40da06c030416e0a8050027c13809604802380e206102080c0050005,26,0x97d15db2bf8535895d12bd2d305a54b37976e19c2022cb57008f346868ac6418fb2343a686445107ac1e10683444f14bc⟩,
⟨6736,0x1b23d3783e41e40e106d03601820a8050027c12008703880c0050011,42,0xb3d9725145a5ee88ef1097333c532078b19eb33d012d8cc396792d2a5db867089890116111805585052d5c003cc399a34345631483d60f080056683444f170e343c686c5750f1f007644e0a5e1a4a⟩,
⟨6737,0x1b23d3783e41e40e106d03601820a8050027c13809004381c4060028,33,0xe071ace4288092816701161b28c469a1e343668c0d0e1138333c67acb3c976e19c205502f1848834a03c20d06889e005600ecc401a343456003cd25170e⟩,
⟨6738,0x6eaf3a21fc0d803e41e00e105882a013a090040018408203e01c00c0050020,11,0x25ac42b12fa12702d44aeb14a90e7c1d14c5e9a34⟩,
⟨6739,0x6d833c0ff07c838417c0b7050027c10e036,4,0x145e4af0b3f9138⟩,
⟨6736,0xd91e9bc1f20f207083681b00c1054028013e09004381c4060028,64,0x2e4a5ee88ef167b29903c5852a112a2a884be84a2885612c22d5c8129a5334a45358a4b1a51333c67accf419f6330e65a4b3c96942d305a54b37976e19c205503101a0c0bc6682c2441a50297844e0b57000f310068d0d158fb2343a68644510c520f583c200159a0d113c5c38d0f1a1b15d4692878f803b⟩,
⟨6737,0xd64e74428011808802a013c09c04801c40c204101800a0022005,19,0x1cf85a8842e006c0ac837f00740c4004581b90120011e314805585050f583c20d06889e⟩,
⟨6740,0x1b23d3783e41e40e907083681b00c105b82a014009e04801c40c204101800a0022005,40,0x24ee5178a4f196332ba2db86b3840233da68e801d029e06743dd467089a4130c5db87b9008f3226320c6291a3034385258d289a4d0a0a1eb0d06889e1e106878d0d98bd310061ccd1a1a2b⟩,
⟨6741,0xd4ee6e833811808804001f20e807083681780b7054028013c09d048021c0e2061024810402200f,15,0x5ee88ec927b1b581008217829e06740550047800f0f583c20d069a1e⟩,
⟨6742,0x34de24a0e406d833819a08003e41d00e106d036019e0c905e02e016e0a004f027410e036,13,0x137a14944ea485510a629485ee88ef109723b25d40d0f1a1b⟩,
⟨6740,0xd91e9bc1f20f207083681b00c1054028012008703880c0050011,52,0x24ee5178a4f0b6e1ace00bc04d80a608040a6c03a0111085210bc6d61a5619c26954ccf19eb32c66574cc396792d2a6950a4b1a51349a02ac28296ae001e61ccc4018bd346868ac64187ac1e1000acd06889e2e1c6878d0d8aea34943c7c01d9a50⟩,
⟨6741,0x1bd7d64818408202000f8074032005,6,0x29081230dba62343100111⟩,
⟨2435,0x3757a6fce887f03801b007c83c01c20ce06082dc1500a004e824010006102f014008203e01c00c0050020,4,0x29a6260cd291496⟩,
⟨2435,0x6c8f4de0f907903841b40d806082a014009004381c4060028,67,0x49cc9488f15274c425084b8a43145a59fc38694d6170e2ec04c1871f1b6436b0d2b14960d946954ccf19eb33ec6504cb1995d330e59e4b4a16982d2a59bcbb70ce102a8188037f1a0c0bc6682c2441a5434a05ab80079880346868ac6418fb2343a68644510c520f583c200159a0d113c5c38d0f1a1b15d4692878f803b⟩,
⟨2435,0x3647a6f07c83c81c20da06c03041500a0048021c0e2028,68,0x2ee0da83c18a141bfc19105cf8b531b7a1c7c6d910251b58534cd2b14960d946954ccf06fe33d63b5ccb1995d330e59e4b4a16982d2a2158bb71a0c19c2682c0aa04880b7626e84e489cb12ae275c49a04ec13fc260c5751a4a343c686cb57008f001e6200c7e1934346868ac6418c520f583c200159a0d113c3c7c01d970e⟩,
⟨6730,0x3647a6e05b02a0100071028010407003001600a004000f,14,0x50b082713581cf821a843912ba215c3980868316662f4d1a1a2b⟩,
⟨6736,0x1b23d3703e41e40e905401c40c2059028010406c0280100078022005,41,0x5360e7c3d045a88f291ce8215c11d06421348035c4c3176e1ee462f4c8988a218a402ac051809a053661cc276187530d461dc12202b200e804443101880346868ac00906400bc868304500f08⟩,
⟨6736,0x1b23d3703e41e40e106d03601820bc054028013e09d03881840b20410140080022005,32,0x2f66532093d99e8096c658cb3c969534a052f039416ae2e1c10085751a4a01340a6c03a00ab30e668d0d1584ec0c401790d0608a01e10373c6290f1f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨2435,0x1b2307c83c81c20da06c03041500a0048021c0e2028,39,0x2d4439f0857085c03383801a5001340ac814d80ab09d801d008886201b9e122011301760bc830e4d059a0c1140260c007987331006234c5e9a34345631483d60f08007600acd06889e⟩,
⟨6736,0x6f5c1c20c105402841200710308104050005,23,0x6944276046034aa0480d0f1a1b0dfc22800bb022c291e52d8c399880311a62f464187ac1e10683444f0f1f⟩,
⟨6737,0x1ac908c01840b40410100064022005,3,0x2d83220620⟩,
⟨1078,0xdd5eb1f4df9d107c83841ac0c906082a00e2061028010407c03a01c00c004000f,15,0x5c087bd19f6086c3f9c49c07450e7c3fe0c5e9a3418a45c38d0f1a1b⟩,
⟨1078,0xd91e9bc1f20f207083601820b6054027c12008703880c0050011,47,0x67a8b511966204a464c5428bb0086c5db86709a3a0e60219c59916ae317a644cd0e9a1911443148b8717d4299402ac282987334181790a2b012034a239f43d61880341a2278d0f1a1b1e10260cd28003b005668d0d15800f⟩,
⟨1078,0x6c8f4de0f907903841b00c1054027c12008703880c0050011,30,0xb3c976e33da338425b14bc131210d80901a510a0a61ccc400c520f583c20d06889e2e1c39f4d0f1a1b2994260cd28003b005668d0d15800f⟩,
⟨1078,0x3647a6f07c83c81c20d806082a013e09004381c4060028,54,0x95412e524ee464c95b99f532c665a480f19e933d067b42a58bba01005158a5294962edc012036505a819c21910091856202a818802f18488086c5328c4007ac1e10683444f170e1cfa68c0d0e01151c106878d0d97c62fa8260cd28003b005668d0d15800f⟩,
⟨62,0x3647a6f07c83c81c20d806082a012008703880c0050011,44,0x339467b0a7216792ea05db8670803e10ce5e6cd248dac294a1bf8d06042f024017900559a510a0a61ccc4018bd18a41eb07841a0d113c5c3873e8e08343c686cbe317d41306694001d802b346868ac0078436⟩,
⟨62,0x1b23d3783e41e40e106c030415009004381c4060028,58,0x94812a721285c0893b946b333c67d4ca09963203c67accf499ed0a9659e4040035610ce5294a4b176e009016803650ce10c881588d2a81540c401bf8d0605e33416122001f043631001eb07841a0d113c5c3873e81151c106878d0d97c62fa8260cd28003b005668d0d15800f⟩,
⟨62,0xd91e9bc1f20f207083601820a8048021c0e2028,54,0x94812a721285c0893b946b333c67d4ca09963203c67accf499ed0a962ee80400356294a5258bb700480d943384322012302a812202dd89ba09d800f808a8e0834606878d0e1a1b31001eb07841a0d113c5c38be30e7d2fa8260cd28003b005668d0d15800f⟩,
⟨62,0x6c8c1f20f207083601820a8048021c0e2028,52,0x28f6539093b99ca32c667b0cf6974e2cf23598d25009b0134100814d976e015613b0a5280740c8818803210dcf091008980bb05e41872682cd0608a0007c39f44c19a502e1c003cc399880311a68d0d159a19114431483d60f08007600acd06889e⟩,
⟨1078,0x6c8f4de0f907903801b40d806082a014009003881840820300140060022005,49,0x13901ace40789d20d7e1d14531c3c51a461d3667b0cf499f6096c59e4b4a169529805db837f0ce1349268e8d0601200bc85ab8c7e19132cac6878d0d873b0e7829c4535180d190662f462900ab0a0a61ccd1a1a2b0f583c20d06889e⟩,
⟨139,0x1b23d3783e41e40da06c030416e0a8050027012c09004701c40c204101b80c0050005,11,0x228045808f346868ac39d8c830f583c20d06889e⟩,
⟨139,0x6c8f4de0f907903681b00c1054028012008703880c0050011,61,0x15c423ac5788c0d97ba274c5c2cb67927a24e6527c0458b8f33d267d8cb199870e8a1cf86b396792d285a542d105a801361008bb702b20536338403a011102a810d8b571880317a3148b2b0a71343c686c39d8a6a301a00f8641844601561414c399a3434561eb0784003b0056683444f000f⟩,
⟨139,0x3647a6f07c83c81b00c1054028012008703880c0050011,49,0x19ea32cc59e495b91382edc1bf82d78ce1349268e83771a0c1d3604802f2077f34a237f873e808b088c02ac282800f30e66200c7e19132cac6878d0d873b0e7829c4535180d190662f4d1a1a2b0f583c20d06889e007c314801d802b⟩,
⟨1078,0x37afa6fcbb892815009c04801c40c204101b80c0050005,13,0x1a4c0e501b28045008f18a41eb02f18f08341a2278d061a0b⟩,
⟨2435,0x74039019e07803a01c00de06c032417c0b7050027c120087,5,0x1203218a42a485c9198⟩,
⟨2441,0x6c8f4de21d0fe04001f20f207003241780b704381c40c205e0280104060020,18,0x7bf898523b03ce0c0d8e8c203c3a283c518fc322668d0d158c52343c686cd181a1c⟩,
⟨6714,0x6c8f4de24a07c83c81c00da06c03241780a004f824010e0710308104060020,30,0xbdd14c32e4236b06b391de1b6435c46f289891d36260ca600fb2343c686ccf4196933da67d4cf4999e336667acb3c976e2cac1cec535180d⟩,
⟨6732,0x6c8f4df9bacbb84001f20f207003601780b704f021c0e206102080dc060020,29,0xdd813120d5839182b20ac41bf82d00a71343c686cd05811133d067d4cf4999e33d659e4bb70ce102a8178c7841a0d310068d0d15800f⟩,
⟨139,0x1b23d3783e41e40d806082a014009004381c4060028,42,0x39c970c2fda532cbf8898334745300d261496086c66ccccf19f532d267accf499ed2cf25db867081540bc61220045873b001e6200d1a1a2b1f641eb0784003b341a22785351656301a00f8641802b⟩,
⟨2435,0x6f5f5920e003e81c40c203e01e00ec0700370188080032005,5,0xdfe0ebc04ccc400a15⟩,
⟨139,0xd91e9bc1f20f206c03041500a0048021c0e2028,43,0x15a82b106fe0b405300a70101e13062854bb7085619c268300aa01d0091016ec4e489cb12ae24d027609fe0116003cc4018bd346868ac62907ac1e1000ecd06889e14e229a8c06803e190600acd0f1a1b⟩,
⟨6714,0x359214008802a0142090038818408203701800a0030005,15,0x692405586fe0a0a5228d060488024017902f18c520f583c20d06889e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨1078,0x1b23d3783e41e40d806082a013e09004381c4060028,54,0xa3514532570598874d9a46088c39f44c480ab34a214142441a0c086c078089c148a18a41eb07841a0d113c31dc63b196932ba67b4cfd19e833ea67a4b3c976e19c20550d1d1a1e343629a8c5e987300766200d1a1a2b001e5958c06803e190631e0045802b⟩,
⟨1078,0xd91e9bc1f20f206c030415009004381c4060028,65,0x149511345b24c2d179f226858083a28dac2dd05988b3f85a20b5036dc74d9a461cfa0ac84c480ab34a201d02828488349802280e6043633ea67e8cf499e82cf25db8670811102a868e8047800f30e66200c5e9a34345631483d60f080076683444f165614e229a8c06803e19066878d0d8c7818ee31d8045802b⟩,
⟨139,0x6c8f4de0f907903601820a8048021c0e2028,31,0x15a82b1058908bc693850a885608e416ec4e58957126813b021b008b343c686c0079a3434561eb0784003b341a22785388a6a301a00f8641802b⟩,
⟨59,0x36460f907903601820a8048021c0e2028,55,0x3a4c3c5170b1d3667d425b19e933da3de8b5009ab1ee4616821c80d701561cec80f08570a0a27245c4893816a2522824414c003a00780d0581cc34182280045965614d4603401f07ac18a43c2001d96ae001e61ccc4018bd31f8644cd1a1a2b190600acd06889e⟩,
⟨62,0xd91e9bf3740f906c830415009004381c40c0041,42,0x75d87b92f1404d46b385e31b5833a46f28488064e01a40f500fa067434786708e081cfa5d84be917c42e1c68787550efd1f623f0cd0d8ff8011e003cc4018cd346868acd068e6014d459587818c83⟩,
⟨62,0x6c8c1f20d906082a01200870388180082028,22,0x1b11a1e1d4e3c0477f9438091030e4d059a0c114000f8047800f310068d0d15889e343a68644510e60⟩,
⟨139,0x1a6f07c83841b20a804801c40c200a,9,0x2900674338473e97612fc03c20d0f1a1b⟩,
⟨866,0xd91e68c1f20f207003641820a805001c40c20410140080022005,36,0x33f2691825b166a2980407837f176e1d363a28d248ce123121e1c3c280ab0e7603ec28284ec30e662f4c7e1a34345622787300c52343c686c4501a0c14d45958c068c83⟩,
⟨866,0x36460f907903041500a0048021c0e2028,62,0x572168904ae67a8cb31198218253108f00dac172a4094b35171430b4407828c976e1cfa169c2d1008006ac33848c4913829801444024011102a805c82f1848806c45ab800919340f58683444f1a1e343659585388a6a301a022c4501a0c18723c20c401a343456398001f003b011e003c641802b⟩,
⟨1078,0x28011808802a014209003881840b004101b80a0022005,13,0x1a3a016c13b03d61a0d113c6878d0d88a0341830e47840a71⟩,
⟨59,0x1b2307c83c81820a8048021c0e2028,31,0x39f48c49a4202a8178c244043606c429a8c06808b343c686c4501a0c18723c2001f0e600076023c0079873310062f4d1a1a2b190600acd06889e⟩,
⟨62,0xd91e9bc4ce0f90708360182099048821c0e2028,12,0x40c33844359400001e29a8b2b13322e1c3f0cd181a1c⟩,
⟨139,0xd91e9bc1f20e106c030416e0a004f825811c080038813c092030,11,0x65a4cf692bc084826706758d1e34563f0cd181a1c⟩,
⟨866,0xd91e9bc1f20f207083601a00c105b827c12208704001c40c0030,17,0x19ca1dc067b075e16682edc33840458dac1d7444e085d96ae26645c38d0f1a1b⟩,
⟨1078,0x1b23d3783e41e40e106c03401920c105b824410e060,11,0x3ba884b99ca333c67b0cf596682edc4294999170e⟩,
⟨5269,0x1b23d3783e41e40e106c03401820b705002741000710300140092030,19,0x2670bdf94a11b583bb47760eda339467b0cf4842434565c387e19a1e343668c0d0e0d1e⟩,
⟨5269,0xd91eb1f4df9ba07c83c81c20d8060824410e0710300104050021,44,0x28b85ed4448967224ee4c8093699ea32c66534ce419cb1db442f8a4f12951b58359c6758ce9292a081867087c4086c52583e0836213661e6c3d9800f34525958999170e1f866878d0d9a30343800f87818c83⟩,
⟨6714,0x375626712503e41c20d8050027c12c08e04081c4082030,8,0x32d24af0cf6902512ee317c5351656⟩,
⟨866,0x6c8f58fa6f07c83c81c20d8060827c1220870388180082030,11,0xd884d99a3a227042ecd149a2b2cac3c0c6419332⟩,
⟨6726,0x1bab13383e41e80f2070836018209104081c4082030,26,0xb80965e28d4510002d934826545378cfa99922cc859fcb7019e933d067b4812901e12ee317c62f0c8314d45958999170e⟩,
⟨6732,0xda86c8f53a1f807c83d01c20d8068030414008003901c40d00600248104060020,14,0xb330eec2f1a359c6748739084859e0d158a6a2cac3c0c641970e⟩,
⟨6736,0x66e828009e04e026010004101b80c0040018,8,0xe7c1c5036e86fe0b641790d068a71⟩,
⟨6738,0x19ba133850023009e04e026010004902080c0040005,11,0x1bf84be85890b440ac803d1a50022c68345388a6a⟩,
⟨6732,0x6c8f58fa6fcdd03e41e40e106c030413c09804881c40c004902080c0040005,29,0x17d50e705290a549a521dda3bb0ce519ec349826ccd2302061a3c68a4c4018bd346868ac5350f0319064cc8b870fc3343c686cd181a1c⟩,
⟨1078,0xd91e9bc1f20f207083601920c105b824410e060,2,0x21b135e⟩,
⟨866,0x1b23d63e9bf3740f907903841b00c104c024410e0710300104060020,8,0x34980d880078ce1086c59587818c83⟩,
⟨6732,0x1b50d91eb244ce1f807c83c81c20d806082a013e09804381c80e204901700b0050020,30,0x42b0b49341865a42f210f5026c39a85508f4c30364094c1897d02cf05a94b3916792d5c6200c9a1a34345600ac01d8a6a2cac5c38103000f⟩,
⟨6732,0x36a1b23d64899c1f20f207083601820ba05802a013e09804381c80e204901700b0050020,16,0x292c535895d199233da693089c14bc21765ab8641802b2cac4cc801d970e⟩,
⟨2889,0x6d43647ac913387e01f20f207083601820b00540280130072038812408202e01600a0040005,31,0x5b80a6b101e332429e85a488563418179009b0e6a15423d30c0d902515d260c4be816782d4a59c8b3c96ae310064d0d1a1a2b14d45958b870206⟩,
⟨6740,0x37afac9cd2027013003e01e00ec070032010007c030005,10,0xbb8dfe0146148c28d03b10cf216c808b188d⟩,
⟨6742,0x3647ac912507f03f41e00e006701f20e106c03041740b0054027813009103901c40c003e01e00e005c02c0140080030005,24,0x24ee4a50a528ed31134693ca69932a292c695050708560dfc68302f21a343456683444f0a6a2cac3c0c999170e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨62,0xd91e9bc1f20f207083601820a804381c40c0028,60,0x349e534ca4b06cb0a46215838006fe0b3a16241590e7d00f404d80889a56339467d4cf7199232c667b0cf499e833da2d24d2609c91396255c4eb893413fc0d886708436292a00f8d181a1e34383f0cd0d800f310068d0d15889e343a6864451165614e229a87818c8300564cc801d970e⟩,
⟨866,0x33a0100070830416e099048821c082021,3,0x1ed88680c83⟩,
⟨1060,0xda86c8f5921f807c83d01c20d8060828013e09d04b02381000710300124082030,25,0xe9b15463b087a60de5204a60c4a5204242cf05a94b3916792d5c64d0d1a1a2b14d45c38a5e16561e06320c68b8fc7⟩,
⟨2889,0x7e42000c105b828013e09d04b024411c021,9,0x5b28aa1ff095b199232d267a0cf694bc⟩,
⟨1060,0xd91eb243f00f907903841b00c1050027c13a09604702000e20600248104060005,5,0x424040c68c07dc8fc7⟩,
⟨5269,0x1ac8d4d84001c20d806082dc13e08703881800a2049,4,0x1b563ae86758de5⟩,
⟨1060,0x36460f907903841b00c1054021c0e206002480c0050021,63,0x620833986b1313619a41240857108615bc2c6032902f805f829f8a171f783d5c73a0fb934603dd44d209a5292a109003d001231666334c899a3434566874d0c88a214e229a83d007b30f44044400785f30bde17907b91679169244e03e19a0c0f681f101b108a0007c4cc801d96561e06320c015970e⟩,
⟨1651,0xda86c8c3f00f907083601820b704001c40a0030,9,0xf7513482694c899a3434563dc8b3c970e⟩,
⟨1060,0x1b2307c83c81c20d806082a010e07103000c0050021,42,0xbd9932021e843d46b3996332d235b0ce319cb1b583b5075d0de50ce668c07dc8fc7343c3380bb704242cf22d24a4b11380f861ed03e203620f662288b2b0f03190600ac999003b2e1c6830450003e⟩,
⟨3957,0x37579d013384001f20d8060826412208702080c0050020,9,0x7382cc8616886f886b317a68d05351656⟩,
⟨6732,0x3757a6e07c83841b00c1054028013e09804001c40c004101800a0040017,28,0x173c25a881294cd1d363bc0b3314a9203c215c5c4893812fa1cf82d385a232685958538970e341822803980a6a1e06320cc5e9a34⟩,
⟨6742,0x375626707c83841b00c1050027c12c08e02080fc048014,14,0xcb499ed257859e07e910250a6628405428b87346859585388a6a⟩,
⟨6742,0xd91e9b81f20e106c030415009f048821c0e206002080c0050020,49,0x9ac172625a86d6102519c0533474d935e26cc37947780eec2ccc52a480f0857171224e04be873e34ac01e803e02b234981cc0d1d113821766200c5e993434682288b2b0a7114d44cc808885e41eea5c387818c8334566830450000f⟩,
⟨6726,0xdd5899c1f20f2070836018209104081c4082030,4,0x30b44078d230c5e⟩,
⟨1060,0xd9183e41e40e106c03041500870388180060028,47,0x10cc6d6040a19c03a6c9af13661de03bb0b3314a9203c215c5c4893812fa1cf83981a4600f41c50165070034ac04442f20f750848003cc401893317a68d0d1588a22cac29c45350f03190600ac999003b2e1c6830450003e⟩,
⟨6743,0xdd5e7404ce24a08003e41b00c105d02c013209104380f8076028,15,0x1b38812901e0e005990365985a21a6437c868086b346829a8b2b1a0c⟩,
⟨6744,0x36479d013389281f20e106c030417409f04e024410e08003880f807803b01c00c4040019,36,0x170627a87dd8ba414f42d9c812901e2cf05b80b7185a729ac0ac8cc6835633da4ae482b86fa2d5c6200c9a1a34345629a8999170e13fc04440078728217652f089c1656⟩,
⟨6744,0x3647ac7ce8099c4940f907083601820ba04f824410e08003880f807803b01c00c4040019,23,0x19a43589a4f25784ad887a99f533dc6590cc7198d29ac5258d2c1138297842ecb570a6a2cac4cc8b8709fe⟩,
⟨62,0x6c8c1f20f207083601820a804381c40c0028,46,0xb34132c2edc3380d0f0dfe1c1e15a803d01270b120b2838001c534b004442f21a57141c1e6c4e489cb139e26ec4eb89fe08486830450003e2e1c4cc80079880346868acd0e9a19114400ecb2b0a7114d43c0c641802b⟩,
⟨1060,0x33a024a080038016e099048821c082021,6,0x36606cb0e00434086a9a0c⟩,
⟨6744,0x1bd7d6469b84940f206c030417c0b805b82c01500a004f826412208703e80e8060028,25,0x85712d606b844d8d66252851543d186f8256c43d482c10bb0e50003cd0c88a211406590ca9194b32aa486c8519136⟩,
⟨6745,0x1b23d646a6f3a019007e030413a099048821c10007f03901c4092030,8,0x252a35982408ce91bca269c68b850f⟩,
⟨6744,0x3647ac8d37099c1f20f207003601820b0054026410e07203880c0050021,46,0x3900aa31b563d3088010e32edc3380d2c86cb0d981c00d2c0a7a204a4078b8a8c822e281090b57193434322288d0f1a0c34603ee4ca599552436428c89b097733da4c4423908a03468320c0158a6a0a1e00ecb2b1a2b⟩,
⟨6744,0x1b23d6469b84ce0f907903801b00c105802a013208703901c4060028,9,0x73b1eea6960d158c83005600ec53508a0⟩,
⟨62,0x36460f907903601820a804381c40c0028,29,0xa7a204a4078b8a971434ae272c4dd89d734b011602f21a0c11403a9c77f8efd0c5a00f8d159a1d34322288287803b14d43c0c641802b⟩,
⟨6743,0xd6483e41c20d906082dc13e09d048823810e060,18,0x93b929832be50fccb28ec228ac43d4a6514a40ee65ab8999170e2fa452f089c1496⟩,
⟨6744,0x1ac8d4d84001c20c105b827c13a08703881800a2049,7,0x3aeca4f0dab1acc33ac6748de5⟩,
⟨6745,0x3647a6dce803e41c20d9060824410e0710300104060021,50,0x93b929832be50fc761196528ac529487a94ca1cd439d06fb031c010e69600a8807a19c06878d2b9496227052f03e185e40f680714d0616ae011e003cc4018cd346868acd0e9a1914d459587818c831cc04cc8b8717c42fa450e0bb087b3⟩,
⟨879,0x1a6fcd105202000e106d8340140098048821c10007103401800b00550248104060021,21,0x19c9335e3bbc6d0979b217c359c6d60cbd19d20c9ca52815706de01e83e185e4011e686c0f5000f⟩,
⟨6746,0xdd583841ba0db02c0154092005,6,0x70c901e03ea5fb87499a34⟩,
⟨6747,0x4001c20dc06d83401820b704f824410e060,6,0x76114ca227052f085d9332⟩,
⟨6748,0x67442000e106e036c1a00c105f82a013a0910470180082028,18,0xa3d8eef24ee6724caf994b329249b494a089a2bf0596c63e16561e06320c9991496⟩,
⟨470,0x3647ac7d37899c2000e106e036c17c0bc05d828013a09104001c40c004902080f8060005,20,0x1ace260894a97f02f363a6c93b8eef32c46728a23164903ac51707d9165634363f0c4d99a29⟩,
⟨470,0x1b23ce884001c20dc06d830415009d04882380e206002c012408804101800a0042005,32,0x1b580c9cbcd83561dde47fcce5194c33221ff044881d634b86334d1a1a2b2cac3c0c64193320f44686c4d99a1d343222883d99a291a2e3f0c4501496⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨470,0x36460f907083641820a8048821c0e206002080c0050021,50,0x4d00f312cd236ec387898f19d636b085f01d60dfc1f04d2d9a5a06de07a87040d17343c26cc6708eaa1f86686c4501a590f441ecc7fc000f34526334c899a3434563ec844f1a1d34322288b2b0f0319063980999170e2f885f48a1c1761⟩,
⟨879,0xd36e68828011807c83841b20c104f824410e0710300104060020,21,0x97d34ae3184d0f0ce019c8168809a851102221790007965614e229a87818c831cc050e0bb090bb⟩,
⟨879,0xdd5ed3c1f20e106c830415009f048821c0e206002080c0050020,28,0x34b669684d98e0818c268786708eaa34362280d06036f1ff0003cc4018bd34686874d0c88a22cac3c0c6418e602e1c5f10be91761⟩,
⟨470,0x1b2307c83841b20c1054024410e0710300104060028,63,0x66a4cfb8d582e045dcc94a8dac1ef4359c67589b0133426944b510252cd2407842b0b8912701cf838a06fe34b426cc3981a500bc8382063081351a2e68786708eaa1f86686c45001c506de07587fc000f34526200c5e9913346868ac44f1a1d34322288b2b0a7114d43c0c6418e602f885f48a1c1761⟩,
⟨879,0xd36e68849411807c83841b20c105d02c013e0910438180070020,17,0x1a1e34ae338082b81350ed017900078a6a2cac3c0c73013322e1c50e0bb090bb⟩,
⟨879,0x1bab12503e41c20d906082e81600a804f824410e06001e00e0050020,34,0x9b20d6734b60580d2d05b234ae382009a9a1e19c23aa8d0d88a034180dbc85d8ff8001e6200c469a341144683444f0a6a2cac3c0c730170e2f885f48a1c1761⟩,
⟨1807,0x353a14807083441220680338160092005,5,0xcab1b5807c89b30de5⟩,
⟨114,0xce884001c20dc06d83401900c105c02c015009d048823810e0640300160082028,16,0xe45e6c1ab12951dde47fc85919ca32986644a6b1a5c001e4cc84501496⟩,
⟨114,0xd9183e41c20d906082a01220870388180082028,53,0x1f2195633ac6d610be00e41c3cd2a0f310dfc06fcd2d05e41c1004d468b9a1e141c33847550fc33436215845001c506de1e6c4e489cb12ae275c49a09fe03ac5d84a1c17d22f885c387fc16ae001e6200c669a343456683444f0a7114d43c0c6418e60⟩,
⟨470,0x69b81f20d906b83401820be05b828013e091047023010e028,13,0x119c2c9242a844911eb2164652ccc2196732cc43c4be89674⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<106 then (if page<53 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then 0x8a01100218041007e00f401e003a007200e001b8036006a00d00198032006200c0017802e005800a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0x11202200438086010a020c0410081010001fc03f007d00f801ec03d007900f001dc03b007500e801cc038807000de01b8036806c00d601a8034806800ce0198032806400c60188030806000be017802e805c00b4016402c005700aa0150029805200a20140027804e009a0130025804a009201200238046 else 0x18c031406200c30184030406000bf017c02f405e00bb017402e405c00b734a202d805a80b4016602c805880b0015e02b805680ac348402ac05500a90150029c05300a50148028c05100a10140027c04f009d0138026c04d00990130025c1ea8096012a0250d25809301240244048008f011c0234046008a)) else (if page<4 then 0x20a041008181020202040007f80fe01fa03f007d80fa01f203e007b80f601ea03d007980f201e203c007780ee01da03b007580ea01d203a0d1c00e701cc039407200e301c4038407000de01ba037006d80da01b20ad8d2680d801ae035406a00d301a4034406800cf019c033406600cb0194032406400c7 else (if page<5 then 0x28004fc09f013d027804ec09d0139027004dc09b0135026804cc4c18132026204c0097812e025a04b0095812a025204a00938126024a04900919a4e34aa04880908120023e695008f0c01023a047008d811a0232046008b8116022a0450089811202220440087810e021a0430085810a021204200838106 else 0x2fc05f40be017b02f405e40bc017702ec05d40ba017302e405c4d29017002de02100b7016d02d605a8d24016902d0059c0b3016502c8058c0b1016102c0057c0af015d02b8056c0ad015802ae05580aa815402a605480a88150029e05380a6814c029605280a48148028e05180a283600288050c0a10141))) else (if page<9 then (if page<7 then 0x36c06d40da01b3036406c40d801af035c06b40d6019802b22f909c49a3e282206acd1d81aa347806a40d401a7034c68f40d201a3034406840d0019f347e06780ce819c033606680cc8197032c06540ca0193032406440c8018f031c06340c6018b031406240c40187030c06140c20183030406040c0017f else (if page<8 then 0x3ee696815181f603ea07d00f981f203e207c00f781ee03da07b00f581ea03d207a00f381e603ca07880f081e003be07780ee81dc03b607680ec81d803ae07540ea01d303a407440e801cf039c07340e601cb039407240e401c7038c07140e201c3038407040e001bf037c06f40de01bb037406e40dc01b7 else 0x46808cc1190231046008bc117022d045808ac11502290450089c11302250448088c11102210440087c10f021d0438086c10d02190430085c0f18bba042c085410a021304240840107820e041a0830105820a041208201038206040a08101018202040208000ff81fe346e07f438781fc03f607e80fc81f8)) else (if page<11 then (if page<10 then 0x4e809cc139027104e009bc137026d04d809ac135026904d0099c133026504c8098c131026104c0097c12f025d04b8096c12d025904b0095c12b025504a8094c129025104a0093c127024d0498092c12502490490091c12302450488090c1210241048008fc11f023d047808ec11d0239047008dc11b0235 else 0x5660ac815882b0055e0ab815682ac05560aa815482a8054e0a9815282a405440a84150029f03c80a7814e829c05360a6814c8298052e0a5814a829405260a48148829001ac0a3c147028d05180a2c145028905100a1c143028505080a0c1410281050009fc13f027d04f809ec13d027904f009dc13b0275) else (if page<12 then 0x5e80bcc17902f105e00bbc17702ed05d80bac17502e905d00b9c17302e505c80b8c17102e105c00b7c16f02dd05b80b6c16d02d905b00b5c16b02d505a80b4c16902d105a00b3c16702cd05980b2c16502c905900b1c16302c505880b0c16102c105800afc15f02bd05780aec15d02b905700adc15a82b4 else 0x6680ccc199033106600cbc197032d06580cac195032906500c9c193032506480c8c191032106400c7c18f031d06380c6c18d031906300c5c18b031506280c4c189031106200c3c187030d06180c2c185030906100c1c183030506080c0c181030106000bfc17f02fd05f80bec17d02f905f00bdc17b02f5)))) else (if page<19 then (if page<16 then (if page<14 then 0x6ec0dd41b9837230c20dc41b8036e06da0db01b5836a06d20da01b3836606ca0d901b1836106be0d781ae835c06b60d681ac835806e80d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a5034906900d1c1a3034506880d0c1a1034106800cfc19f033d06780cec19d033906700cdc19b0335 else (if page<15 then 0x76e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398072e0e581ca839407260e481c88390071c0e341c6038b07140e241c40387070c0e141c2038307040e041c0037f06fc0df41be037b06f40de41bc0377 else 0x7f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e107c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c407860f081e083c0077e0ef81de83bc07760ee81dc83b8)) else (if page<17 then 0x87010dc21a8434349410cc2190431086010bc217042d085810ac21504290850109c21304253492108c21104210840107c20f041d0838106c20d04190830105c20b04150828104c20904110820103c207040d0818102c20504090810101c20304050808100c201040108000ffc1ff03fd07f80fec1fd03f9 else (if page<18 then 0x8f011dc23b047508e811cc239047108e011bc237046d08d811ac235046908d0119c233046508c8118c231046108c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229045108a0113c227044d0898112c22504490890111c22304450888110c2210441088010fc21f043d087810ec21d0439 else 0x97012dc25b04b5096812cc25904b1096012bc25704ad095812ac25504a90950129c25304a50948128c25104a10940127c24f049d0938126c24d04990930125cd1a8496092a125024984910920123c247048d0918122c24504890910121c24304850908120c2410481090011fc23f047d08f811ec23d0479))) else (if page<22 then (if page<20 then 0x9f013dc27b04f509e813cc27904f109e013bc27704ed09d813ac27504e909d0139c27304e509c8138c27104e100ac138026f84de09ba137026d84da09b2136026b04d509a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c50988130c26104c1098012fc25f04bd097812ec25d04b9 else (if page<21 then 0xa6e14d829a85340a6614c829885300a5e14b8296852c0a5614a829485280a4e149829285240a46148829085200a3e147828e851c0a36146828c85180a2e145828a85140a26144828885100a1e1438286850c0ee0142c28505090a10141c28305050a08140c28105010a0013fc27f04fd09f813ec27d04f9 else 0xaf015dc2bb05750ae815cc2b905710ae015bc2b7056d0ad815ac2b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2ab05550aa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a105410a8014fc29f053d0a7614e829c8538)) else (if page<24 then (if page<23 then 0xb6c16d42da1a500b6616c82d885b00b5e16b82d685ac0b5616a82d485a80b4e16982d285a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca85940b261648d2605910b20163c2c7058d0b18162c2c505890b10161c2c305850b08160c2c105810b0015fc2bf057d0af815ec2bd0579 else 0xbe817cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dd0bb8176c2ed05d90bb0175c2eb05d50ba8174c2e905d10a78173c0b605ce0b9a17302e585ca0b9217202e385c60b8a690c2e205c30b8417042e005bf0b7c16f42de05bb0b7416e42dc05b7) else (if page<25 then 0xc6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a031386260c4a189031186220c42188030f861e0c3a187030d861a0c32186030b86160c2a185030986120c221840307860e0c1a1830305860a0c12182030386060c0a181030186020c0218002ff05fd0bf817ec2fd05f90bf017dc2fb05f5 else 0xcec19d433a06720ce219c0337866e0cda19b0335866a0cd219a033386660cca199033186620cc2198032f865e0cba197032d865a0cb2196032b86560caa195032986520ca21940327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863e0c7a18f031d863a0c7218e031b8636))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then 0xd681acc3591a470d621ac035786ae0d5a1ab035586aa0d521aa035386a60d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d321a6034b86960d2a1a5034986920d221a40347868e0d1a1a30345868a0d121a2034386860d0a1a10d1c86830d041a04340067f0cfc19f433e067b0cf419e433c0677 else (if page<28 then 0xde81bcc37906f10de01bbc37706ed0dd81bac37506e90dd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd0d981b2c36506c90d901b1c36306c50d881b0c36106c10d801afc35f06bd0d781aec35d06b90d701adc35b06b5 else 0xe661cc839887300e5e1cb8396872c0e561ca87ba9a560e521ca039387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a0e321c6038b87160e2a1c5038987120e221c40387070d0e181c2c38507090e101c1c38307050e081c0c38107010e001bfc37f06fd0df81bec37d06f90df01bdc37b06f5)) else (if page<30 then 0xeec1dd43ba076f0edc1db43b6076b0ed41da43b407670ecc1d943b207630ec41d843b0075f0ebc1d743ae075b0eb41d643ac09890eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd839a8734 else (if page<31 then 0x5a1ed03d987b20f621ec03d787ae0f5a1eb03d587aa176a1dc43d487a80f4e1e983d287a40f441e843d0079f0f3c1e743ce079b0f341e643cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c6078b0f141e243c407870f0c1e143c207830f041e043c0077f0efc1df43be077b0ef41de43bc0777 else 0xfe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c3e107c10f801efc3df07bd0f7826c43dd87ba0f721ee03db85d00f6c10901b107b5))) else (if page<35 then (if page<33 then 0x106020bc417082d105820ac41508291050209c4130825104820884108820103e207840e881c1036206840c8818102e205840a8814102620484088810101e2038406880c101620284048808100e201840288041006200840088000ffe1ff83fe87fc0ff61fe83fc87f80fee1fd83fa87f40fe61fc83f88b49 else (if page<34 then 0x10e221c0437886e10da21b0435886a10d221a0433886610ca2190431886210c2217c42f085d10b8216c42d085910b0215c42b085510a8214c429085110a0213c427084d1098212c42508491090211c42308451088210c4210841108020fc41f083d107820ec41d0839107020dc41b0835106820cc4190831 else 0x115a22b045588aa115222a045388a6114a229045188a21142228044f889e113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a0758442088300762208440888010fe00f843f087d10f821ec43d087910f001c843b887610ea21d04398872)) else (if page<37 then (if page<36 then 0x11d623a847488e811ce239847288e411c6238847088e011be237846e88dc11b6236846c88d811ae235846a88d411a6234846888d0119e233846688cc1196232846488c8118e231846288c41186230846088c0117e22f845e88bc117622e845c88b8116e22d824908b5116822cc45908b11160208c45788ae else 0x125624a84948928124e24984928924124624884908920123e247848e891c1236246848c8918122e245848a8914122624484888910121e2438486890c121624284848908120e2418482890412062408480890011fe23f847e88fc11f623e847c88f811ee23d847a88f411e623c847888f011de23b847688ec) else (if page<38 then 0x12d625a84b4896812ce25984b2896412c625884b0896012be25784ae895c12b625684ac895812ae25584aa895412a625484a88950129e25384a6894c129625284a48948128e25184a28944128625084a08940127e24f849e893c127624e849c8938126e24d849a8934126624c84988930125e24b8496892c else 0x135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131c2634045898c131626284c40040348c68e84c38986130a26104c0898012fe25f84be897c12f625e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c)))) else (if page<46 then (if page<42 then (if page<40 then 0x13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7136c26d44da09b3136426c04d789ae0ce626b44d609ab else (if page<41 then 0x145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b1434286450c0a17142c285450a0a13142428445080a0f141c28345060a0b141428245040a07140c28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc27b44f609eb else 0x14d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b02f0c52b8a5614aa29505290a5114a0293c5270a4d1498292c52501a5149229205238a46148a29105218a421482694c5200a3f147c28f451e0a3b147428e451c0a37146c28d451a0a33146428c45180a2f145c28b45160a2b)) else (if page<44 then (if page<43 then 0x154e2a985528aa415462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a90151e2a385468a8c15162a285448a88150e2a185428a8415062a085408a8014fe29f853e8a7c349e29ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac5350a69 else 0x15ce2b985728ae415c62b885708ae015be2b7856e8adc15b62b6856c8ad815ae2b5856a8ad415a62b485688ad0159e2b385668acc15962b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8) else (if page<45 then 0x164e2c985928b2416462c885908b20163e2c7858e8b1c16362c6858c8b18162e2c5858a8b1416262c485888b10161e2c385868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e8afc15f62be857c8af815ee2bd857a8af415e62bc85788af015de2bb85768aec15d62ba85748ae8 else 0x16d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d3c5a70b4d16982d2c5a50b48168e2d185a28b4416862d085a08b40167e2cf859e8b3c16762ce859c8b38166e2cd859a8b3416662cc85988b30165e2cb85968b2c16562ca85948b28))) else (if page<49 then (if page<47 then 0x17502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b69 else (if page<48 then 0x17d42fa45f40be717cc2f945f18be217c22f805ef8bde17ba2f705ed8bda17b22f605eb804217ac2f545ea0bd327ac2f485e88bd0179e2f385e68bcc17962f285e48bc8178e2f185e2802b17882f085e08bc0177e2ef85de8bbc17762ee45dc0bb717682ecc5d90bb117602ebc5d70bad17582eac5d50ba9 else 0x185630a86148c28184e30986128c24184630886108c20183e307860e8c1c1836306860c8c18182e305860a8c14182630486088c10181e30386068c0c181630286048c08180e30186028c04180630086000bff17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef2bf62fb45f60beb)) else (if page<51 then (if page<50 then 0x18d831ac6350c6918d0319c6330c6518c8318c6310c6018be317862e8c5c18b6316862c8c5818ae315862a8c5418a631486288c50189e31386268c4c189631286248c48188e31186228c44188631086208c40187e30f861e8c3c187630e861c8c38186e30d861a8c34186630c86188c30185e30b86168c2c else 0x195832ac6550ca91950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324c6490c911920323c6470c8d1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c7918f031dc63b0c7518e831cc6390c7118e031bc6370c6d) else (if page<52 then 0x19d633a86748ce819ce3398672918919c8338c6710ce119c0337c66f0cdd19b8336c66d0cd919b0335c66b0cd519a8334c6690cd119a0333c6670ccd1998332c6650cc91990331c6630cc51988330c6610cc1198032fc65f0cbd197832ec65d0cb9197032dc65b0cb5196832cc6590cb1196032bc6570cad else 0x1a5234a06938d261a4a34906918d221a42348068f8d1e1a3a347068d8d1a1a32346068b8d161a2a34506898d121a2234406878d0e1a1a34306858d0a1a1234206838d061a0a34106818d021a02340067f8cfe19fa33f067d8cfa19f233e067b8cf619ea33d06798cf219e233c06778cee292a69606768cec)))))) else (if page<79 then (if page<66 then (if page<59 then (if page<56 then (if page<54 then 0x1ad435a46b40d671acc35946b20d631ac435846b00d5f1abc35746ae0d5b1ab435646ac0d571aac35546aa0d521aa235406a78d4e1a9a35306a58d4a1a9235206a38d461a8a35106a18d421a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b06958d2a else (if page<55 then 0x1b5436a46d40da71b4c36946d20da31b4436846d00d9f1b3c36746ce0d9b1b3436646cc0d971b2c36546ca0d931b2436446c80d8f1b1c36346c60d8b1b1436246c40d871b0c36146c20d831b0436046c00d7f1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d731ae435c46b80d6f1adc35b46b60d6b else 0x1bd437a46f40de71bcc37946f20de31bc437846f00ddf1bbc37746ee0ddb1bb437646ec0dd71bac37546ea0dd31ba437446e80dcf1b9c37346e60dcb1b9437246e40dc71b8c37146e20dc31b8437046e00dbf1b7c36f46de0dbb1b7436e46dc0db71b6c36d46da0db31b6436c46d80daf1b5c36b46d60dab)) else (if page<57 then 0x1c5438a47140e271c4c38947120e231c4438847100e1f1c3c387470e0e1b1c34386470c0e171c2c385470a0e131c2438447080e0f1c1c38347060e0b1c1438247040e071c0c38147020e031c0438047000dff1bfc37f46fe0dfb1bf437e46fc0df71bec37d46fa0df31be437c46f80def1bdc37b46f60deb else (if page<58 then 0x1cd439a47340e671ccc39947320e631cc439847300e5f1cbc397472e0e5b1cb4396472c0e571cac395472a0e531ca439447280e4f1c9c39347260e4b1c9439247240e471c8c39147220e431c8439047200e3f1c7c38f471e0e3b1c7438e471c0e371c6c38d471a0e331c6438c47180e2f1c5c38b47160e2b else 0x1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e931d243a447480e8f1d1c3a347460e8b1d143a247440e871d0c3a147420e831d043a047400e7f1cfc39f473e0e7b1cf439e473c0e771cec39d473a0e731ce439c47380e6f1cdc39b47360e6b))) else (if page<62 then (if page<60 then 0x1dce3b987728ee41dc63b887708ee01dbe3b7876e8edc1db63b6876c8ed81dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb1d943b247640ec71d8c2fb81c78ec51d883b0c7610ec11d803afc75f0ebd1d783aec75d0eb91d703adc75b04361d6a696c75a0eb31d643ac47580eaf1d5c3ab47560eab else (if page<61 then 0x1e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c047800eff1dfc3bf477e0efb1df41dcc77c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee8 else 0x1ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f431e843d047a00f3f1e7c3cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f27)) else (if page<64 then (if page<63 then 0x1f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f881f0e3e187c28f841f063e087c08f801efe3df87be8f7c1ef63de87bc8f781eee3dd87ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f67 else 0x1fce3f987f28fe41fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc41f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa8) else (if page<65 then 0x204e40988129024204640888109020203e407880e901c2036406880c9018202e405880a9014202640488089010201e4038806900c201640288049008200e401880290042006400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe8 else 0x20ce4198832906420c64188830906020be417882e905c20b6416882c905820ae415882a905420a641488289050209e4138826904c209641288249048208e41188229044208641088209040207e40f881e903c207640e881c9038206e40d881a9034206640c88189030205e40b8816902c205640a88149028)))) else (if page<72 then (if page<69 then (if page<67 then 0x214e429885290a42146428885090a0213e427884e909c2136426884c9098212e425884a9094212642488489090211e4238846908c211642288449088210e4218842908421064208840908020fe41f883e907c20f641e883c907820ee41d883a907420e641c8838907020de41b8836906c20d641a88349068 else (if page<68 then 0x21ca439087190e221c2438086f90de21ba437086d90da01be436486c10d721ac435486a10d321a4434486810cf219c433486610cb2194432486410c7218c431486210c32184430486010bf217c42f485e10bb217442e485c10b7216c42d43d190b4216642c885890b0215e42b885690ac215642a885490a8 else 0x2248448c89111212240447c88f111d2238446c88d11192230445c88b11152228444c88911112220443c887110d2218442c88511092210441c88311052208440c8811101220043fc87f10fd21f8690487d90fa21f243e087b90f621ea43d087990f221e243c087790ee21da43b087590ea21d243a087390e6)) else (if page<70 then 0x22c608448b1116122c0457c8af115d22b8456c8ad115922b0455c8ab115522a8454c8a9115122a0453c8a7114d2298452c8a511492290451c8a311452288450c8a11141228044fc89f113d227844ec89d1139227044dc89b1135226844cc8991131226044bc897112d225844ac89511292250449c8931125 else (if page<71 then 0x234446848d0119f233c46748ce119b233446648cc11971dae46588ca919423264648d2291912320463c8c7118d2318462c8c51188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b29164 else 0x23c447848f011df23bc47748ee11db23b447648ec11d723ac47548ea11d323a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3238447048e011bf237c46f48de11bb237446e48dc11b7236c46d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3))) else (if page<75 then (if page<73 then 0x2442488090f921e243a487090d921a2432486090b9216242a4850909921224224840907920e241a6910906120b241448249041207240c481490212032404480490011ff23fc47f48fe11fb23f447e48fc11f723ec47d48fa11f323e447c48f811ef23dc47b48f611eb23d447a48f411e723cc47948f211e3 else (if page<74 then 0x24c2498092f925e24ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a249249209239246248a491092192422482490091f923e247a48f091d923a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a48909119222 else 0x25424a8094f929e253a4a7094d929a25324a6094b9296252a4a50949929225224a40947928e251a4a30945928a25124a209439286250a4a10941928225024a0093f927e24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e24da49b0935926a24d249a0933926624ca49909319262)) else (if page<77 then (if page<76 then 0x25c24b8096f92de25ba4b7096d92da25b24b6096b92d625aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae255a4ab095592aa25524aa095392a6254a4a9095192a2 else 0x26424c8098f931e263a4c7098d931a26324c6098b9316262a4c50989931226224c40987930e261a4c30985930a26124c209839306260a4c10981930226024c0097f92fe25fa4bf097d92fa25f24be097b92f625ea4bd097992f225e24bc097792ee25da4bb097592ea25d24ba097392e625ca4b9097192e2) else (if page<78 then 0x26be4d789ae935c26b64d689ac935826ae4d589aa9354176c4d4c9a9135126a04d3c02d934e269a4d309a5934a26924d209a39346268a4d109a1934226824d0099f933e267a4cf099d933a26724ce099b9336266a4cd0999933226624cc0997932e265a4cb0995932a26524ca09939326264a4c909919322 else 0x27404e7c9cf139d27384e6c9cd139927304e5c9cb139527284e4c9c9139127204e3c9c7138d27184e2c9c51388270e4e189c2938427064e089c0938026fe4df89be937c26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b2936426c64d889b09360))))) else (if page<92 then (if page<85 then (if page<82 then (if page<80 then 0x27c24f809ef93de27ba4f709ed93da27b24f609eb93d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c527884f0c9e113c127804efc9df13bd27784eec9dd13b927704edc9db13b527684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a1 else (if page<81 then 0x28445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee27da4fb09f593ea27d24fa09f393e627ca4f909f193e2 else 0x28c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a1dc8a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a121423)) else (if page<83 then 0x29445284a50149f293c5274a4e149b29345264a4c1497292c5250a49949229225240a47948e291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a319462 else (if page<84 then 0x29c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f02ff94bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a3 else 0x2a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8294ca7194e2))) else (if page<88 then (if page<86 then 0x2ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca911521 else (if page<87 then 0x2b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab11561 else 0x2bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a1)) else (if page<90 then (if page<89 then 0x2c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496081aa668d8b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e1 else 0x2cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b109620) else (if page<91 then 0x2d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b309660 else 0x2dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a0)))) else (if page<99 then (if page<95 then (if page<93 then 0x2e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5b88b8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7096e0 else (if page<94 then 0x34805d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b909720 else 0x2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f)) else (if page<97 then (if page<96 then 0x2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f else 0x3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc0135c43017df) else (if page<98 then 0x30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d else 0x313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c0617cc2f185d))) else (if page<102 then (if page<100 then 0x31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e else (if page<101 then 0x323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de else 0x32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e)) else (if page<104 then (if page<103 then 0x333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e else 0x33ba6770ced99da33b26760ceb99d633aa6750ce999d233a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e) else (if page<105 then 0x343a6870d0d9a1a34326860d0b9a16342a6850d099a1234226840d079a0e341a6830d059a0a34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de else 0x68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6592 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6656 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6720 : ∀ i : Fin 23, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6743) : wantedMask i=outRhs i := by
  by_cases hh53 : i<3392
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
      · by_cases hh46 : i<2944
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
          · by_cases hh44 : i<2816
            · by_cases hh43 : i<2752
              · have h := outPg2688 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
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
        · by_cases hh49 : i<3136
          · by_cases hh47 : i<3008
            · have h := outPg2944 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · by_cases hh48 : i<3072
              · have h := outPg3008 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := outPg3072 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
          · by_cases hh51 : i<3264
            · by_cases hh50 : i<3200
              · have h := outPg3136 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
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
  · by_cases hh79 : i<5056
    · by_cases hh66 : i<4224
      · by_cases hh59 : i<3776
        · by_cases hh56 : i<3584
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
        · by_cases hh62 : i<3968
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
          · by_cases hh64 : i<4096
            · by_cases hh63 : i<4032
              · have h := outPg3968 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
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
      · by_cases hh72 : i<4608
        · by_cases hh69 : i<4416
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
        · by_cases hh75 : i<4800
          · by_cases hh73 : i<4672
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
          · by_cases hh77 : i<4928
            · by_cases hh76 : i<4864
              · have h := outPg4800 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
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
    · by_cases hh92 : i<5888
      · by_cases hh85 : i<5440
        · by_cases hh82 : i<5248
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
        · by_cases hh88 : i<5632
          · by_cases hh86 : i<5504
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
          · by_cases hh90 : i<5760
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
              · have h := outPg5824 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
      · by_cases hh99 : i<6336
        · by_cases hh95 : i<6080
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
          · by_cases hh97 : i<6208
            · by_cases hh96 : i<6144
              · have h := outPg6080 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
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
        · by_cases hh102 : i<6528
          · by_cases hh100 : i<6400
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
          · by_cases hh104 : i<6656
            · by_cases hh103 : i<6592
              · have h := outPg6528 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := outPg6592 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
            · by_cases hh105 : i<6720
              · have h := outPg6656 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · have h := outPg6720 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6709, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank60836) j)) : ∀ i<6743, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
