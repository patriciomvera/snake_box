import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
    let pair : Nat × Nat := if page<108 then (if page<54 then (if page<27 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then (0x1b331a101fc0321204311100807380c032f8501eb04400c307f090107201f0c0303c0082418040301e32d2f32fb0208018620090809160c0303c008291304032d32cf020238446012020807290c04019d5b2eab02bb552b4020080501c3041910040401f630b61a1601901a160f11090601f630e601c0160a09070f0803019d5b30e6018040160a10010e0a035b30fd03d9111403081113090436f21c25030503c520020518031d0704043a01f40c01900e380a0709030a0402e933c6710704040801020c0a031b02a201d920010f040b0803048632a9640a0c0614070432a60304190c050b070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050303b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d06032d329401cd01c007110f100803070710140e0301b55b34ed1112130b0d080302bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c030905011868601807090305073f01050c01308801841f1805010218215f210711040e0137a401025b200183051305020402040300,611) else (if page<2 then (0x328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e070301cf140d030531b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e01001070707032d33d901e007090906070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf051c010e11300b0236d7032404282506023484671040392f060333c609073048070a070b0d120e0c0304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a40200704028f01cc31d21d192a06082f2011100c0301cc30b6301f30102110300f050410080e03715b30e61f30102140200907180c0203b1030809270503070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d031507022d338b1003040810180810111018283004141102018732e718686018070908072e130c02028d432eac02eb064238080f111f0b03019c31e128561107020f08210a0401c0201807040302b3019f2139040402b301c0201906050336e31c031127020211080231880c2f202040201118090301f731b50c100102030801102003020509020c10301f1110081018022f32ff55018b100807320f090203c4041c19040303c8041c09100c03050800,610) else (0x49d2ef003ac022a38031e0803028f2d33c60c0401a10604378a09200304180d04081d0b060301b632f5306e3a0504019f2138030433b101b7071921050401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803378a010603c0010603bc042510040331863b040801991c0c030c0901049d43319620206603011707090b0c0101c020100f04030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f100c050208010231c604172107018806033c01031c01030c01032f8502b301e11e080408070136e6052b1421050203db2fb103a310542018070201bb061a24040333ad01cf111c03110602110e050c140b0d070231880180043d3b080c070230a40482120e15050333ad01cf111c03050401e32d339b0f090c010b204f200908100102090812021b02bb1601b119100f07035b33ab5b680315101408040f151b03061806052d592d30d102e91008490f09270a0710030c100330fa01b60c36070901060809030a09080305039b3a080715030507080106010133d973450107071f070230da38780828071107190904049d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f0702019d31a801e802080707090f09031c0f140d07080705080133c618474004023c0102039d300c032404050700,581))) else (if page<4 then (0x18903ab30fe780708190f080a260b0203aa30dc1201801e08171107090f0b0601052110023192743b1804042ffd01f90f09100f060432c51b03cd0214100807191f0a0236e605300f1c050233fb300801c7040301af0848030301cf210b042005035a33de205137050434a601b730030401c027020431e121380718081807035b019d329b7c040401f83291473f040401b5019d32d8073811060301b5019d32df38030e060308130908040332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040402a338284f41050501c03008030401c1300707040336f22d0b0418050238019f09100f0505018732ff38019f09110e0821090331861f1c0401a1050431861c031c09080f0306081040241c0e03019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a1708032f8502bb01c106191006036001900f0918200605262f2b3d1008081b06010502010f0e0302bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050301c0011f030501c10619030502e9019d32d11f110f07030710010e0c02019f1c44030334e82002042d018834a50183110709170804019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c03040301e11c02041c0e1b010205033a03d61a02010c060201fc030309040204b52ebc1c03a90188050301c11628030332c202e901bd022605032eef02b33d0183201f080c050900,578) else (if page<5 then (0x1c0011f18040436e3380505120106070204872f8503ea0c38050336f60c142404032d3488716c020a070c0803028e34e8072218030603028e34e82021010204070237820c2c0202050236ff201803030114070101f931881f1c044537070402a5328804082f202907022f9002f8041f14240f1a080231884f350704311b2108035b32b7442e024c0206070a070709020607090f201b1e150331880180043706050631880180043c011f011b08130a0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f08092208020601900a060107010612210a02318a01800858180a0602328a5d030117010207080201db100e01020304070201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201e32fda01c4040810030c1009380206083017080a0710010b1602623707071a1a02040121020f0c010201f72f8502b3206001870702319368184057050232f7080f41073f4907022d2f33f1026319060401a70a0707020f060334b30198020535b219010e040301e0100b0404032d32cf01806022050433d1700c060138060232d10180700c0606060301d709100f0533060231863b0410018c050301a01818030433ef0f020634e24f011904052d5a34ce1807020f083009025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0a100f11090334a93741080709100f0809270c050d00,648) else (0x38c0441060e07060236da250335040303ad0403082d050301c708111c04033191247428251a0a070808030b0201bb061a22040301bb061f1d0218060133d160100309062f070236de241a03140916070101c0201c0304039538040612030315080131b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b0090718081117080236d70711112e05032d33fb01b7030533fb420273040533f930018601300504182018030301c0012003043696010810570a4f270a0e070334b3774903042d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a2003040187339d021c124e041b070a190b04019f30020501b718020533b101be11030501c00f1217040336de24190a12050304b52ebb03a62504182a021311100b0302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b3704180614050a00,526)))) else (if page<9 then (if page<7 then (0x31d601ea6901af040402a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030432fd28580827050433df01f8020501c01f020501885b34ed0208070811080330fc019008292f050402850804032d050403860d010219060707052d33b1280201c60f2404110904048631d97b0507370208080302e9019d32e0091b0c07020107070b0202a301af301a040331a93001873a04042d33f901df12080624070101892c31bb03bf0c0427091206010608110823100101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e0703028f2d33cf67090c0606090301130c0236da28020603a024020636fa081904060e1f0701318604374504082f202109022d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064005042f01f630df18010d1120050c073021210e0331850185241802021c0401170a022ed302a7287a0204183708110a03019d5b30e672020c2f180f0a0a0302a52fc201c41c1f0938040408301f09080e0302eb33ec03300c0a0604049d329c0204081f28110107100b02318a018040200f05035c02fd31d9780f19170a0e0903328a260e0c1711060432ff0f681107200b0607090a0236a1360707020a020306030218030301050109081b1401318a01801f221622060230fa2837202011103f0a07111a0c0136de180c0c2c050201e32d31ab01ff0907311f180d0b200c0336e313090314050301bb140c240402000636eb3c0204038c0c350c03100602038c044106090c18050800,643) else (if page<8 then (0x31b87a064017050304b430fe68100708190f080a0a0231b86f0b0e1f3109070204872f8602e940040431b837202069050301b434ec3707111319040803028f2d33cf67090c060f0301320b012e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c090319040608022d32980401bd01923d07010907090f0b020401052d120103db2f8602ca1f201819171131062c0c012e019d31a93030081878080230b71b02ff4c0601080938090201f730cf0180103137060230a402cd0184010809182008022f853f02fc03053192740c2f04040c0c041804032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a930302067060331d91719120e47190711090231f3207003032ee901ef38280180081007110f1809080d024331d9021c1f061a0a072b0a0101805b150c030917070236e6240c14040236da301d0328050103ad30ce3017100801a0070201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f0702019d2f8602d3370709212027090331b8018037030432f003e70718040401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c050334e8070a072005021f01402830050332f003a641071424060304872ee903f6102005032f8502b301804017050331b80180400116050301b72808180402029059019d31e170030c21070f110b0230a302a34d4b2830060334970807110f050201c11e02042e33e77c0417050401ef010701bd2001b61a080712070301b5019d32b926013007030e090230a402f10179300503019d30f12030501f08191f062b0724050e00,649) else (0x2d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012806022d34b2042054111f070236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f1015033818070202e833f21c070403028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de010503941d07030336da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a0101d70907090f050301e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c010304040202349511020240050136e3080403040333d9770d060121060203a4180403113f06012ebb02a7287c0408100f30090233d23037030301cc31b850121806082f080331e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a018008381705025b02a531860180044209070332b206083809020c070201f92f8502b301804f050333d4371803032f8502b30180400f0503318c0180082f1008083c0801432d32900a1e37210702328908182f2108103b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e940412806022fac028c183f1811401808330a0131b87a060859050201f92f8503b337040303db31d45b09082f2a07023293441b12040233ce06084f04035a31952020210f30070333ce0640170a32050700,556))) else (if page<11 then (if page<10 then (0x1c0300807040230030606040201c0300e030301c0380601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111050102d75028060105040612100a014d0e25020502020f03100a02338c048a020f07050407050e0a011001d0100e04061001d01707010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120c0301f9010e0918201207050201de020e020d0504080210260201c601090608030d0f0b1024020206110031c204052801c3050104872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e1042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c070132f326020c670953070102b343020402db1b3d41040201b632fc20401822060232df02db1642281906022602b31842040402f63d380952050101b42d5a2f338c08403d06510a01338e08085428050202ba33bd145324050236da180409035006012e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090133a31812025a18040849090136da15020433af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336e31309030848050700,576) else (0x348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080231a2183f0a072a2e170a1e0a0301c0011f18040401c0211707040301c01722030401c0201801060f020808001e01030e0103060240030102a301c11e19072206013e01030e0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d06013801020801023e01031e01030e020803010401011e0102300103101002020e02020133fe1903050741060231a93001801030080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0c0335b10a130507300f0201070a0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120102d24010280601050406220a0101b7390203082058680808060107120f21060d00,471)) else (if page<12 then (0x1b22c040e050e060201c0201807040301e0180304030e060131bc03ee112c040f06045a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a10080e0220190b04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c06012d592d32d3481f050c0f0a18181f08080f38110231d902d2019718083006025b019d2f8603a32f3f060330e002cb20510f0729070230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d1003050302eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a060201895b30fc02cd1e064218031c073a0708090f010a290609060516070201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f28082104045b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f080332f70187170a073f02080800,612) else (0x33ef071130040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b032d33a95001a807210f20080333ae297738040433ae2901882718050331bc03f02e11040435ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a70e23030501af30020607051c0f081106044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027030608018720110405180703020c0807070333d47a4a030401b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb01804020100602019d31911871373f07030707090b0235ab021c29371807060b15040e0c04019d2eea02a718670180040d0805192603020c050502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d0134880180570a18170601328a183f0a071102150801019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060201895b30fc02cd041a60031c090f290c0333d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e001170102041107012d32eb018e2f3b077f0807050d0f080d00,593))))) else (if page<20 then (if page<16 then (if page<14 then (0x41c0240203e021e080101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e0301083802022018020230100202300103100808030101c0201008070501400103200206030120100f0184040501328c010531b101051008473f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070133fe10090f040301e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d050232f701940f0c050c30070136d70711020c020807122f0a0135a30e0119040536d70f0a0f08071907025c2d34a9780f09100807080a07280d01348701bf02080720060201e1170106051b0602029033cb7c072105052d33a95001a80711100f110f0a02039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c030080721080800,479) else (if page<15 then (0x31f32071030301895a34c7010603050912060f0b05028f33c97e07070109180708070307260e0103df010403da010403d7010403d2010403cf010403cb01040c027203040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f080101af121e120e051a07013192740c1f1031060301953001c00f0918010e0304020810160e0133fe100711040333fe170a0730050201e0130507052b060204b531a51c0401851728070230a403e3380710050201c0012e030432f004b7020536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f06012f8602b27709404406024330df7a064f1101170803049d329c06084304110107100c0b0201c12e0907040301e0010e090106050a080133ef0f190f191f060234a601af112718050333fe3a020401c0270a030401b70930010e050334a601af1127110504019d31a901af08092e0a0718090201f00807030213060235901d04387f0702180f090201b70c1e1e0807060131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad020408470502180840030138082003012d31f11302b4110f121806080a5e0c0340021e090400,538) else (0x3a5010603a00106039d01060398300c03091806015a5b02a52ed801a20a01822b1008182209050a261920120301f8319030101f0917191809072017081108081102542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060130e11c02d2019f031a1c03040d0a0133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050401875b30e002e97e07111f08110a0501d101f93f0a0710060401eb021804140403070301e11b010204033501f901e0030702fb5e020702ae01aa1c0218021a0201090a0201fc0303060402048731e304253741080408090101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090101c020100f03020c070036c6010134e3010133b0010132bd010104a601010492010136b867020130010122010101801d020110010101fc03040e040101e01e01090b050120100f060401040101020b02002ef002d13207230204081f17024e0c0132dc50301f280502038320181f160a080702019f2f8503b32721073f070103860d010202333007012c018934a00f112048080907091710270e0131f3120e78040201f9010d010918160a260a0a00,540))) else (if page<18 then (if page<17 then (0x1c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010907022f864503c7041a010306080201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf7e026b0617070233d1600b120b0502027e6010020d0603018060100c03050302bd60120a020109070232d16b10086d1206032d32cf0180700c060603018060100f04040180601c0305018070020601e0100c0303063807015b2c01f930d6303b18110807090f0a260b021003351301048631d908420234060c2513220b0134b02403641009020405170a0236e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad300c0309180c0700,463) else (0x31cc200f091a6a060301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c0301018001032001031001030208020201f00f043804014001021001020220020108010201bd4101180401201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a0711060310010331910198283f0a070808010e020f0c000180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c0e0700,420)) else (if page<19 then (0x32af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4002020382200b02137906012f8501bb01af141d280602318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac02f06a03022eac03ad022b040203ad020c1f6105012eef02ea404604022eef03aa083e4b050101e0100f03023c060101e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a27050132ae01801f08194808200801038a10086f0c050301c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd09681804023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b04032ef002ca2028180713070403bb0a68030301c0201f03020c06011731c2202066200b070131e110019903022eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030301020b11200703070719096b0408100f00,524) else (0x1c0300b030304041803012fe13001c0030c09180f0910085f1009170f010f0919110f050336f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090232bd61020c09085a061f0504380c0232bb7010124e1f09013709020180600718051329070202ff2d2eac02cf0c10601f07201a0b026e2f8502bb6858050402a132200717014f07045b319602a12f071c0205170102113c200e0302a5328604480f09081008026001900f091f1a0f070233fe21020536ef180f180403309f01a90f300a0e060330b61801a83f0a0806090f090132dc01af180f0a11060240010320020e030132d05c643e0d0501338b3947440402018630eb02b0030d0f090f0d0408072101170f2024120201c00f3003061b0602019d31913001900f28080a1a090230df03d10408070c060236eb3c03090705022004020202a5328a480f0504081003090202e933c618103f0a0605379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902019f300206120e0a18040302060202040408030101bd12111f0905060101bb14111f09031107002f851a0380030330a302da40080199050131ef400191100400,555)))) else (if page<23 then (if page<21 then (0x10104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03012c5b32ff01cf08090e1108025b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031001032d339b1f051b05082d339b1f09170a1818270f080b0202060202040438030132ef0408301070060232c51b02ce7c10201030080102bd32ee0e01210f090807091a2520052b0f0132ac245b20081949070231f06f1009170a26070133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e05032c015a33c902018308090e11190b024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e0908050259019d31a9357a3f0208070902020618110400,445) else (if page<22 then (0x34d4010503a10105039637020432fc7d033404045e019101f807050c2c070407061b1c040401c304021804050336d703091820010314080236e3390301130502039535030404040395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a090507025e04038c0736040f0203100a0132ac245c5f081a070107100a020c3303020202020608040c3303020406020c040c0a010711070903110c1b080250741c1f030e20100f0a27241c0d0301bb06020601c0011f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080301e00b0218041405070333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070131860180041b221a0522080201c0201c0303060601028e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090231a76977201005025e04018d01f807112a02040f0503080d0201e32d34c7071148060360019b042216210707024028170505180605080101be1d021c010207070201c02018070302140700368f0101018001012ed41c038a5060050104892fd901c91f0c05070f1a19270b0202eb2fda1b5101fc0254070502eb2fda1b02cd0202523709084f0b011b02d1018903031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c1040110700,567) else (0x34a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070235901b7e07071a1a07080301804d022f04044001883601051c1e060418600b05018040380601051c07014201b60711012906010e0902754b0d280a050108080232f11b03d2123007071308010180403803040180413707040301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080102861e1f090f19100f0a27220b0401a320020532e102c901881e040501c1021d1e040336fc1d030417050336fc010701be1d030912050301bd12110f0f0109070101bd061d1e010207070101c0201e030403aa1d030912010504080132f901b221030334e807221807031607000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e0101100101380802013288018302023c0102040415030001872d0187019e2d5b2fce01af490722730c0132ef01020c2120101a12140803410d01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c042407012f32945e019101867203041127090b0336e437041410140600,507))) else (if page<25 then (if page<24 then (0xf1012060742060330fa5f2020213f0a0718090131d802d91018080b0610190f173008110e0130a303a317086110060104872f88029c0f100818030620070a26410e022eda02ae1c1f0908030c1110030c0a2b3c0f022d01f730d8302a01102908070908070a26061229120230e102e60f1020070a070910090f10070719050418130202902c339b0807102908070908070a07081007090f0b071503048731a40e11200a0707091907071e1d0304100301e302a42ebc1d02ca0f09072011071909070720100b03030117160230fa01a20204183f0a070402bd019d2e31a604020609010603021b300a26200901071008160131de744c0f070a10080709014c1b01070f0131e120018503023288010431db047c030231df40037a040340107302040501329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020238082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f090810070202bd32f518091719080107180f111f11080809110120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130160700,558) else (0x200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d011907002f851a02d0091b01a506012f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c040230a3038a02022505022eef03902303022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a201004022f8501b301c01709220579080131fb18087104012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f807020512060103020c300701018633ac2b0907150308070307100f0901262029120133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f0602018931d802d91018080a07100f09010f17260a100230fd02ca1f2021191f2d0406190b012f85028b43250b370e083f03060818180e00,537)) else (if page<26 then (0x34c2087803030851271f040232f70187161a0402590e20030302ea33bc1f310718060234b377221604025c028c30c30180170921070722070711200728100132be0e0377392706012ef003a33737040232ac01b0103f030202210801329118020333ae0612030333b80e6f0302400102082002012f8602b201c10e111f0601348818103060050334ab08701f2a050201ff050d1e12050201a0070a0720050331b2018d0208291d060301cd30c0722d1031100f09012c1a0c0330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020134a2202001801005025a02d030f71f201809190f1720060406180f0102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f3104025001a807121e20060201872d31bc03a6483818070210010230a402db01c0030335bc03072a040330fe03d2410804035c2d33a9380a01b60106110f180a07070e0232c401e70a08061006010830481f07120f070132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f0303202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e0821040202902a309f02fe031c0520040807090f0a0707110729181402338c03f301160a17060202be2e32cb437a160602012d5b02ff31a208060130030e070306190707030e0d021b030306121a02019d5a2eac028b01c03f111008022f8602a3101c018b1d2b0907090101804f260a05130602028b01ff03020c110602028b01ff050c01100602081801c00303400206190400,620) else (0x200c020e02011b070004b1010101c0201c03040201c03c02010181050136dd0106039e1c02011130060134d4350321040136dd010503920105038f0105038b3c03091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e031b03031a080033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070130a502d2083f50050201fb0411074805010232cf01f807110e06025a33d77908100741070134af1301870302028e2f32f5306f05025a33864050040201e35a32f50709072a0707220e200c0233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c03015b30fc02f1423e01053b080101f80106121e0502348101042f33d4019a03032001030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f747205028190600,448)))))) else (if page<40 then (if page<33 then (if page<30 then (if page<28 then (0x202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801018040201c030501403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c0202030102b001c00204018040201e04024331dc020431df40020431bc207d0303018060020401c0201c02011b0600,407) else (if page<29 then (0x1c03f020501fe0105040810060134b1100f0301039023084f20031e07000180010134e801031c0440030103f0010220010304023e030134d66b0407390501200103040838030120010304100202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f0701028b01c718201113060131ce01bd0a4651121107011010020101cf102003150c06012020040301018061021c030638070230c0745b111f090126061a21030c0104ac010201c03f1468040230e203ee11074205020180601f060b310602338f6030072a0502038d0242030436d8023f030418060236d7251d0e1105022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b027105022ef002ca2047080a690702019d172ffa01c03f0908106022021c0c0003af01801b0300,473) else (0x1804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230cd0199100f300a060301c10e3005050e09070101b532f518091719090e0a16111f1108080f01308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c020208083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d23070201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c090130d30e7878010707091801020c0a0d024001030208020201ff02160626050301061e1d030418070136da221d030913060132ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f0303202002030132bd6f20044d1f093808025a012c32bb60030c1018080a07130c0a071f09023614020180601f090906290702019d319101804048050401c03f06030810011f080032b201023287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01e01050438060101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f0309141e0a00,544))) else (if page<31 then (0x180403f0302040602019d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e0505060231b81720230e070908070a260917090117100135f7630c10061d030a11090132e102c908018841050230a102bb01802f18050330e60180430419050235af3c473804032d34e34703053006035b2d31ba02e6031d2041070809270c0301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830040432c202e97e07111017050c0902028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f300404338a256002019a1f2002030517030933200f0402a532860408400f09070334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030634a5047720040601c31c2003052d35ad018b0918030c030609030180403f05040401807f020601c03f020634a306087837050602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c03042d5b2d34a30201830830080432df028a447c01061127080433c9020c5738200a070335aa08380180040534a30608783705060435ab7e07111017030205090301c03f0604040332e15201ff050c31394204010710200d00,594) else (if page<32 then (0x2b1261903050c03140a030c09080803019d309101c046030770070234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c03010180081803012d32df1901b3019d230201030109020c0102160749161301018a01020180010340100202020e0202040c0202080810030113381070040233840847090847190721090002e9019d329118101860070132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f401107203909015f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f09013709015b02a53092741c0f100917090107110e0a270a023413010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101b543319742021c3007032d33e960220e0706020180601f0a080629070132d903fe0f030d06030909260a01018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c070130c0743b141d07180a4c090235f760031c06031a070335f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a018008391f0502432fe001dd4f0a271a150a073f050418200f00,616) else (0x31c3302047040232b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020430a402f043030428082f030231e40718050c2d060203b101041028020231f0054a0a040340031518030726070203c401032540020120043c0301018008020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502432fdf01b7090f1101170708500b02712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328801050204084f04022f8602ca20291e080a070332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f03032020020231ba1f060317050831ba1f05010b0f21080809271f200d010701090e021701811f210900,389)))) else (if page<36 then (if page<34 then (0x36e1010603a20106039e010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e01014008020108040321019b05022d34a107111020018f07023c010238080202040425030033a74f0d071031060136da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060202cd3e050330050401b70a260a0e050231c2027701051c1d1108035c2d31ba01ef5001a8071130080a0301af12020501b70a300707050235aa1237030434c90f053408010605080101c0300807030224070001c03f0307040302ca4302043f03010607018f06010180010102d0182a0678050132fd40080b020c060232b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01018b01c01827180504270414180967060127041418040307071108180a07110e0a66210c00,459) else (if page<35 then (0x2eff01fc03070911210f0a025b0b035719100809071810170a0f0b0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d145109020b0e10080926200b0e090101e430fd02e92019170a0f17300a02018831d9018a01df19070a0f171808093106090f0135de0711201910113a040904018934a91820191008093b0308110c022d01b331fe01c82801060809180a0431fe01c828010e090315160a080b0132cf30100183040233977902026f32aa205906050132d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e010917060210010230080202020802013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f05027032a0043b0408500414090230100202300e0202380802023801030801f702051a082707030806020301030c212001270600432ce70180030136e1050a180623260700,460) else (0x31fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e70502041607056c0a0133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080132ec3f0604170f0267080130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c050202be32fa0908090f12071f09032e32cc0110073f060433840e0a161a050a0960090134aa0731030407020f19071921070232fc0110180805040808090e0b0332ee0e011007020f080a07080b0c0a0e023288380401050203190c015f0b0133c6225e0301348819210f50050101e15b7131f01008081031070809400d01329010043d093f060101f008020506020703023c060130a402ca0e0a070908070807030708080118273812012eac038a10563305015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f02050609020501f80703021c20060132fa310a1307045807023289070b0e212620070235de071109171910070a3a0408190d0132fd4071030232911868030201b433c30c04590502019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa1076030232a302046d13050133b209710303370920510612280700,549))) else (if page<38 then (if page<37 then (0x8200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee0830040233d41f180303308803ee081020050235aa08091017050233cf0801800f180818070135a301020c082b02130801319c435f0302400102081002015c2d33a90180780a023c080201b632f134480721060333cb04086a061018200f09015c2d33f82b02047807420902018d01f90608090e2307022d33a901f80721050301f807120f040334d231780e0e0c21070235a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f40030208380202019d2f8603bb352a050230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130a402a3604f49050230e203e7070841050230a402a301af301905022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e05035001af1206200a06035b019d31a9382830302e0307070b014330e570503807051b1424120b02400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d329007090189280600,496) else (0x1cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e3584080187040233a75f020235b2721d030235d3010334d0010333f6010334b301045d34b1020433d701040377020301b633a54f10040234b3010433cf087e030335aa070903022d35b0020334d8010333fe010331d90187020334dd018202030134a93057040308010335b1010434a901860108040233a102913058040301e334ce090740050102e9203a1f3f050110010308023e030131aa2d2801c80f1908071928010e10033d0f0110010308043c030132ac018047183805012ef003bb0a0d1e32060133ef0106018732cf01f80711050433cf08701008070731080134af020c6407070218080235a307070c0e2f060135a30721012e05012d35b8020301e334de020334860103358c010433d70187020332a013029d0f2103130a47090310010335b101040397092020290500,419)) else (if page<39 then (0xc010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030101f00e010938050101f00f020401fe01091820050132be02087d040231d76b3f030232c2132c030232c2142b0c0401338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001020187338d02027131e030100183022c0700,385) else (0x1f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c0780843041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f040234a5021b682117060201ff030607040401ff030904110f060202e833f6081018050330e601802f14040811070103db31d260063720050c080101f730e1019f0838110f092e0a0a012f86028a019f08191f29070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607021c028a01c12e1305040180403f03020408070132840f280742050232e15201ff212136103a08022d33a90801f00106080918190a0235aa080801b0040335ad023c7f04034330b701a2021c050431907f2008190504432fdf58682001170711080a0430b85868170a1e1101073f0a03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a7010901882d34a3027c07080918180107300d00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e02102f0400,572))))) else (if page<47 then (if page<43 then (if page<41 then (0x2fa002ba35030205175f080235ba48184f040230a303a322030333c6180a4504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f0303180a1503031030020231f201d429020c0c24070201bb440908101b060234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050101800103400808030130fd02ca1f203a0e1131080234a220204838050301e45832ef0f2107080a170f18110f0d0402be019d31d00f1019070901260a0e1907180a100201895b01f62eea1d02ca1f201819090e07191e040631120031bb0304080903110c0801900a0131c2310f0189040131f3120e78040133d0381921570501018858338e104011500701339f1d104011050401862d328b2070070711180b03031801020c0901070f09150201f00f03020438060132ac018047183105012d32ab01ff1809170a370f210a025b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a1720300700,528) else (if page<42 then (0xa010101a50102400102040802014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040436f8010503ad04020436fa021d030336fc100d03090501452d99067a04022d32986101c0300807031f0e3d040c020304030e0d1d03030609012d33eb018d02200e3b07080201804f20030501805f10090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a303902b030330a303a3020418181f0302019d018831b0030431fa17101018050233c6221540040110043c03011008020202060202040438030130fd02e9201921050302e920300a1f37060131c201890f30040130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a030202bc019d31e1486710310700,418) else (0x1c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f07020a01b63f0306010707053f0302040105020a060a0a0231b601f509060c070960080131b601c03828015f060102b2232005110603070a560a0102e70707070310060302cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f0902018701a60f08200a07070a090318019f06182307170118090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f070710050302b803152a040501cb38071704043c01071e21070704053f070304090712070201b7182603057a01b71b230a050401b718290601210f07020280080907200a2607035b34b0020933c90f10200a0707180803019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101b52d31a402a4400a070721010e02410d0101e333d61009170a260a0f083a0b01018733d0050c310707220610102b0c0131f006030f2907392a080133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a100a030302040105020a060a090305040105020a060109560a02071127030205070722470a023e01b70a07070907120e1110180a0d01712fb2019501f5030c0c105c04360b000180010142010140330200,630))) else (if page<45 then (if page<44 then (0x35a307020535a406210f040301ff081a0e080a0601400103083802023e010335aa400a3e1127020808012d2d01b401f72e30a5018c0110201107180a0707182312025c31d701f00305060109182030220c035c32c9018606730e031020090236d802041e04035d2d34a02020410f161d0902420180360710020f1a080201fe01110d0a19060201fe011117081107070135aa1030481e1d0205080131d94e0201fa020518071e021d2b0c0435901b027c0e050435a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e070204010201fe01061b031d0304080130a303a31708500502400102080202012d5c32864901800709270a07072207071130100235a3030411040435a307050c042c060234a77c0708090d23070233c0600206348818103069050333d401f807111020060201f8030413020a02041c0902018933a901f807110718070333a90188700709180f11080201e45832ef0f19080719100f1107110a2006100201e202a531a41f090f080a0710011807070702082c040137150004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e060c1060360900,584) else (0x35aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b072106022d35a4060819050201b530bd1302ab0940291018090201fb04080910050208105a06200806025b33cf0f2020292607035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a040401f807070a070702041d090135aa2020483005022d33a901f80721050333d473071110050301ff050d0f0f0502338649781f0a0e12070132f95506570402338c42061f38050271308901a2020c100f30080232f3018308100403328a0817070a07200702348201a90f1009080f0504010710270d04018802d231d10f10091709010707180a0e191f100201fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d060201ff0e0a0c040303db30bf01910e011009080f0901071027190f04018834a3030b1109080f0a07102707011105100333ef01021f02011a0702308845045501b0260a14040708070a070902060704062f150334a20f31482105032d33a901ff080404348821780e011906035c2d33a901807818060434a24048030535a3010633ab01072d33a901f80711050401990107328a081007070a060433ab01ff020633d801857a080910060334a57e07130e050333cd01831809040301e332cf018078180e0217080234a50185180a160502018d01f801060809121508023485018006731e0c14070233e60810311807111413090203d83190430608700708091f0a0335aa1818030333e76007190611080a370900,599)) else (if page<46 then (0x5a34c90206018732cf01f803065b32cf7a027c07110e02200a0131b801800839040201f807050c040335802d0183030501fb04080911050234a24048030401f9020421040318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073005020199071020040233ef071f030301e332cf7a027c07110e110902019d07031e040301ff03110d040334b201800870100f07020f110a0132a4200180410f0f050c080103f17130cd3c1818103f0909015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a070180090140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b30f0840040334b3171030194906012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030132f102047818050235ad020183030335aa1030030435aa202048040335ad018104113105010801030210020201f807050c013006012d35a406080b2f06010701090709170a07100f0a27290d0130a502c9050379240124080134a2103069040234ab08702821370600,526) else (0x1fc02012120050131ba081870091816070132ca02022013050131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e0370918085106070102bf32f07c010c0233043a090001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020030101ff0c1014140501329b0e67030202f033105704024040020238080201018002060301040101019d31de7a3f0139060032c63007290710210a4e090131bf0450280a3e060131f501880f084019070938090131f501882848071031070135af7c07030e050201f80703020c050231d9780d030301f807060b30050101cb30d90180302028070513090228380a0607090f29080133a748071f040233ef07031504035a34c9020633ef0106018732cf01f80711070722080130a102b301800838050201f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030435a30106110403339e3111710e050301f80705030401ff03020c040301ff060b0303018831bd1b02ce2c08381808090a0333ab01f8070a0710060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a307080b0e050201ff030e030d050235a406110709050233d970071f0220380700,515)))) else (if page<50 then (if page<48 then (0x35af7c06030401fc0303060830060101e233cd7c0f0b0525070135ab0f09100807080a07100f11070d0301fc0303011d050201fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc0311130419060101895b33d70f090f0811100f110806021406021812012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206014c0311110b01020909090101fe011110031a0607016a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d2506032d33a37e0f09180a0f07290701210d0401fe011110031d06025b30fd02c92071171b070235a4020b1103021b070332cb7e0f091807120729070121031a03031001023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101d001fc020141050101807c03030301807e0121203a0600,562) else (if page<49 then (0x1c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a07091809031f05020a0f070a110e0901470c01019d2fd502023801c003041f021e020711263a100132a7102831040101ff0302040830060110070220071107120e10290b012ed44302b34828202107010110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010102043c030103f001020404380301040c02020808300301019d329b096c040230a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c053005015b32c8018e2226280106030d2b0b0135aa083847040432b301f00e01091b041936090401fe01050418050201e32d31fd01bd20031e01090d02070a05130f0201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c11070134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005015b31d902c901880339060138010132df02ce0183030e2b0601404002023c040201018001034002023d040034a2202047010203033509012f33ff0184067203030e303c0a00,570) else (0x48a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e12012ed44202a50f4805023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b08022ed402e70f410704650701030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b07050401fd0f3005020218070201c03f030e04035d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b126190a040426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040207029d071f19071a070330f301f92620040501993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906124e0801019d30911801c02e1109070331ad01d00a0e040501d0030e0703061848400900,535))) else (if page<52 then (if page<51 then (0x35ab0f09100807080a07100f11071d0e0201fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f06022e33fb081006591116080234d001050008018732cf01ff11070719070130850386202048050234cc0c0c0c040235af7d0c120818060133d40104318a018008380402318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a0710070201990711020e050233cd7c0715040334a77c07070e0c17070101fb0411030301ff05030911050234b3010501e332cf018602772101160801318a0180082f040334cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070135af01891203035d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f0c060102ea0408090d0b0303092110440c022d32ab335301ff0513095710250b0c0134a506780718180602028c2f8b320201fc010f0f200302013b07110817110233ef071f030333d10197071104022f8502b3018040040334a506780e040434a70183020531cb01fc0d171b48071a080301ff0503190f050203d930d90180080199050301f90611110e08060134b21001800303104828101807060133ef0711101106410700,560) else (0x40027e03014004020202027c030140080202020678030140100202020e0202040c020231a937290707090602080870030140200202021e0202041c0202081802021010600301202858030132f93d180657050101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810493f06015b34b60864023e06012d018834a906010907110f0a07101f0d0333b56b01be0601100b02130505051c060906033d120103105f04040202023c030134a30e6f08040202060202040438030135d806185f0937060131d240330233050135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d33e0450183030506022d35aa0302033006012f33ff018a7503010d2b080103d931d95047040202d12fce018d1c0e0109071808070a07091926100235d80677030331cd02830816401a200702021e0202041c0202318a018008170403081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f3039070201b45b31e701e008170602030630100f031e0f0201b630a102db2750050301e4319f0426021c2001d00f091718091f08191002028f33ce090f05041721011e10110c0233cd0c2f410711081f08012d31bc6f01fb04211750131d410b00,515)) else (if page<53 then (0x3393014039090f060133964045030201e0180703040612060103020c0701338620403906050132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800404030110100202100e0202180103080802022d328402a7080642570703180103080103020602470400018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a463208022001020801020410020160200202700103101002027c01031c01030c0408030133f006021d11050210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010308020245040007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180410300,377) else (0x34e801045b34e60204348e010433cf0197020434da3037070110060101f801061111050201f80712060a050220010308020e03013680361c0d04012001030804020233e9630c19030c06011b02cc02018c04031b02d10189030331d86b01ff063b072807031b03cc020c04031b03d109200402081802021b02d1019903031b03cc021c0403101002022d339b1f09170a181808052d339b1f200a18021616110f0b021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e40080131a701e00e0a37123f070132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07015c34af0a403905023384403703034031060228050135e2202f090721060101f008020506020703021c480700,428))))))) else (if page<81 then (if page<67 then (if page<60 then (if page<57 then (if page<55 then (0x1f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e03022d31bb01e01f0603083052024c0b0001800101181b02d1018d22050104010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020331d90801870302019d31d9503f04025b01b333c6030434aa50221d040235d301032d35a8020333f6010331e177020331d9502f10040232f50878030335b250300f040233cf06027e040335aa0104038c010432fd284f0709050235db01032d35b0020333fe010333cf010432f50187020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820060110010308021e030110010308041c030134b177070207051b070130fc02d813483f050234f901032f33d47a030302eb2542200402101002021808020233d1010401e333cf019e030333d413018603035b34ce020433e7671f030335bf070110490500,387) else (if page<56 then (0x1ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f410116200802601c020210100202700103100c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070132ad1802e5083875060101db150c03031d060301e7090c0309171c070231fa0201de100216270703031107150309081f0c450a012d31cf4001a01c0606181c090202b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c300a025b33c7030c090c0606030c1124400d0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd02300601181b03d1030218038666030230b71b02ea1057050230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b4c0800,534) else (0x1d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101f30d0304020801090c1f0203480d016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e0601380a070201f00e01054102390701020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd01021c01030c040180030110027e03012001031008780301200103104002020838404d0400,403))) else (if page<58 then (0x33f302018003010187328101e007090b04413409012f33e60810311f250701038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d0302349901850202349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c02329401e01f0908032d013f09032f33c70e110904040f0a180e0a270a0e0235c601035b34ed020333d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e70180020432b601910f10090f290f0a27060402540e000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a001020180010320020e0301018001032004020202020c0301018001032008020202060202040408510400,431) else (if page<59 then (0x34d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c9107821050134a22068041d050101f807030e1005012ef01b018801a70f31181020180a0201ff030509070906012f2ec1047c0458060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722070106022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f30180540400,388) else (0x31a101fc0318295b06026020020234cc0103041c0403012001032eea03e7051902025d070035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e050131d940103604012eef1a02e120100f09012c090102022003011801012eac03a3102716050135af7c0f0c0a050130ff02c9206107180607011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f070108021e03010804020202021c030108100202020e0202040c10030130a403833037040260200202348101042f33d47a030302d83842030301895a5a32fc10290807220e0a0308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a5670701590600,410)))) else (if page<63 then (if page<61 then (0x1f03020c121e0109082e0a0101a91f060b33112c070132b101be2317071106021f0302043807030e2809015b33c7180a0202030a04200a0338182203020711070c050711181909021f050c03071f0908010e0a18070301c10e0a070908072901180a0231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702c80e113806035b32d901d710090f08111f090301a001901f090f19100f08031f05010b0f05061f09090e0a180604010d110904040f0a08065b33c7011e090b0c030717010e0c03011e0a0737080a070202b00e010907090f070502b00e0a070908072908045b31f102bf10090f0821180903011e05020b150a10050a0901270d0134c20103135a26030118039a4d021d050135ab0d12090803111c24090235ab0e1109081401041701090810021c0f0130e31b6b01e003250830261a0a0130fc02d31868040233950161030201e333ed01035e18060134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be181138050401e333e6090f08090107100f0a170c0232eb0e32030435a90f3149040301ff03020408050233de0968060210060135ca67070108090601045a20030335ca6e0c0204600600018001010404180301080810030103f1172ed902ea1f025e07026020025f040001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e105d0400,560) else (if page<62 then (0x5b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e00127040430070201e01f03060b2d060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080204180908030c0a17080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e028030602b00e1109040430070302b00e1103060b060402b00e1109010a060401e01f0909022d060302b00e011009040b29013f0a010201fd050705020529023e0a0102ad0c130903080c24080231e901e01f0908012f070301e00f10090b2d060302b00e011009020d070401e01f090b042906030f02a10e030905070208220e030c0231e901e0280831050333c928080f0901071001023d0b010401dc041b0304020434043c0b0101e01f060338050301e01f060b040401ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a2608033d01e0090610090b0f060111060a0d0201f91f06031a1e010936090101e007180c040501e01f0903082d0f07020809070640020831600900,601) else (0x404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c0402018833d7018003035d34b10c740a0264070031c2019802010386010202ea0180020120027e030102027c03012008020202060202040478030120100202020e0202040c02020808700301043c020208380202103040030120230e07090109050a260a0101b534a5047720050102021c030135ab027b08040202060202040418030102e9019d329118370502280102020e0202040c02020808106104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180600400,339))) else (if page<65 then (if page<64 then (0x1b333d40240160502020e026f04000180010104020e0301040802020206080301040c046d040033d1010301e333cf08018704010180010102bd32fd020301e32b33a408285f0601019d31d93003032e01e033ac28203f0601019d32890f2030050133d70277030233a7010332d451020332fa2b4f10040108020e03010804020202020c030101e333cf0187030233cf050182030232fa2b5703020808020231d602d30828071039070302d12f8502d3080f08402107090235aa010403940701080401100402020202046904006f2ee50202592ee30180030131d0110f200b3d090868090001b733d4018c0301018001012d34a1070701090718110829200c0106021003010c010133d90180020234a90878080905010801020e020803010e010208080202060267030001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01010801020c0408030104020a0208680402020e0a020c0102080804650400,399) else (0x801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040101e333ce1079040134af020a0274050131c21f0169040130ff01f001132319013f08013591010335b1010433ce10020334b109400302359301045d34b8202039050135ba60020201e333de401920050134a9087803025b34ba71030235c101045d31f102be0940050334b7202031040234af020f190719210f080901018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c03010404086f0400,425)) else (if page<66 then (0x2020479040035b00102358701022d358502022f3583020234ab0102018934a902025b5b33cf030203ac31d90180030101b633cf067a040101e333e60701035e060101895a33de0303015a33d6030431e00820030230fc02ea07011051060131a202a5030418180849080101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090131a202ac1818080a3f07015c2d5a33ca0c040527070307380c0134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050101e333e618080a071f070201e333d610180811100f19090134ff0d124107030e1008013395201110120502349901910718181127070335aa010b31d1070810181108100f0a0f780c0001800101020602770400018001012f3583067508050104020603012d31f502f0040609151b0802040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040101f72f8501b301cf11180726730900,473) else (0x2ef002cb2619091806031c010702d81a0f110805052d34da120707090f0b080101c020100f040201c0201e0109050119072018040201c020100f040201c02018030301c030020401e01008070305010e012120071a07020186090001800181020030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da20401705011b01b201bf110f0a100f0a0d7a0b000180010101e133ad0f04085c06011c03c9020232e1038b3e030232e1018a01c00f58081008790900,500))))) else (if page<74 then (if page<70 then (if page<68 then (0x1cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a03041a0501040611030408030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f08070830080301910e011908070f0a1f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c00304060e01090712021d0705018d0401cb040d050531dc01af140c070a06055a01f13f090810060401c00f120f0f050302ca1f18080a0710010e0903019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a020b0c2f0703041d040101870a0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e02203207012eef039d022604012eef02da4008040201020235040435b9020205300b0423080101c0300807040201c0010538060121040102cb26190908101a07013f05050711050328170a0710010613080101c020180711050102d811090f20180b01860800,517) else (if page<69 then (0x2b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e010060501895a319702bf17050631a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f01990711100f11300802010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020632fb0108018801b60207019f0a3003050289010730a901087901c0020701b12e020807050301f10703042105020804030d090204251c09020a350209080602072107050507070901170d020f0402b70a040305072c150a022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c0013707110101870700,469) else (0x2d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f3005030702dc0205018d0401cb0424050331d0281703071e060301af121f0304180217030409100f08110504281703070717060302ac22370304080f041d040402d9082003050708090729050609100f110810060402e120070907050302ca20410304100f39030412200703040b1d100106050302ca49020501d70a1a04040302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a090633050330a202d91003150811070a090a03038902081a0403050a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af18191004042207081804050110290807090f070332fa29080a0e10080703200b0507030503070801019f1031030501c020020501af121f030501af18191004041c140c0309040f07030304081005011f0c10030c0b0302d90830070805030c140c10030903050501870a00,485))) else (if page<72 then (if page<71 then (0x705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e06021b01a201af080a100f0704081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d9111819050436030c042d01f00e010907030203100e0607090f081105045b32f901c030040501b60a2e020805045b34a10f10200906065b01b3019d31d21e2007020107070b0301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d0604019d31df010907090f08070a100b036001900f09073106056001900f091820030d08030f05230305190f20030401913f0a03050707310307050504060e03042d34c0020807090f19040501e333c709360306010707090f0b0201c31a020502a407110818050501bd0a160a180503019f1038030401af112003050110290804051f1907090107070a080301c02007170404251a02081f180805050710070401e333c73f0901070709010e0a02028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719080502ca1f090b0c0908100804018d01d6030709070307031902b120410404019d2eeb4a029c0f1008180919020c0c026004018c030c09073110040b0a01870d00,547) else (0x1001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301c033020401b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e05042101fd020903130220051701060c0201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a070703029d08081512020902010301210c0201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f060302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c020020505051008071118070401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e0190605330a01870700,462)) else (if page<73 then (0x19d2f87018a01c018270a07070901180c010c10030503042c070232f002070509110703130a130b020804215401a801020b1120070307070c0f02019f1e23031b010216080101c020020501d7091e030401bd061a0a17010513080101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602029e1e0a0e121e06021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e050302d40e2a07050906032d32fb01c038040402c9070829040432a101df19030401c031020502d9210205073012030501cd01db02060e10019f3b070707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f02051008010612050402b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c9010602bd01061001b038030502cd010601e9280709071201870700,472) else (0x36030c045d01c0030b010202050703020303021309140331e801e10f2116020f07024f01b0220e12050301b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c110304030c0c092004080703070402a5030701c107073b04042d32f901df030501090707020f06050a0e02080712060401c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070134aa0731030334aa071120040307020f19071906021001e807090f19070910210a0120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e230602080d100f2005030117020807081807035b01b531ab01d03304020f08032d32f901df030501af30020502ab1802080a0e020807190707035b31f8087901b73304020906031f0c0101c0300807051d060131d10f0907090f0805020a0a0407073103020506055b01b3019d2fac02a50e013008072d01b3019d2fac02a50e0109270703070709190f0102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f01041705032602a4071110170a0705019d2f872d5d01c03f09010710011801870d00,534)))) else (if page<77 then (if page<75 then (0x19101ac142803050f0702318e0d1a0a0e0a060301bb019609111f020f10010e0a02018d0401bc04120a04100b0902308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a010401ab020208291b0703019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060134a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070132b32801c8010d010907090f0a032d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060231f3018801b61a0807060408070d0b04110603018801b629020f0f2201870800,541) else (if page<76 then (0x1e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a080609060202b13f030e0703060702182703020c07050418090101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906045b02d02eac2302d005052f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050302c9010601bf1001b0102f050402b401071001b0102807090711080102c9102f030501a201b20e310e050502c42807030d050301c038020418070804290504029c3f030e100706031f1a0303091504030e0901380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180f0901880c00,547) else (0x100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c0303063807010402a606022e02052e0801030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b24040d0501019f1c41030401c020020501c11f1c0309050201c0201f030401db2103030608060101c020100f040301cf1810080302018c07000201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c03011030020220100202380810030140040c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050140010320040401890400328101d10f1004050403090403050741080102b201060401d10b100f050301cf14100c04030198071a0807033e01880800,426))) else (if page<79 then (if page<78 then (0x100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001cf0e21040501b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e161e060402ca0711101a011d0704019f1e2a17040401b9019126190306081001090a022d02bf043a04052d02bc07033705051902f302072d02df041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004030c0440030120023e03012001031001030408020202063803012101ff0418051b02030e210a014001021001020420020101c00b10081c050108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e03010206080301043c020220200202201c020230100202300c04018d0400,441) else (0x2f8502f3270810050201fb04030d040240010320010301c0201908040202d92117030302d908180810050301bf1001c0171805041001b01028070907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050102a70c103003020c030d090101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030120010310043c03014001021001020220020101c01f110f051d06010818020101fe01091b040240010320010302040c0301040408030102e23e020220200202201e0202319601f0080718050230010310100202300e02018f0400,459)) else (if page<80 then (0x2c0010402b337020333ab0104019d3290020402dc070920040101f0030c091b050301f30c0907141d060234a6040711090f08111f090140010310021e030140010310041c030101ff090310251b0601319802c927030308040321031806022fd81b4f01fd020903090c20130b0201e130be02e80f020f06027901e702080e0502400103019d31f62a0303100103019d32970908040233c90718180404018901b532fa11090f19070331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100305029107090f04042f8502e3100305071907036c01c0030c042c06050191030b012107080a07100a0201c03f0505080f06020e2908030213090f080140010320020e0301050407200a1a0602030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f30030223060202d9170a1e04021018020230bc02be12030732fa0a0806020f20100801910a00,450) else (0x2bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040202cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d12903032001031008020202060202040438030104080907140c3007015b34a40c0c041808030609020504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f003033001032eef02f01a100402019d31e037092001910600,426)))))) else (if page<94 then (if page<87 then (if page<84 then (if page<82 then (0x33b518080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a38060201bd061d031b0503241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e030402d61d02010912010504090102b70318071105030f02ab041404060b032d090201b70c1d180403100f1907030607070202cb2817032104030196080060010108010204400201103002012801012401011e01011001013808020140010304020603013c0102380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d03083901940700,402) else (if page<83 then (0x4001020820020102b007070a0e23060201f807051d200502021e020110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a2003022018020202a8021e1d0a0e0308080102bc1d020301e107070119050301e107111038050202bd10080729050201e1030c1504030d28080202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d9210e030302d928020402b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f030204019807002001020801020240020110300201380820030103c01001970300,469) else (0x1fc0309084b05033c01031c0402023c01031c0202030101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070102b20241050902120701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c0301338e180202338e0612030231f302b007071811060220010308010301b53393020402af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060120010201ff0305280828060130fe02cb0304110c212201990900,380))) else (if page<85 then (0x303220311050202b41c03080927060140010204200201100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c03211d041b070260019c0328280d0602018101c11d03160503070102b23c020104180602221d030303081107020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101b001bb20030201e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a520402019b0700,447) else (if page<86 then (0x1c03f020603060718080302040803018b01ff060308050229273a01c3040810200a090301c11e20030506181803060e0907120608050507100a0121171803024e01fd3f051305025b01f62eea370c641801a80f30090f0c021a02b118270404018b01c31c2011050302b10a3503070502070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02030102cf031d031b0502019d31d404080910080f111001019f0c0001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c019d0700,439) else (0x2c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090102b81138030301c0012f0107070602010e09181908060301c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f0302040830070133ca0418050103080708210a011c01e00309130603081409021c01e309130603080f051c0a01018b01c31c2003060602018b01c03f06031806014f3c01c30319051b07031d02cd0407010907081809031d02cd040809101711080204111017030e060201d6019107050c270507030703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f0504081001a00900,481)))) else (if page<90 then (if page<88 then (0x1f0080721040201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e0202380103080802023801030806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e040434a30e01050616180807090201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202c03d020302cd38040301a50500,362) else (if page<89 then (0x21e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090502437c01b7092702070f080102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e0201291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f041908020289180705140502328801cb0806012f060301e130be02e8030401cf29110303080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a070707090101f00f03020736060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c01a80700,454) else (0x703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a17101010060102e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e06012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308202001a90400,399))) else (if page<92 then (if page<91 then (0xc091305030c0602040809100b040811080132ef0f050718040c0d08010303090309150603030c0903090c140702030c09030414110c080101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c1507190301ad0800,430) else (0x4201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202041c02020818200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb30070904010206080301020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a0b060206080a0f0820060101f00f0504191f060101f00f03061b050201f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c09070c080c1101b00800,443)) else (if page<93 then (0x1f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a050232ab01ff070a07050401ff11010609050301e404180504170a0701083802023e010302a607031502190208080101fe0105011b05030501050c070320070201fe01061c021d060201fe01051c071906022301fe010508110a0316090201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917060302b70711090f08090101b7090003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b00,514) else (0x1401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f85010201f72eac0390030102024003010401030220020201fc03110b0620060102f520080e040101ff110b061a0606013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b0071103055a31d101f80308019907070a0707022001b80900,482))))) else (if page<101 then (if page<97 then (if page<95 then (0x8180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c010701f808090e0217060101ff0301180c050201fc0311130414060101ff04081014050201ff0c1c080c050131d101f80708171108070101f50a161a0601c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc03180414050201fc0318090f1101bc0700,460) else (if page<96 then (0x10020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e0208030110100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c2001c10400,327) else (0x100103040818030101ff030910140501101002021c0410030101fc030309150f060120010304020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac0718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120020601c90400,341))) else (if page<99 then (if page<98 then (0x18080202060201d703002d33f3020101f806010e13050101f8060111100501040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b004031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c03011c02f10202200802020206020204040801d1040001f00f0302041806016b01e01f0302040801d008000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042001cd0400,337) else (0x20e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e0201d70300,369)) else (if page<100 then (0x5b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e10202338901022d358b020334b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c03010206020204041801e10400,300) else (0x1fa010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d02000288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018933d401f30300,290)))) else (if page<104 then (if page<102 then (0x1ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8029f0200,280) else (if page<103 then (0x1a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd02cb0200,280) else (0x18f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019a01010195010101910101018e038f020001a40101019c01010197010101940101018f038d020001a8010101a4010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e602f10200,282))) else (if page<106 then (if page<105 then (0x6001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b020001980101019403990200,245) else (0x3f01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016403c50200,218)) else (if page<107 then (0x4133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902002b2ff10200152df702001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004303ed0200,243) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c102004134810200,141)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6879 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6879, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨3099,0x3757b7cd916b1f2ee26708003841900c105802a4140090043820007c03b01c00dc040019,45,0x11052216306c811124c34446838d1c9a372afe2f3c53685e723c4558873302e4072a1a10343014c06de3568a61008c275858bcb1a98ff325a6b78d5b9aba358a6b20d668be814ee04800079ac3357a6ad8d5a9707⟩,
⟨1635,0xd63e5dc494100070830414008703400ec06e031,62,0xabd90af07e01d906f10e202ffa5ffc72c902200e83ca479402e41dae17803a60196247e5774b23960c227a306c92d97071f10198cd619abd356c6ad4a610a63145a1fc851d8a1c18fe58bcc7f9ad920f064b4ce019e135bc41e49d60a4c356e6ae8d629ac8359a41e850d1635149a0480300800f⟩,
⟨505,0x6eaf69db21d646a6f4d99d00e004001e40f107403841820bc05802a414009f04382000bc05c02d814007c03b01c00dc03c01c,18,0xfc96b91f6c499460b166b17bc557c857957f0e08003cb1799e117d029a8d6f0a77⟩,
⟨505,0x6eaf6f9b21d6467402000f207883841900c105e02c01520a004f821c10006102f01700b6050024010407c03b01c00dc03c01c,18,0xaaf92552cd657b09329a22347268dc0fc8d5a04325308007962f35b26b205f4165e⟩,
⟨1892,0xdbe6c841e40f107083681b00c905c02c0152087,7,0x449cd12980424e444f4d6c965e⟩,
⟨505,0x1babdbe6b2358e26612504001e40f107083041600a9050024010e08001f00f007603801b8080032011,28,0x4b607e4d5b0202357a35683b20ef301901a507218ec7029c3b147c414c218fe4eb0b17963532746b2005b0ed70170003cc969ade⟩,
⟨3099,0x36f9b210e083c417c0ba05c02a414c087,9,0x166424ca4940d111a3a347068e4d1b9ad9⟩,
⟨4688,0x6c8b58e11c06081640ac0410188074022005,2,0x49009e⟩,
⟨4693,0xdbe674023010007883041740b705802a4140098048021c06e01c,11,0x55fc60d953c2ac41c681031ab6001e4eb0b17925b⟩,
⟨505,0x6b1c494100070830414008703400ec06e031,68,0x182c2f785368fad1ccc069834200b2215e35686f1157b249c3d68a9e071a0e9848fcd391a393586492cd5e925524a03e84b8381f92cbc3b5c80800c2016c02e029084bb0cc604803008a7717d053080078a63145a28ac3f90a3b143831fcc7f9ad920f064b4c9d19e135bc41e49d60a4c35746b14d641acd20f42868b1a8a4d⟩,
⟨1537,0x69b813009002080e8062018,7,0x146025d9ab60c5e18c0d5b9aba⟩,
⟨1635,0x1b7cd90eb234db97708e04602000f207883841820b0054828010e06102080dc040019,29,0xed724cc0658bb995642afe5b60bb916a935106924d408cd334446890d10180424e458306ad014e2984003cb179ad935746b14d64165e⟩,
⟨6879,0x36f9b22d90eb1f4db97712504602000f107083201820b0054828010e06001c00dc040019,56,0x28706154b6c18632ba05148aeb113b31c43d10945924f221c491cb7d1a8934e85770d1f9a223458683860d9a3c347468ecd1c1a39346e3bcc91f91e22ac4399876b83950d081a180a60d5a29840230b1798ff35746b14d641acd0240003cd5b1ab52cbc496cb838f88⟩,
⟨6880,0xd90eb1f4db97712504001c20c1054828010e07801d00dc062019,37,0xed7032c3ca491f95dd3008583089e9adf24b65c1c7c406632cbc404050f9ab6356a53080078a630fe4287063f962f20f063fcc96993a35bc41e4d5d1ac535906b3483d1635⟩,
⟨6881,0x6df3643ac7d4e69b42300f807903c41c20b805802a410e06102c80dc040019,7,0x1d907798d5a0d2805380078ed7⟩,
⟨505,0x358e24a08003841820a004381a006e031,62,0x84c8b1e29d242bcd1b95721e1e55fca7d95312df4558892a85e72e0e3e20d70953c0e340b909281010040c6ad806100750170148428c04bb35c019d8090060103f253080078a63145a28ac3f90a3b143831fcb17907831fe64b4c9d196a33c26b7883c93ac14986b14d641acd20f42868b1a8a4d⟩,
⟨6880,0x1bd7cdd03841820a101d80dc040018,9,0x4d40e9817c0244863029846adcaae1536⟩,
⟨6882,0xdebe6e81c20c1050824007603801b8080020005,3,0x2b825d9ae0⟩,
⟨4688,0xdebec8b58e0e1060828412004101d80dc062005,18,0x38d074c24a0030805b00b835c46b803f90a1c325a64e8d5d1ac535906b34aae1536⟩,
⟨505,0x1ac712504001c20c104381a006e031,53,0x17e3252444c0d2496d725066894d121612300849c889e8d5a1dae59781ca8196202012ec50f851824a0049410101fb2a6c55700fc9ab735746b14d64192d35b263fcd669ade20f041e883c8a1a298402300078a630fe4287063f93ac149858bcb1a8a4d⟩,
⟨2586,0x1fe0e807083041780b705802a4140087,3,0x49a0abd9717⟩,
⟨4688,0xd3784001e40f1070830416e0a9050021c0f206102d8104076031,21,0xbca3008356c7728c8d215e2868b2d8a63145a58d4cf09ade2f2242a0d6a9acd17b428ecd641ac5⟩,
⟨1152,0x8003c81c20c105b82c015209004382000f2068030816007803b01c0080030010,22,0x2b184800b3a42bc5c60b8117d042a05ed0b9832746734d6f1ad5359a6b20d629aba356e18bc25d94c2⟩,
⟨1152,0x1ac708003841820a9050024010e079034018408203b01b00c4030010,40,0x17bc3c2012e10af2ffa286893496441ab63b1c6c30ed709004090928179133c242a0d6f1ad5359a2f687799ac832002e60d628ad035766ae8d5b862f2984003c5318a2b0fe428ec50e04bb⟩,
⟨4688,0x6df3643ac8cbb84001e40f107083041520a0043818408203b01880a0032010,20,0x19a649c86ad016e325264d4cab19550934597881a000f14c658bc5f41abd356c6ad4d641ad9⟩,
⟨6883,0x8003c81c40d00610248104032005,10,0x69a8eb80452672ccbb8ca0325664a80b7069e⟩,
⟨6884,0x1ba9d9108b43ec1c00db04001f00c105c02dc14c0a004b022010e07903401840b004101d80d806201f,24,0xddc110060e07743276676c8570479338e67341468eb82fec415c517171719fa2ae4009000f14c628b43f90a3b⟩,
⟨6885,0x3755b22d6389282000e1060828010e07903400ec062010,60,0xdaa2df813899cb322864ecc9599270a9a17a0d72074c3522689091f95dd25dc591c939160c227a3568d71901224a06b64d65801212ac298c51687f2147628709d693ac2c5e58d44df9abd0240003c34f048018fe3e2056b18ff3574496c5689ac535906b340fc9ab6356a12ec5260a4d⟩,
⟨6885,0x1b22d6389282000e1060828010e07903400ec062010,32,0x145c0fc482b80741d700120ce6992d35bc6b94d5b8ad135746b14d641acd0fe428ec50e1ab6356a12ec090000f0d3c12005268a4c18fe3e2056b01f9⟩,
⟨1043,0x6f5f6a1a6f07082e01600a904382000f2068030812008803e01d80e006400c,12,0x8264a14c06960d14d629a87799ac81ab62e60d629987⟩,
⟨6886,0x7f83841820bc05b82c01520a004b022010e036,5,0x1a39156855ecb8b925b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1043,0xd6389282000e1060828010e07903400ec062010,43,0x6b682099ac615a26b98bc88a81215017a00408074070c2e30354054d009005b8ce6992d215e6b785c09ad535ca1a780900480356c6ad425d800f14c628b43f90a3b143831fc526162f149a3e2056b01f9⟩,
⟨1152,0x6f5b753b2207403841820bc05b82a414008703c81a00bc05b02c0104076031,12,0x33b63070ce38bde1d7042b882b8a1a145c298c5168a3b⟩,
⟨6885,0x37ad9a406082f413009003c81a00c20580208060022005,6,0x2f800ce2a785e449d693ac⟩,
⟨260,0x1bd6da76c8b58e1c008003c41d00e106082a414009004381e40d006102c0104076036018807c030011,37,0x1ae4227a6a306ad1a243440041093284802bb459a83ba14812d4c42b8abf8a1a145c6b940078a63275a4eb0b17963517d06adcd5d1abd24b62b44d5b063029846b14d641acd⟩,
⟨260,0x3755b22d6389282000e1060828010e07903400ec062018,43,0x28b8a9e10570be03ae006399cd327404103a6123f34723b249261ad92022408cd65800f14c628ec9d60a4c2c5e29347c40ad617d014842098c7f31fe6adcd5d1abd15a26ad831814c203f26b14d641acd⟩,
⟨1152,0x3757b2206082dc1400790340160082031,11,0x5e4451710a820ae414475c0b8c14762870ce69ade⟩,
⟨260,0x1b22d6389282000e1060828010e07903400ec062018,52,0x21124264bc5925714343e60d519a9d215054f093495dd17b204c47798d5a1a883b1475f0d861dae1200ced193a35bc041092d8ad1357a6ad831814c2001e298c51587f2147629347c40ad603f22fa0290841318fe411cc7f9ab735746b14d641acd⟩,
⟨260,0xd916b1c494100070830414008703c81a0076031,43,0x5b403b21804319a39f46530b7320466b2c7ed8d5a1a88672cd6f0ca0020e64acc9680b8195c1a780821ac831fe411cd669ad02984003c53187f2147628709d60a4c2c5e29347c40ad603f214842098c7f⟩,
⟨5249,0x33a211c08003f41e20e607082f01700b605802a4130087030810406c018,8,0x24dc04d8d5b98cc358a2b40568800f⟩,
⟨6884,0x6c8c4940f8030812402200a,3,0xda41710c7f⟩,
⟨6887,0x1a6f07883841700b0054821c1000790340184090038,11,0x4a14c0698042c1a3bccd6d1ac81ab62e60d631ac5⟩,
⟨6888,0x6c8c1d00e106082dc1600a9050021c10007903401840b0038,10,0xbc890a8143441448578b8c17026734d6f1ad5⟩,
⟨6889,0xd91e7442000f107403841820bc05b82a414008703c81a00c205c0240104076031,41,0x1a882dbc6888b4b95d92cd45a98abf960e1f98415c60b0c1c20042f785e690a819682f2cd6410af1ab428689270a2d17d067845cf19cd35bc6b54d5e9ae72c5e496c76b8ec735d0287051d8a63⟩,
⟨260,0x6b1c494100070830414008703c81a0076031,42,0xa9e05f00d3c6ba40640ec535d06adc5689aba35ce3510d721abd356c2e7866719cd327464b4d6f102435aa04102908413298402300078a6314561fc851d8a1c18fe2930b179635149a3e2056b01f9⟩,
⟨1043,0x6b1c1f00e105c02d8152098048021c0f006102080e006c031,26,0x80807640a423bcc76b84bb1ccc32646569ab516f86ad80fc0ad1001e298c83c18ff325a6b7883c93ac358a6b20d66907a⟩,
⟨6889,0x3757b22cbb88b43ec0e106082dc1520a004381840b004101d80d806201f,43,0x110023c86ee051a30703ba17f620ae42bc5171ae607e217a003a054d009000485318a2d0fe428ec50e16353280678492d8120227a35680b7062f356e6ae8d6294c2325a6b780079abd356c6ad4d641acd⟩,
⟨4688,0x6b1c49410007083041520a0048021c0f003b01b00c4050010,58,0x7188bcd1c4042bcbff8a1a24d22f3c77986941d8e3b5cd74874c3522689091f95dd24e44188b061ac31ab46af4811016e356c49403179ab50976003c5318a2d147663fcd6c9078325a6784d6f107927586adcd5d1ac535906b3483d125b08263e2056b16352c5e287063f94c2⟩,
⟨6889,0xdd5eb1f3a00e8070830416e0a9050024010e06102080ec06c031,27,0x2af4530905718382f788578a1a0bd01a50763825b025632b43181ab62984003c5318a2d0fe428ec50e1635325a6784d6f125b⟩,
⟨6890,0x6b1c4cc100070830416e0a9050027812008703c01a00c205802080ec062011,39,0x2f7860e10af20ae2868517153c0ee404c43a605f8195a02e0a61000f14c628b451587f2147628705f4192d32746784d6f1079356e6ae8d629ac8359a59788080521275841e083d1635⟩,
⟨1528,0x6b1f3a226608003c41c20c105b82c01520a004f024010e08003c01a00c205e02080f807803b01c0080038018,41,0x18452d224008710166a179a118cb5310af088055fc50d06d52a781d302f805f80c605308b17994033c26b7883c9ab735745978d619abd34726a20926107831fe2fa0d629ac8359a41e8b1a93ac⟩,
⟨260,0x358e24a08003841820a004381a0076031,51,0x49a87798d5a0d2805b82fc00c81d8e3b1476b9aea247e68e49261abd35d25978808052124a0104cd629ac8327464b4c7f9acd35bc41e083d107902082fa0a61000f12ac298c5168a2b0fe428ec50e0c7f27582930b179635149a3e2056b01f9⟩,
⟨1528,0x19a204c02400f206102080e806200a,7,0xedc285850d324e12ec6671ab5⟩,
⟨2664,0x369db21d6469b72ee17908003c81e20e8070830416e0b0054828010e079030810407803a01c00d8040019,24,0x2e1c334c55c85e81ab468e8d16054d02dc688cd10192b14d064d453899cb3390671cb179ac80240003c34f125b⟩,
⟨2664,0xd916b1c2000e106082a414009004381e40d006102080e806c031,41,0x1a2c1560688067e96fc24e828b87dd10571f8c3ae05c60a6835b240448119acb0976120050f851815a232b834f0601358a6b20c7f9acd14c628ac3f90a3b14384eb0b179ab60bf0023000794c2⟩,
⟨4688,0x6c8f4de0f807082e01600a904382000f20680308104070019,9,0x102435ce19f40b7000f325a6b78d6a8b98⟩,
⟨6889,0x1b23ce889281f00e105c02d8152098048021c10007903400e006c031,16,0x35ce4090d720521097618bc9281ab715a02b4463f808c001e298c7c40ad6⟩,
⟨6890,0x6c8f4dc0e106082dc1520a0048021c0f20680308104074031,20,0x1a886ba00b7069e143e18045319abd173e6ad82fc008c001e530850e0a3b2c6a64b4d6f1ad5⟩,
⟨6891,0x6c8f4de0e106082dc1600a9050021c10007903801a00c2038,8,0x1b0c6ba0d739015204858bcc821ac6⟩,
⟨2664,0x358e24a08003841820a004381e40d0031,27,0x18bcd5b84bb143c1484d75925035d46ba45341ab60bf05308046000f14c628ec50e0c7f149858bcb1a8a4d1f102b580fc8104⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨6890,0x6b1f3a00f8070832416e0a904c024010e0780308104070031,22,0x808126a0a423bcc76b84bb1ccc32646569ab516f86ad853198ff325a6b7883c964735b241e083d13ac⟩,
⟨260,0x1ac712504001c20c1050021c0d0031,47,0x55fcb87177219a6404025d8a1f0a306ba8b2392722c18356833b016e0c026b14d64196a327464b4d6c98ff359a6b78209907820f441e453401042984003c5318a2d145628ec50e0c7f27582930b179635149a3e2056b01f9⟩,
⟨2664,0xce8027813809804801e40c204101d8080028005,5,0x1929326c333808b9ab6⟩,
⟨3283,0x9281f00e105c02d815209e04e026012008704001e40d003b01c00d8062020,13,0x1ac8359a6b14d748ad114d00494d5b8ad018fe003c7c40ad6⟩,
⟨2664,0x674013c09c04c02400f206102080ec040005,4,0x2421c685341ab6⟩,
⟨6890,0x369dac709882000f2068030816007803b01c008003a014,6,0x5bf0563339264d4cab1955⟩,
⟨2664,0x3645ac707083601820b7054828412008703c81a00c204101d80c4050010,53,0x184326a3788ce417d2172e4a487799130349449a494195dd2c8e49c889e8d5a35c61268d751ad935966b7809b848d0d3c6ad424a04890976298c5158a3b14384eb0b178f9424b66b0cd5e8a682ab81fc8c7f8125356e6ae8d629ac8359a54d800794c2⟩,
⟨1445,0xd63e6e813c09c04c01e40d006102080f80760360100060022005,19,0x9dc2d28ea019666b64d6599c9324264ecd6f1936326864e8063874c0be018c00091ab7⟩,
⟨2664,0x6c8b58e10007083601820b7054828412008703c81a00c204101d80d8062028,32,0x24dc633465310231fb6672cd6f0ca0325664b405c069e0b4a14845341aba358a6b20d6694c2001e298c51687f2147628709d6162f19e65570a9b0f96⟩,
⟨6890,0x4701c20c105082000f206803080f00760380100060020005,7,0x2e60d5d056302426adc2408489⟩,
⟨6890,0x36479a307083041520a104381e40d006102080ec062010,24,0x7c412503a61ab700e86ae802412500d3c0480d75000f14c628ac3f90a3b143858bcb1a955c325a64e8d6f1ad5⟩,
⟨1445,0x358e24a080038418208703c81a0076031,36,0x1741a782d29aba35ce4090d72052135d43338c969ade35aa29a066994c20118003c4ab0a63145a1fc851d8a1c18fe2930b179635149a3e20aae15362b44041056b01f9⟩,
⟨2664,0xce889281f00e105c02d8152098048021c10007903400e006c031,5,0x1ac8359a6b14d748ad1⟩,
⟨3283,0x35edac7d4e69b42300f207883a01b00d006082a414c08703c81a00c2041018807c03a019,18,0x73618810aca4a0c92b15dd0102356809f804802dc298c3f90a3b14380480007869e⟩,
⟨3251,0x3755af6d63ea734da0f206c03401820a9053024010e07903801a00c2041018807c03a019,12,0x196618e8ce59935325664a06699ad92022408cd6593ac⟩,
⟨3251,0xd916b1c1c20d806082a414c0a1048021c0f20680308104074031,31,0x399831d013f027864e8c969ade1966125034f074c356e287c28c060135746b14d6418ff359a6b403f90a1c2ab83e50d5e9ab60bf0023000794c2⟩,
⟨313,0x3647a6e08003841820b7054829814209003c81a00c204101d00d8062005,43,0x6a20b660ab41bc417a01c30184027242a06a2054d0090409024a06a802dc1a78090074c356e287c28c06013574298c3f90cf42ab82e7c50e0a3b2c6a6b0cd5e9ab60bf00230a61192d32746734d6f1ad5⟩,
⟨313,0x1ac712504001c20c104381e40d0031,38,0x240817a0a2e1d34d5b8135359049405cc1ac5027264e8d6f1ad51966496c5341ab60bf01694a61008c001e298c51d8a1c18fe2930b179635149a3e20aae15362b44041056b01f9⟩,
⟨1445,0x1bd7cdd668c1c20c1050818407803b01c0080020005,11,0x3b1009b855709281224246993a024a6adca9b14c2⟩,
⟨1445,0xd90eb1f4db9a307083601820a9053028410e0780308104076031,32,0x24ac3bcc6ad069402dc02e02f81010018e14842d294c2001e28ac3f90a1c2a6c3e50c7f992d32746b7883c9ab70e986ae8d629ac8359a41e8b1a955c⟩,
⟨260,0xd6389282000e1060821c0d0031,54,0xb0891301bc44a0c93e15dd227a06106ad0d44202012500b70a1f0a3018042d29ab735746b0cd629abd03346b20130193a325a496cc7f9047359a6b78209907a20f204e47ca15a22a6c04107c40ad603f253080078a630fe4287063f93ac149858bcb1a8a4d⟩,
⟨313,0xdd56ea769db2108c03f01f008003c81a00b004101e00e006e032010006402800a,7,0x41442b710a733906734589039a⟩,
⟨505,0xdeb6ea41fc0fc04001e40d005b01f00ec070037,5,0xa67169a429c8570a77⟩,
⟨313,0xd6384041f00e106082400f206802080dc062005,36,0x213c2ba457501f90d3204e45770a77143e0480d5b062f356a12ecd5b852135b26ae88119acb209028645a60b49298402305168a2b0fe428ec50e13ad27585ef8be097c0⟩,
⟨1043,0xd6389282020e106082dc12007903801a0076031,8,0x9002f308091024145a5ef867a8c7f⟩,
⟨1445,0x1a6f12504041c208003c81a00c2038,4,0x1dce6b205cc1ac5⟩,
⟨1043,0x358f977125038418208703c81a0076031,34,0xce68eb80784415c2098a2e090063fc534069e0cc86ad83179ab5298402309d6162f19fc33d4d5b9aba0b4a3e2056b01392c6a2934526000f0208287051d8c7f⟩,
⟨1043,0x1ac7125038418208703c81a0076031,18,0x65219cd215e6b785e610122040409029084bb082628b463f93ac14985ef8be08104⟩,
⟨313,0xd6389281c20c104381e40d0031,27,0x40482400a1f14d01a783321ab60c0217e020985a51f102b5809c94c20118003c51d8a1c149858bcb1a8a4d2f7c33d40820c7f⟩,
⟨1043,0x6f5f3a20f804001fc0fa07803880f807803b01c00dc028005,8,0xdcc3f507d686b8023a29dccf08be2⟩,
⟨260,0x6b1c4940e1060821c0d0031,61,0xac12fec4798d4892f52bba4bb89391647227a35680b70f9a1f3a496c7c40ad115ac104c090062f143e6af4d5b9ab635746ad4d6284bb359064b42909ad931fe6b3485410af35bc404083c107a20f204e4be017c119fe5ef808216352c5e2934a61000f14c628b45158a3b143831fc9d60a4c⟩,
⟨313,0x12504001c20c104381e40d0031,49,0x146934403ca893e101320466b7497181f214c64eb0b178ed70a4217a009587f20412146456b113d1ab81a2492d88fe12ac55883a702f9024001d425d9ab5001e1a0c50e17071f101a786570c7f149818c0d5b1abd35866b1c08214c2⟩,
⟨313,0x9281c20c104381e40d0031,20,0x20242d24bdf013915ac3e2034f0cae0c60530829084bb356a6ad8d5e9ac3358e04105260c7f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨498,0x6eaf6fda9a07883841820ba05802a414009f048021c0e006102080f004001e,33,0x12662abe1c10abf9a49350468e4d1216d824f04bc888600c83008404c89e825b1d88086400793ac2c5e3b5c65714c209766ad4d5b1abd35865ef8c9d1ade⟩,
⟨2637,0x24a11884001820be05d02c01520a6050027c12c087,7,0x4d90a9e11342afe4b8cd1e162f⟩,
⟨2663,0x3c017e08e04001c20d805002000fe07603000f807803b0100074022005,7,0x3c3c7ba0c1c1e0c1bb806400c4⟩,
⟨2664,0x33a011808003e01e40f1074030417c0ba05b82c01520a004c024010e07801e00e006e01c,14,0xd1d1a232afe56a0a9e05820e344954b1781200c606ad8007925b⟩,
⟨2663,0x1bab0f004001c20d8050027c10007603000f807803b0100074022005,9,0x15721ee842bc7830a67019064e8cf09ade⟩,
⟨498,0x353424a070830415209004381e006e031,48,0x14d04034c7e0a3f2a781c685339a75149a558892d85e72e0e3e200f900d8040407f05318a2d145628ec76b8cae17d014642f4012b0d0618c0a610a1c0fe4003c83e9ade20f25ef880816350a4212ecd5a9ab6357a6b0c63f93ac⟩,
⟨195,0x4940e1060821c0d0031,49,0x17f614c26a4497a95dd35cc49f0c021013227a1a7c12d821924b6030c7c40ad515ac07c8d6f101020fa41e409c85e80256148434184bb0c606ad476b9635356c32b847f1abd35866b1c08213ac149828703f90a63298431fc0078956⟩,
⟨260,0x6eab58f9d004c01e40d006102080ec06e030,16,0x3392659858907940d3c333441f108417522f245739aca35b26b2c3181ab6⟩,
⟨313,0x6d3b645ac7d36e740494100070830416e09104382000f20720340160076037,47,0x2b9877010ae1e1e3a609b6118e232619c0d070d5a346e46348c6084f109c1e50cb499db2ac447888a899cc338e67340ff8b0e161a003c0618ba918fe4f785e4849c35846b14d641acd12ac152c5739ad2359418c0d5b14c2⟩,
⟨498,0x6eab58fa6d07c03841820b805b82c012208703801800b2019,7,0x3c5c3520ed727bc6b20d669ad5⟩,
⟨2636,0xdeb6df3643a9c12503e01e40f1070830416e0a8048821c10207e02c00ec06e028,38,0x8bf83ef231010dcc9a88f7228e64a08de99f6029868e8d1d9a371ab455ecc0e1791215c339867713de17d01270d61054b35a4506447f01200c606ad847e1ac52984003c4060c7f⟩,
⟨2636,0x3755ac712504001c20c1054024410e07903801a0076037,40,0x1ab443940a607c203fe64b45260ce1101804e40f917071eee3e200820630356c23f047f14c2001e030c8420ba918fe4f7824e1ac2358a6b20d6689560a966b2882418ff35aa4084d6c9acb⟩,
⟨2636,0x1baad6389282000e1060824410e07903801a0076037,27,0x59908cf1a2022a4443088911b72294597889b162f1498506481098ff35966b289ef0be809386b08d629ac8359a6b544ab054b⟩,
⟨2664,0x36a1a9a070830415209104381e40d006102080ec06e030,31,0x2d187d98eb822963f18ce491510acc6598a06820007341e5010c869e199a20f80460ba927bc2f245738a770240003c3418630356c6af4a611ac3⟩,
⟨3251,0x494100070830416e0b0054827c122087,5,0x10e5231e4f78b179136⟩,
⟨318,0x1b50d4d09282000e106082c012208703c81a0076037,24,0xf5a65a809f067b0e9c20741000cb32e0e3e205340630356c23f8d5e9ac3298431fc007895601862f245738a77⟩,
⟨313,0xdd509282000e106082a012208703c81a0076037,45,0x5a332c81b542e407940e9c207487291370d321a9009c97071f1018c00821ab611f823f8a6100c321082ea49ef0bc915ce29dc8241ad9359633605261ac7027c1270d611ac535906b34d6a89560a966b68d6e8c7f⟩,
⟨499,0xda76c875399d107903841820ba05802a412208703c81c80e2068030816008203e01e00dc064030,27,0x4390938140d101035683ca01f332d265dcce619ca3390671c58a14c2001e2ea49ef1ab735746b1466c162f226c2d947d09abd⟩,
⟨260,0xdd56b1c1c20c105802a412208703c81c40d006102080ec06e030,21,0xd5a2330361876b81f3357a0410a6113de35906b345f40bc915ce29dcd65104831fe6b54d6c9acb⟩,
⟨499,0x1b4ed646a6f3a019007082c015209e04c024410e08003881a009e04101f00ec070030,12,0x1bc427c83e419bd326a659ccb28794103a2f24d651ac7⟩,
⟨2664,0xda76b235360fe07082f01700b0054829813c098048821c0f2071034016009e04101f00f006e030,15,0x37884f91187337a2068ce5078216286ae8d629ac835a46b28d638cd8⟩,
⟨313,0x6ea8494100070830412208703c81a0076037,61,0x9f21bc467008c390ae10341d803ca074c160436083180d5a0d48466076b8a68235c6af40f98e2021d8462c8cc919b24b65c1c7c40104226c58bc09c8cd820686b64d690a4c35966b28d63813e15ce12705e48be8298425580619084175231fc2a593de35b46b74d611aba358a6b20d669ad5⟩,
⟨318,0x36f9b2212503c41c20c1054024410e07903901a00c2037,53,0x11c407f61d1c67d9a22341c2378cfb99f433e454f095a071a326a17a06ad11510eee0f90ce400740a9a053c0ff87c2161c0adc336069e107c333404600c3175231fc9ef1aca31fe6b1cd6188fe024018c0d5b08fc358a6b20d6689562984003cd6c9402⟩,
⟨499,0x1a9cd36e68849411808003841820b7058027c12208703c816006e020,10,0x6ad10e5029e1f080078ba918fe4f7831814c2⟩,
⟨2636,0x6d3b59024a08003c81e20e106082e016e0a8048821c10007903901a00b0037,41,0x35a1c40087cab50de2231c461803d9a0e26ce3568d1b918d11bc213c40e084e03e655888f1115132ee07fcce50b0d161c31fc00793de0c606ad847e1ac535905308d651ac7358623f84ab1402⟩,
⟨3283,0xd4e69b734424a08003841820b7058027c12208704081e40b0037,20,0x34766848abd936c2f2242b8677192d03e647888a8908427bc6b48d651ac7358620306708c7f⟩,
⟨4491,0x1b22d4de6884421e00c804702000ff07e83c41c20c104e024410e06002b0104078020,17,0x17af30da37882b202120e344f78d6698ff358e048031814c2001e5064a011a9f⟩,
⟨318,0xdd509282000e106082a012208703c81c00d0037,59,0x61c8c36969b1ee655388c591bd34e867d8d4f9a3a347668e0d1b8eab2af63d94bc89935215c33b8c94192d03fe334c6708c05101829300f917071eee3e2009f14022832408463f800f21084f783181ab611f86b14d641acd29844120c7f9ad535a46b28d6c9acb358e6b0c47f0956⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨498,0x6d3b4dc24a07082a00fe07903901c40d006102c011007403701800a004800a,26,0x43103c31f6c301c60c8c1313b439205a68afa11662ea466c0fa133b6671ccde99ca32d2673058a0c7f35946b1cd6188fe⟩,
⟨498,0x6d3b59024a070830415009104381e40e40710340184074037,56,0x1c304a508010e2013f027c86f112ac34b267d4d08936c2ae442b80f9071a07c866f42f4008100e84544ce519cd281a15343e1039a056e07fc58a0d5a0cd81a780b4883e0118030c5d493de024018c0d5b08fc358a6b20a61000f35a46b28d639ac311fc255866c0c7f⟩,
⟨2227,0x6c8b4db9a21250500230100070830413e09104382000f2068030016006e020,40,0x1ee03de4d380f2f341c55389b00c0629f627743ca140d11dc179c2f10d5a03e615340a7895601862ea463f93de358a6b20d6681200c6053080079ad235946b1cd61915123c45588b838f88⟩,
⟨2636,0xdd56a6c2000f8070830416e09f04e821c10007103401800b004902080dc060019,10,0x1a68d6800f6003cd669ad535946b64d659ac7⟩,
⟨2227,0xdd509282000e106082a012208703c81a00b0037,68,0x1c3055a894a10021c4027e04f90de2255867d4d08936034b653ec3fa13f627e823b88c61137281a3568526153c103822cccb499bd33b655888f1115133986728ce399cd03fe2c50589800f018642109ef0630356c23f0d629ac829846b48d650cd818fe3ddcb838f8803e404f8d6c9acb20906b1cd6188fe12ac04e4d669ad5⟩,
⟨3283,0x3755ba9dbd899c28210007903841b00d006082c014007903881a00c005602080dc048014,13,0xf65214e42b82c08b0533926598cb2996432d42ea466c1707⟩,
⟨4491,0x2000fe07903a01c40d004d01c00dc06002f,6,0xcde99ca13f02e804e48b4d⟩,
⟨4492,0x37adba908003c81c20d8068030416e0b005001f80f8060,3,0x3d9485710a7⟩,
⟨4495,0x375424a0a004001c20c105802a012208703c81a006e020,53,0xfb6168a090cce6918c2316378845311841808265c4ee87940f5a003c0618ba931fe6b48d650cd81eee3b5ca0687620e9c4394b838f8803e404f8d6c9acb20906b1cd618139226e4f7835208b311fc42103181ab6298423f0d629ac8359a6b544ab0c7f⟩,
⟨4495,0x1baa12504001c20c105802a012208703c81a006e020,45,0x2f900fa64a46699966231e1d388728ba918fe4f78c7f8120001e6b48d6b1ad135945c1c7c401f2027c6b64d659048358e6b0c09c8ed70d24503489b86a4116623f88420630356c23f0d629ac8359a6b544ab14c2⟩,
⟨4688,0x4001fe0e106c03401820a004f825811c060,5,0x1a70341c3dc49b61572⟩,
⟨6889,0xdebed3b591a9bcd1099c1c20d50680304178091047022010007103401580a804f02080c0040005,13,0x134025363788a28954613e40528ce013de0c605308d651ac7⟩,
⟨6889,0x6d3b645a9bcd1099c2000e106c03401820be05e02ec13e091044021c0f207103401800ac05402080dc060020,24,0x26c0684ca881a751ece3da03c39ae924a038807340f2e23c4454400793de35a06b34c7f9ad235946b1c66c1707⟩,
⟨6890,0x37adbaada76c8734426708003c81c20d806803041760a003c81c80e206803001580a804101f00f006e030012008002800c,25,0x1a7435443dc0bdd154e2ef43ee88538fc6215c16042bd8b050e3467241f3196632ca65903ca0ba935a46b58d688cd8⟩,
⟨6891,0x4001fc0f207403881a00b603e01c00dc05e01f,7,0x676cce38c19174027243b98b4d⟩,
⟨6890,0x6f5b755b4ed90e6884ce10007903841b00d006082c412207903901c40d006002d81580a804101b80c0050024010007c02800c,37,0x171130c65dc0bbd10ae35d66a7cd521a7134e469c07b8154e214e1c6824c0c040e58265c6039aea1752152c9ef1ac235a43360b838ef319f233e04771ac535906b34d6a8762⟩,
⟨6891,0xdebed3b591a9bcd1099c2000e1064830412208803c81c40d006002d8164082037018008003e005,26,0xcfb9a7525583d606f102431f6c11e45a287ad087a0528ce6996a32804f78d651ac719b03b5c34786920ec4172031814c2⟩,
⟨6892,0x37adbaada76c8734426708003c81c20d8068030416209103c81c80e2068030016c0ac05402080dc060028010007c012005,6,0xd75007d00e8048031814c2⟩,
⟨4495,0xdd509282000e106082a012208703c81a006e020,65,0x8601bf810780548fb635d42d144cb88710f5a1e50ce59968322264acc94030c05c86bb0d7585c80ec41d38d7488ee19f033e48c780c31752152cd6518ff0240003c66c0c7f1f1007c809f1ad93596412009c8ed70d1e1a4834c9ac73586503489b86a4116623f88420630356c23f0d629ac8359a6b544ab14c2⟩,
⟨318,0x6ea8494100070830415009104381e40d0037,46,0xd3a88451ee04fd89fa154621ca39a0ab111e21038203440e918f226e503435206920d1e3b5c45997071f1007c809f1ad931fe6b2c8240630358e6ad8d6188fc11fc530863f895621084f78d681ac535906b34d6a8139⟩,
⟨498,0x37559a3070830415209104381e40e00680308160082037,29,0xaf833b61d88ce399cd0e982c388c81ad920784084c7f9acb35946b1cd618b9f357a6ad88420ba935746b14d641acd35aa58bc9f58ccd⟩,
⟨498,0x6eab58e100070830415209104381e40e00680308160082037,34,0x8d98f9c1f364670d440d5a04006894d111a24344268800b7165e232046dc586902131fe6b2c8241aca001e4f78d641acd35aa58bc9f58fa1199a18c00f914c2⟩,
⟨498,0x3754100070830415209104381e40e00680308160082037,28,0x2d68559093a93e7347649e0d110d4533ec67d08a5919122a25034100020f04326b0cd6381f22984003c9ef1add35aa58bc9f58fa1⟩,
⟨498,0x1baa08003841820a9048821c0f20700340184082037,19,0x46c86a20d5a173e6af4d5b06301b0c1a7876b81f2199a53088420ba935906b34d6a93eb⟩,
⟨2227,0x3755ac708003841820b7054824410e070,6,0x8d7902135966b28b1793eb⟩,
⟨498,0x6ea8494100070830412208703c81c00d0037,24,0x11c646c86ae06890c603b5cd5b0b2504006af4d619ac7116632ccb838f8803e4530863f800f12ac44d89f5813e⟩,
⟨2808,0x1bd6dd56b1c2fc10007083641820bc054827c12c09104381e40e206102080dc060020,40,0x1c306378bf98e20319a30405a69786185842b83c3936b26d86a7cd2b1a0e04324434cf999f222964acc7ce0f9b1f2e530800793de359a58bc89b13eb359463fcd6a903c20906b64d659151⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨2808,0x3755ac7d3609282000e1060824410e07903401840b0037,55,0x3ed84e3897b13ea27e00f08df11bd8378810c918423302be0a9e071a0bd00f902a6808100e80548090005a0c6020f8d5b0200357a530800780c317524f78d669ad5027258bc9f5813e161a4120ce699db338e6608ce419bd33942c38d6c9acb359433600f90c7f⟩,
⟨4495,0x6d3b58fa9cd3684001e40e106c830415209f048821c0f207203881a00c205802080e806e030,32,0x31c03f34bcc15651a6840081de89e5045235a8d520d5a221a67c88a592b31f383e5c046000f27bc58bc89b13eb339a66f4cbb99ca161c6b2866c1151⟩,
⟨6889,0x1baada76c874da24a0bc84001f00e106c030415209104382000e2068030816006e018,29,0x3e40be0202003c918401540d346f10d6a03d035688cc14c218fe003c06193de356e6ae8d629ac8359a6b54b1793eb337a65dcce51ac3⟩,
⟨6889,0x3755ac712504001c20c1048821c0f2068030816006e018,54,0x7db09c713ea27e06f60de2230e0ee4533099714fe54f03c905f40ec41d503a6118f35d218c0a61008c001e030c8420ba935746b14d641acd027258bc9f5813e1f424120c7f9ad533926568ce399bd339465a4ce60b0e35b26b2cd650cd803e431fcd618af8⟩,
⟨2808,0x1baad6389282000e1060824410e07903401840b0037,57,0x11871bc41c686f8969c0e9807fc2c40e8f22a445608c783e41cfa452c8cc140d0b90020403a0d5a0a9a054815b81690ca00480d749ac315f0672c5871ad9161a63fcd65904835945308046000f01862ea49ef1ad035746b14d641acd35aa04e4b1793eb027c33600f90c7f⟩,
⟨2808,0xdd509282000e1060824410e07903401840b0037,48,0x2f1655383c3153c32d242b838d19cc339a559c1f21a9f35482c28c8398fd31f863ec03a012033e667c88a580580c6046448a8883e356c50341001abd04326b0cd638af82984003c0618ba927bc6b68d6e93eb027c33600f90c7f⟩,
⟨2808,0x6ea8494100070830412208703c81a00c2037,21,0x1ad92c8e6b2cd6511b2358e3568d619abd356c18c06c3069e1dae2be0a611ac8359a6b549f5813e⟩,
⟨4495,0xdd5099c2000e106082a413c09104381e40e206802c010406e030,46,0xb8713d32cd435689a10193103443988a31187282637884f91969337a6730ce50b0e03fe6b6458698ff35964120d650e20358e6b0c10014c2001e6ae8d629ac8359a6b54b178cd824b64664876119b2e0e4f7889b13eb⟩,
⟨6889,0xda76c87591a6c12504001c20c1054824410e07903881a00c0059,31,0x27c86f10e20230835700a519c00d241a3c344867b103a6ad83131abd2984003c061962f19b031fc65990ec23365c1c7c4113623303b5c9ef13eb⟩,
⟨6890,0xdd56b1f3a210007f83841820b70548258122087,18,0xd1611d6346e4658b7d157b2e2e46b8d629ac8359a6b54b1793eb23324f78d651acb⟩,
⟨306,0x6eab58e10007083401820b7054827812208703c81c40d0059028012408203a01b80c0040018,32,0x264661cca0193a077a6ba88aa92b30118003c66c10ec233644d8824119835b26b2c76b9aca27bc4facd5b07620e9818c0a611aba358a6b20d669ad5⟩,
⟨306,0xdd56b1c494100070830412208703c81a006e020,70,0x38005a429d468e0b7d05d32ef455ecb8b91ae32d26724c9d83bd0f3c66fccde19ba338027c86f11413026402300078ba9027258bc66c1199207841206b29ab60ec41db43a606300d484210a611aba358a36086ad11981dae6b207101ac335d26b64d659aca231e32cc0618c7f03e46b34d6a90ec23365c1c7c40af827bc44d89f5813e⟩,
⟨306,0x6eab58e24a080038418209104381e40d0037,68,0x28705740aeb14512a8c46a8c319a2234844794d1c1a3925c66ba8abd9717077a67004f90de2230820680990ef3356c35946c106301c4035683521ac335d24660d6c98ff35964120d6514c20118003c8421aba358a6b20d669ad5027258bc66c125b233243b08cd93de226c3b5c8c78cb32e0e4fac7c40af803e404f80618c7f⟩,
⟨306,0x375424a080038418209104381e40d0037,23,0x46c84718d5c0d1218985929ac3358e04c876b918f19665c1c7c40af803e44fac89b013e298431fc4ab00c3⟩,
⟨313,0x6f5c15009803c81a00c205802080dc060028,19,0x17782a687940c6020f8d5b08fc1f682d187e30c070b3a3ae05c60ba9325a65a8ce68ccd⟩,
⟨318,0xdd584001c20c105802a012208703c81c00d006102080dc060028,35,0x454495a874c33ee1d888e20ad820486404d668ef3359044dca068b98358a233047e1ab60c603b1c34f0ed702722d946668fa129842ea49ef1ade11f46b1cd6188fe⟩,
⟨498,0xcf03fc1c20b7050027c122087,3,0x4da08f11151⟩,
⟨2275,0x1ac9cd208843c019008e04001fe0e106802c014009c04c024410e06001e008003000c,9,0x186d1d22159073a05f0012e04940079901⟩,
⟨2275,0x3756100070830416e0b0054024410e07903801a00c005802080dc050018,41,0x187230da5a6c7b9954e11c610dc8a391bd34e867d8d4f9a3a347668e0d1b957b1eca5e4485790a8283233846700c05101840905881901359a6b20d6288fc356c18c0a6113de32746b78d5b88fa⟩,
⟨2776,0x49410007083041600a8048821c10007903801a00b0037,37,0xd5a02502378d6410200bce2138c7f9acd161c3ae03d88b10175265a8ce69aca358e6b0c47f0f7703fe23f034088e32e0e3e2009f00c32108255800794c2325a6b780990c7f⟩,
⟨2275,0x24a08003841820b0054024410e07903801a00b0037,27,0x6838d1b81f22af65e4485790a819c2338056c01ff11f81a0447194c2001e42109ef192d35bc5c1c7c4013e0264030c4ab0c7f⟩,
⟨2776,0x6eaf58fa9d08003841b00d006082dc13e09104382000f20720340180082037,26,0x7180c191f5838b07e30e7417402dd057d0b4f215e38849280f2e23c445448420ba927bc6734cf09ade32026b50d669ac8⟩,
⟨2808,0x1babdbeeb1c2000f207083401820b7058028010007903401800b204101f00dc060020,13,0xf65169e42a05d00c040f5a1e508420ba932d46734d6f0ed7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨4495,0x3757b50d91eb1c49410007f03c81e20d005e02c0100079034016c06e01f,20,0x2d783eec80110991f8c306458f0ba00ee62d3c5a590af21082ea4ce699e135bc6b503b10c7f⟩,
⟨5820,0x334624a08003841820b0054024410e08003c81c00d0037,47,0x91457090a81eca463c6f18e74230807e8427081a0ff02be03b1074c15b053080078ba927bc6b7847d1ac7358623f87bb97071f1004f809900c318fe3b5c471904535b46b18c809ad428324090d669ac8358a23f0d5b0956⟩,
⟨5820,0x19a312504001c20c105802a012208703c81c00d0037,24,0x1eca42bc8540ce119c05af0a0c902432026b34d641ac511f86ad89ef17071f1004f809900c312ac31fc76b88e3⟩,
⟨6889,0xce8668849410007083241820b0048821c10007903401800b2037,36,0x347869d4abd8f70215e55385a690a817403010a9e07ad0f2805283b1081d0e9c439489b940d001e030c5d48c7f27bc65a8ce69ade02645c1c7c40ed70d1e1a4831814c2⟩,
⟨2776,0x1a6dce86688494100070830416009104382000f207003401800b2037,34,0x17c83860e9c19a856c0b1928324090c809acd35901a5c6ad1ae9173c2ea463f93de325a6500ce69ade02646b1cd618f772e0e3e2076b8120001e1a2431814c2⟩,
⟨318,0x12504001c20c105802a012208703c81c00d0037,52,0x20484ad023c9acd070c10f4d6402f90b901a5c6ad074e1e6007c8cfb1a0e347868ecd1b957b2f2242bc8540ce119c030904060ad811f81a2434081200c605af076b88e32e0e3e2009f14c2001e030c8420ba918fe4f78c96994035bc04c847f0956⟩,
⟨1530,0x12504001c20c105802a012208703c81a00c2037,41,0x8a5138e078012e0de30bf417c00bd940d17306b1446608fc356c280c31807811c863b1434f08291dae2d9409c8fa12984003c0618ba927bc64e8cb519c035bc04c8d5b88fa12ac336009f0c7f⟩,
⟨2275,0x12504001c20c105802a012208703c81a00b0037,40,0x3e468380ff9a3711f855ec7da0b4f168c3f184271ad931fe3ae05c607b116282c2ca61000f018642105d493de325a65a8ce69ade02646b28d639ac311fc255866c013e18fe5c1c7c405fa⟩,
⟨5820,0x1babd63e9bc2000e106c030416e0b004881e40e2068030010406e030,21,0xb74169e39d07b28b1814226b50d698cc132026b34d641ac521084f7881a0b9e19b02ea4ce69ade⟩,
⟨318,0x9282000e106082c015009104381e40d0037,40,0x13e238846f194152826396458c0cc132026b34d640d5a0d121a5c3181ae9356c23f0b5e0ed711c65c1c7c405fa173c336081a013e2984030c5d48c7f27bc6734d6f0132358e6b0c47f0956⟩,
⟨1530,0x24a08003841820a804f824410e08003c81c00d0037,52,0x21323d9c58f0e2c169e2d2c8578e2024a03cb873411e222a242109ef19e119f04094d689ad031fe3b5c34786920d325c1c7c4069e281a35683448b0e339a6b780991aca18fe4080d639ac30c606ad847e1ac5298423f84ab1ac8359a4090a01013e⟩,
⟨1176,0x12504001c20c1054024410e08003c81c00d0037,70,0xc54184d30963ff4710021d2a9c5de82338fb61f9a2d3c82b90a809302d145d00c04132e020421e87ad0f28052817c85c80ec420743a705fa1f101a64349068f0d3c2c380619084175231fc2a5992d328065a8ce69ade02644094d689aca204063fcd639ac311fc6b0847701200c606ad847e1ac535906b348121402027c2558a61000f⟩,
⟨1530,0x1bd7ce804001fe0fd070834017c0b705002601220870300160082037,11,0x3cfcab911e222a20e7c0ff808c001e64b43181ab6⟩,
⟨1176,0x9282000e106082a012208703c81c00d0037,47,0x51b0c411727252a4794c338ef31ece1a6476b85fa281a5de86ad10a82e0e053c6710ce02104203066684980c606ad847708fc358a6b20d6690242984003c9ef192d35bc04c8d651ac7358623f84ab0cf919f031fca01013e⟩,
⟨313,0xdd584001c20c105882a012208703c81c40d006102080dc060028,55,0x5c04c4118e022505e64bcd9a4735486a30d501a9e31525de88578b1d359a04d87799ada359044dca068b2217306b18d6288ed119823f08010ffd356c280c50106301c863b1c34f0ed716ca04e47d094c2001e42105d4993a33806734cf09ade356e23e867c8cd8⟩,
⟨2275,0xdd5899c1c20c105882a012208703c81c40d005802080dc060028,39,0x6848a9901f210385de80ff9ab611dc23f07da0b4f168c3f188541ad931fe3ae05c607b1166e2c5058594c2001e42105d493de325a65a8ce69ade35946b1cd6188fe19f233e066c1707⟩,
⟨2840,0xdd5e7402000fe07082f81780bb05b82c415c0ac050026012208704001e40d006002c810406e030,26,0x991934334123dc0d079a7526c02114a7d91e2101a20743d6954e174027745a68afa169642bc5d4996a339a6b7876b9ab6⟩,
⟨3688,0xd3684001fe0e106c030416e09f048821c1000710340180090030,13,0x9f11c426b206f18d5a2826503472c92501e5c47888a893de⟩,
⟨6890,0xd6384001fe0fd07d03d81e00e106c03401820be05e02dc15c0ac05002740f8060,14,0xb8890a32a2a59d8d4f9aa429ce69c4d391a7034ea3d9c7b8154e⟩,
⟨2840,0x6eaf4db9d013384001c20c1058824410e07903881a00c005902080dc060028,44,0x4b83568a09940d35d45de8854105718082d145d007940f5a05283b1081d0e9c39a058c08ee0d241a3c34486800c606ad8a61000f21082ea49ef196a339a6b78d639ac319f233e0a0113f427ec3360b838ed7⟩,
⟨6891,0x3757b50d64eb1c1fc07903881a0082037,15,0x39d058d0b7416882d3c857908417526734cf09ade19b06404d6a1acd⟩,
⟨313,0x494100070830415009104381e40d0037,47,0x2dd073f90572e245e68d52186d34e269c07b38f6a2ef46bac5089ad319826404d669ada35906b18d6288ed11f82c6076b88e32e0e3e2009c8cd80930500867c0cf9027c6b1cd6188fe12ac030c5d48c7f27bc6734d6f0132⟩,
⟨318,0x1bd7ce80260100077030816008203c01c00dc060014,8,0xbbc15343ca0630107c6ad8c96996a⟩,
⟨1176,0x140040018408203c01c00dc06001f,3,0x1e503b10754⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨2275,0x1bd707082e01600a904c024410e08003c81c00d006102c010406e030,29,0x5de0a9a1e5032806300e9812608c81020161c63fcd651ac735866af409f1aba1f682d187e30c070b3a3ae05c60b10175264b4cb519cd⟩,
⟨2275,0x12504001c20c1048821c10007903801a00c2037,50,0xbb9918f2cd455fcb4e074c233c68e88731ada23205064d459a23221a40ec81213f2237032d0c809acd35906ae86ad0d5b232e6b1c6a21ac3357a6ad83180d860d3c3b5c47194c201864f78b17913627d604e45cf0ba918fe6734d6f0132⟩,
⟨2840,0x6eac2000e106082f016e0b0054828013c08804382000f20700340160082037,19,0x2ce0d1b92e331fe2868abd9717358e42bcd618b4d04003ae058814c2001e6734d6f125b⟩,
⟨2776,0xce809282000e1060824410e08003c81c00d0037,49,0x177030da48f07ba1a22354669d4d1d1a38347268dc971957b2e2e553885790a8169a30105d009dd0f281eb4592876215b020743a71ab62984030c5d4996a339a6b7892d8ed7163032cc8cc97071f10238c9f59136027204c89ef0c7f⟩,
⟨2847,0xdd5ec8f3a210007083601820b7054824410e0790380180082037,4,0x163e4090b1793eb⟩,
⟨2872,0xd4e69b41c20d805802a414009104381c80e0048,3,0x465c6ad0d44⟩,
⟨6892,0xdebeb233a20cc04001fc0f205e02d814009e04402080f806e005,17,0xa712f410484e30ee418322c785750b4d330e6784d629ac81b623788d619abd⟩,
⟨2275,0x9282000e1060824410e08003c81c00d0037,77,0x18552f304acc1220fc631bc2d648aa8fba319c4754ae315d623544080d11165935526a8cd1c9a3725c62868abd9717215e6bb010f8d611bc4461c2f8076d0e381d883a606301b041a2459c1ab735746b147101ac831fe6b3458f9aca358e6b0cd5e8ad81dae2c608760cb32332466c92d97071f10238ca61000f01864f78b17913627d604e45cf0ba918fe6734d6f0132⟩,
⟨2776,0xdeb82000ee06102c010407803801b80c0032014,6,0x2ef07940a9a1940c96996a⟩,
⟨318,0x37afb22cdd04001fe0e106082f015209104001dc0e2068030816008203c01c00dc060014,29,0x10022f30280cd520d6a346e3568abf93d32ae455943a6063015b063fcd639ac3357a126009f14c227bc65a8ce0162f27d6415cd641acd⟩,
⟨318,0x9282000e1060824410e08003c81a00b0037,51,0x59dc8d6978a2f0c6888d519a802a9c461cd1c92e310342868abd97171966496c3d897071f1004f8d5d10af1f685e445a68b461f8c4154603859d21503ae05c60b37161653080618ba918fe4f78cb519cd35bc04c8b17913627d604e481a08e3⟩,
⟨2840,0x37ae07f03c81a00c205902080dc060020,6,0x66507ad169a2be8cb519cd⟩,
⟨2847,0x6c8b4da0e105c02c01520a0048823810e048,8,0x229849c06ad1ac831fe6b34d639ac3⟩,
⟨6892,0xdebe9b42000ff070830416c0a904f824410e08003c81c40d005002400e006e030,31,0x3f6cb80825c1ab4478c958914c2f304db0cfb1aa435186838d1d9a372afe5e444e60b1f2ae455948a8800f21084f78b17913627d6400850199c0⟩,
⟨6893,0x1b220a004001fe0e106082a413c091043820009004101b80c0040018,25,0x177321c817d09e99270281a6ae8b4e0d5a358a4548d640b1f31fe6b349ef162f226c4facd639ac3357a6ad831814c2⟩,
⟨6893,0xd4e09282000e1060824410e08003c81a00c2037,42,0x57009f50f5a37883b111842c8c1d302fa11b235743568d6293de338058bc9f58ed735866bb4d761abd356c18c0a610b651f42390c4718ba9215e2c604148d860d3c04f809c996a35bc04c80618c7f⟩,
⟨6892,0xcdd09282000e1060824410e08003c81a00c2037,36,0x168a1eb412e076223081d302fa000f27bc65a8ce6962f27d63b5cd7610af163020a4d5e9ab60c601a78a610b651f423618721813e11c604e4d6f0132175231fc0619aed⟩,
⟨6892,0x9282000e1060824410e08003c81a00c2037,12,0x2c8c46c86ad9aba35d86b20d768d8627d604e476b813e⟩,
⟨6889,0x1a9cce86688494100070830412208704001e40d0037,56,0x1e1e10f07ba046c34ea280c9718e592e2e3d94aa710af215025ec5a68c04132e2e8059287940f5a35680a507810b901d88d74881d0e9c003c0618ba918fe4f78ca0196a33806734d6f0132226c238c76b925b19665c1c7c41aec27d604e4344868f0d2418c0a61013e⟩,
⟨6889,0xd4e6688494100070830412208704001e40d0037,26,0xb35170e235a4b8cd1290e61e6050346ad1abd35d21a2431814c2226c4fac76b813e24b6466cb838f8835d84f7809c9ac5⟩,
⟨6893,0xbf02000fe076038813c07c01f,2,0x3b78c0e⟩,
⟨6894,0x6f5f5360ce04001fc0f2071034010406e01f,13,0xb1a1f6a39d07101aed1f8c2e805ba0b4d17526734cf08762⟩,
⟨6895,0x10007f83e01e00e106c030416e0a9048821c0c0037,36,0x28706154c3695d02f304ac495998de31c62d648aa97fb23aa5718a2915d6235468887981aa934f66908d1c1a39346e4b8c50d157b2e2e58bc89b13eb24b6466c8cc93de⟩,
⟨318,0x494100070830412208704001e40d0037,47,0x27e07ea0de304b86ba48c2074c10346ae8b5e1aee358e6b0cd5e881d0f5a2e805a68afa215e6bbc8760cb323365c1c7c41aec1dae04f881a08e32984003c0619084175231fc9ef196a33806734d6f01322c5e44d89f58139⟩,
⟨306,0x24a080038418209104381e40d0037,42,0xa4617b127e66bbc959914c256847948aa91d52b8c46a88d69a2235466a00d329a39346e4b8cabd91992336496c85790a82e0e42046708ce02104333409f13eb226c58bc09c813227bc530863f9084⟩,
⟨313,0x6082a013009004382000f206802c010406e028,7,0x411c5868b10117c6b1cd6188fe⟩,
⟨318,0x3757a6f08003fc1e20e806d03601a00c9058022010e08003c81a0070037,12,0x2db62e84d450b4634923f30894111d358c6b34d641ac5⟩,
⟨318,0xdd5e9bc2000ff07083681b00c905f02c014009f04382000f207203801a0070037,17,0x128a3512691cd089a10227604f8c021008204c6b18c809ad3359a6b20d629572⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨2252,0x4001c20c105802a012008704001e40d006102080dc060028,63,0x6964d508e182f025ff47108fbb1bc6102420501e0013e229480100dd1ffe2c88501813e2ae455943a6045908f254f085785fe0f0202b409a9acd16306700cb519201de66b68d641ade17306b18d628b9f1198335047e04bb356c18bc3180e430d3c2d944028fa1001e42105d49ab711f43b5c09c94c2⟩,
⟨2261,0x1a6e12504001e40e807083601a00c906082c01500a004f821c0c0028,8,0x2afe5dc879b08d52ac43ddcb838f88⟩,
⟨1907,0x17e04001fc0f407902d810406e01f,3,0x2c783b98b4d⟩,
⟨2275,0xdeb6ea44ce17e08f03f810007902d810406e02000f8064022005,5,0x10ae0ee616b006085c8⟩,
⟨2275,0x375424a08003c41c20c105802a014009004382000f206002c80dc060028,48,0x231832f885807ad0b5416b03b108e3325a65a0cea993b33b61720c959928324e1d3810308d53008607063f800f275a4eb076b97071f106b2cc7f884909766ad435210840d3218c0d5b08fc358a6b20d6694c2358e6b0c47f1ad5⟩,
⟨4746,0x11807802000fd07903841b00d0060828013e060,2,0x7b40f62⟩,
⟨5820,0x37adb4ed646a6f2ec10007f03c81c20d8064830417c0b8058028013e09004001e40e206803001580820370180080010005,15,0x6724582991c3234015c9451a74347868ecabf9791215c1e1c9d693ac⟩,
⟨6889,0xdebe7404ce09804802000f206802c8104060005,5,0x1e3339a65a8c968ba9⟩,
⟨6892,0x1bd6dd4eb235379d008003fc1e40e106c03401820b805b82c014009f04381c40c004101c00c0040011,16,0xe081358d1e053d180869d4710118c1ee23cdca611ac7356c1ddc8581572⟩,
⟨6894,0x6d3b591a9bcbb03841a20c904802000e20680180080010005,9,0x9f2337c3788710191e2ffa5ffc02b93ac⟩,
⟨5820,0x6f5b69dac8d4de7402000f207083601920c105c02dc1600a004f824010e08003c81c40d006002b010406e030,14,0xb5e1aec2ac42ea49d69aee00ea12ec3181ab5356c2124a61000f⟩,
⟨6892,0x1baa12504001c20c105802a014008704001e40d0037,56,0x231832f858287ad0b5416b0ce5996833aa64ec2e40762325664a0c93874e040c5af0d77101211c64eb476b8f772e0e63fcd6c9acb10921a9084206920d326b1cd6188fe00ea12ecd5a8630356c6ba447e1ac535906b34d6a8f88119804e44ab01320186003c63f94c2⟩,
⟨6892,0xdd509282000e106082c015008704001e40d0037,22,0x186071a0e9c54d8aae1aec00ea12ec3181ab5356c23f0d629ac8359a6b54a610c7f001e25580618132⟩,
⟨6896,0x6eaf6a1b23d63e6902000fe07903c41c20c105f02e01600a004802000f206802c810406e030,22,0xbc4154e353e20407dd9a380f5a3f18abf8ba02f222be85a78b4b215e53088420ba932d46734d6f1ad4⟩,
⟨6897,0x1a6fcd2047022010007883841820b805b82c014009f04801800b20410180080030005,14,0x3da8de31ab660ccc020f550be0032425d862f29843b5cd641ac5⟩,
⟨318,0x6eaf58fa6f08003fc1c20be058028013e08704001e40e006802c80e006e019,12,0x27c3bcc6ad869c0d12421076b8b9e339a6b78d641ac5⟩,
⟨318,0xdd5eb1f4df9a408003841820b805b82c01500a004f824010e08003c81c00d006002c810406e030,41,0x2c708f202809b40de306da6838c198e591ab668dc7aa8ad7109e20403fc04bb35e218bc09f1af0204c5308046000f1dae6480c9d0b9e339a6b785d49ada358c6404d699acd35906b148f11562⟩,
⟨318,0x6eaf58fa6fcd204001c20c105c02dc1600a8050027c12008704001e40d006002c810406e030,28,0x1c5e388412e12431ec268385019a3c346e3964abf8f652f2255c86609aeb206804f8ab1000f1dae6700d6f1ada358c6404d641ac5⟩,
⟨278,0x69bf3741e008e046022010007e83c41c20d8068828013c0980480180082037018007c028005,5,0xd5b30080458d628811⟩,
⟨318,0x375626708003841820b805802a014009004382000f206802080dc060028,57,0xe21305a271412e0a0320480458d3a1a3b2af62d3c85408a5168a2e8060209971814166872c87ad0f282be03b1074c0256174c3c08811027c42105d49ab711f46b1cd6188fe1dae2330b839920325a64e8cb519c0339a6404d6a1acd35906b1447e1ae935bc04e400794c2⟩,
⟨318,0x9282000e106082c015008704001e40d0037,24,0x2561d302e981882ab8213009f19cd32d464b4d6f1aec1eee3e20466013911f45308007895601862ea463f8132⟩,
⟨2252,0xdbe6b2023811808003c81e20e106082c01520a0048021c0c205802080e006e019,12,0x976198c05c000f275832b84029ab735746b14d6414c2⟩,
⟨2775,0x2f20b604001fc0f204101b80c0040016,10,0x53f85b80f282d3457d0ba932b4671ccb499cc⟩,
⟨2775,0x24a0bc82d810007f03c818406e0300100078030006,17,0xbc021323048750027615ae1e205a68afa33b66484ce719c70f0265a4ce60c7f⟩,
⟨2775,0xdd509282000e106082c014009f04382000f207003401840b0037,52,0x221c44ecd111a0e347868e4d1b957f2aca55c88570ad735ca12ec31788cc20224048009000f01862ea49d6962f027c63fc5869047100a6adcd5d1ac535906b345880b651f426734c9a99c816246b64d659ac7358632b8a61108418fe4eb00990777⟩,
⟨2808,0xd3767442f20e104001fc0f207203881a00c204101b80c004000a,16,0x139225e860c89971c901e481e00b4d15f42ea47d099db338e1e04cb499cc⟩,
⟨6892,0xd4e09282f211808003fc1e40e106082c015209004001e40b00370180080032005,16,0xe3254f01f2019500e812ec02400b802402ea46570c7f29846adcd5d1ac5⟩,
⟨2775,0x6ea849410007083041600a004f821c10007903401840b0037,42,0xb06157f1ab46b9407e04bb0c5e6bb0ab290ae15f02b5c046000f01864eb4b17813e31fe2c34d5b0b0c208e2014d5b9aba358a6b20d668b10339a2c48d6c9acb358e6b0c65714c2210831fc9d60132⟩,
⟨254,0x375424a08003841820b0050021c10007903401840b0037,59,0x5b306f11a8b0a744048aee964701a803546ad097a01fc29984cb8a7f0f3612603b104bb0e98065856b878132d26474cbb995a33986728ce38b1235b26b2c00780c321082ea49d693ac027c2c34d5b0b0c208e6b1cd618cae100a04c8d5b9aba358a6b20d668b1018fe53085b28fa1⟩,
⟨254,0x24a08003841820b0050021c10007903401840b0037,49,0x1a9f2f143ff4d1c00b40802027cabf84bb2f222614616062f21501e5056c105120aa21cc603859d1d702e30ce6996a32746b7807f000f01862ea4b17813e356c2c308239ac7358632b84028132356e6ae8d629ac8359a2c4063f94c2⟩,
⟨254,0x12504001c20c1058021c10007903401840b0037,34,0x59a017a339264d42f8196632ca02e00c404bb0e980658a9b155c01fc201400780c317522c345861047358e6b0c657013229846adcd5d1ac535906b345880c7f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨2775,0xdd509282000e106082c014009f04382000f2070034016006e020,61,0x133b264217c0b661452029e1e1839615a82d12356885707ab35126824cf49a22183658309341a3a347068e491f90112024003c06193ad2c5e63fc5869ab61618411cd5b9aba358a6b20d668b1024b604f8ce6996933982c48d6c9acb358e6b0c65714c2210831fc9d601322ac45c1c7c400fe⟩,
⟨6892,0x6d3b643a6ece889282000f2064830416e0b0054828013e087,4,0x247e5830b23962f⟩,
⟨2775,0x6ea849410007083041600a004f821c100079034016006e020,32,0xc5e053c0ff0ad7001e42105869ab735743568d761ad935965c1c7c400fe356c2c308239ac531fe6b1cd61813e27586b20d668b10195c31fca610132⟩,
⟨6896,0xdd56b1c3820f205f02e01600a9053028013e09d04b024010e070,14,0x9b0113429f6443860d901120244eb0d659a3c341c68dcd111a39⟩,
⟨2775,0x375424a08003841820b0050027c10e08003c81a00b0037,40,0x1ad00d34d78084f10202b5c1b78d5a35d855888f1008c001e030c84213ac2c5e63fcd5b0b0c208e6adcd5d1ac535906b34588125b2e0e3e2007f013e35b26b2cd639ac3195c31fca610132⟩,
⟨6897,0x65d841211004801f00e807003401940920300160090040005,5,0x860131608843da99b1⟩,
⟨6897,0xdd56a734db97610484402000fd07083701a00c105e02c01520a6050024010e07c03a01c00d006001800b0048020,25,0x17d82d98602097d1a8b3494690879412962bba44f46ad1af11f74633493710112024003c9d6162f35b26b2cd639ac3⟩,
⟨2775,0x1baa12504001c20c1058028010e08003c81a00b0037,77,0x18491ee66030d3a92f52bba591c935913d1a7638807e68d5a0a7a11380441af11cb202b405a045a214e25e860209971814301c438879401701d8825d87810e9806584088ad732d26474c9a99cc33946720ce399cd16246b64d65808c001e030c8420ba9275a4eb0c7f8b0d356c2c308239ac7358632b809914c2356e6ae8d629ac8359a2c4063f925b2e0e3e2007f013e⟩,
⟨254,0x12504001c20c1058028010e08003c81a00b0037,33,0x1a0e26d068dc89a157f215e4418ab111e2169a415c42708111d701ec4ce6996a35bc2b5ca6100c3026458bc09f1aba358a6b20d668b1018fe5c1c7c400fe⟩,
⟨254,0x9282000e106082c010e08003c81a00b0037,35,0x25c59a009e339264d42f8196632ca02e00c404bb0e980658a9b155c109803f8d5b9aba16182c34d62904735906b1cd669ac3162032b8a61000f01862ea463f8132⟩,
⟨2775,0xdd56c841e20e105c02c015209804381e40c2059,7,0x6b1c7649ac3357a6ad8318069e⟩,
⟨997,0xdd56b1c4ce24a08003041600a9050027c13009004382000f207003400c0040018,33,0x9e07ca17c00928d5a24d06bc0d76123f357a12ecd5b062f0c6031fc00793ad275858bcd5b9aba358a6b20d66925b23c45588b8398ff35aa4044d6c9acb⟩,
⟨6897,0xdd56b1f4d8140080030417c0b0054829814009f04c025812008704001c008203e01d00e0060019,10,0xabf9af01814277433b162f31fe6b54d5b1abd⟩,
⟨997,0xdd56b1c49410007083041600a004f821c10007903801a006e020,52,0x24dc0388bc88fba214e3f188288c0717406724c9a996632ca6bc432385e70bba178825d812b356a6ba4d5b0683357a1a8834c83e535b24044d6598ff001e030c8420ba918fe4eb4d6a925b23c45588b838f8815ae404807f162f027c4eb009914c2⟩,
⟨997,0x6ea849410007083041600a004f821c10007903801a006e020,30,0xa348f2a344057749759013227a35703448630356c6af4d619ac707ca55888f1125b2e0e3e2056b901229844eb0099162f027c3b5c07f1add⟩,
⟨1607,0x6df3645ac7d36e5d81c20b805802a412008704001e40e20680308164060020,33,0x1982337610604f9008100e838806f11aee2ffe39ac8939a49344a68909391647227a3bcc6ad0ebe1b0c3a1474f000f27583b5cd681ac8359a63fcd6c9ac3⟩,
⟨4357,0x4001f00f207803a41bc0c806082f016e0b0054828013e087,7,0x683889d9a37220a55fcb179562⟩,
⟨52,0x6f5b753b22d6389281820bd04c02000e2068030012407403000c0044010005,18,0x1a0513080c027c0d085f0214e261ca9e179118fe6adcd5d1ac535906b34d5b0630⟩,
⟨52,0xdeb6c8b58e24a08003841900c1058028013e08704001e40e206803000e806e018,35,0x441450d00342ae40ef463f80c321084eb409f103431fe411c1b7808c001e14c46ad17071f1012ec3179ab735746b14d641acd02646b0cd5e9ab60c60530876b80fe⟩,
⟨52,0xd916b1c49410007083201820b0050027c10e08003c81c40d006001d00dc040018,23,0x27c4bd02cf05b8648001a0c7f097618bc1b78d5a357a6ad83180132298402300079ab735746b14d641acd⟩,
⟨52,0x36f9b22d6389282000e106082c014009f04382000f207103400dc040018,44,0x1bc41ed47b59572323a69d45811967149a1e045f400341ab46bb0ab111e224b65c1c7c4064735866af4d5b062f0c60530863f80c321084eb49d601322c5e04f876b80fe356e6ae8d629ac8359a40d0c7f9ad9⟩,
⟨6898,0x69b049414008c04001e40e106082c014009f04382000f2071034018006e020,38,0x9450e5934e80374d1e1a3b12f655fcc8e99bd180c265ca9e19ca041408680f1878101864eb4b17813e1dae03f8ab117070bce04aca610ba918fe003c7c404bb356a6ad8d5e8132⟩,
⟨6899,0x369da6c12504001e40e106082c014009f04382000f207103400dc040019,44,0x2f0c6a7c50d0fba01c468e08570fc6180e55fc5828ba02f226724c9a8cd732cc6594cb21af20976179cd5a812b35d26ad83419abd2984003c0618ba918fe4eb49d601322c5e04f834915622e0e3e2034f00fe⟩,
⟨52,0x6eab58e24a08003841820b0050027c10e08003c81a006e020,30,0xd7496bc35d81a90d619af32e0e3e20349069e00686b64d6598ff298431fc00780c321084eb0099162f027c3b5c07f1ac535906b34d6a83e5⟩,
⟨997,0x6ea849410007903841820b0050027c10e08003c81a006e020,20,0x173c672481d196635b26bc8d798ba907ca1a7807f06830c606ad8d5e94c235866b1c01a0c7f⟩,
⟨52,0x375424a08003841820b0050027c10e08003c81a006e020,32,0x2b4c573cd10110628d263f01f2956224b617a089e9707025635707c406830d121a783181ab6357a6b0cd6380342984003c5d48c7f026458bc09f00fe⟩,
⟨997,0x4601e00e806782000f207803841bc0d806402f816e0a004f824010e060,4,0x27523dc49218f61⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨52,0x1baa12504001c20c1058028013e08704001e40d0037,57,0x18e02b4e491cc6695d62dfe50fc7ae13a91ee05144aa314682ad455b41f2903434bc69d0d111a2c341c6bc0b061a3c347668e0d1c9a37109e63fcab111e224b66b1cb839ac31f106af44010810100a212401a1ab735746b14d641acd35aa530863f81322c5e04f876b80fe⟩,
⟨5820,0x1a9cd3684702000f206082f81600a9050026012005c0240080030005,13,0x5f0019012eca9e0c0a0c5e55fcd5b960c35743568d62962f⟩,
⟨6898,0x1a6d08e04001e40e807083781820be05802a414009f048021c10007903801a00c205c0240104040018,20,0x221e44ecd111a0e347268dcabf953c026a6adcd5d1ae720486b34d6416bc2984003c5d4962f⟩,
⟨6898,0xdd584001c20c105802a414009f048021c10007903801a00c205902080dc060020,33,0x180424f03568d531ac82ace4024c8098fd31f8638cc6d9af2358e3510d6195652ae46af48579ab616302c846c30ec40d3c530876b993a173c6734d6f0ba9⟩,
⟨6899,0x1ac8ce8e5d822010007083601820b704f824010e06002480e8060020,19,0x3cdc6de0e20083802b4168853100700dbca61008c001e6b0cd5e9ab735746b14d6404bb⟩,
⟨6900,0x35919d112504402000f207083601820b0054828013e09004381c80e006001d00c0040018,15,0x583091f8d5a1a886bcc3179ab735746b14d6414c22c5e5c1c7c41abd⟩,
⟨6901,0x375626706082f41000790340104060020,8,0x18542e843ca179118142ea4cb51ade⟩,
⟨2786,0xd91eb1c382178079030416e0b0054821c10007903801a0070037,7,0x2b8880a902421086b6881d8b9e⟩,
⟨6902,0x9282000f207083041600a004f821c10007903801a006e020,34,0x3448d5a35e86b20d668ae22c183b5cc900b9e339a2ea43c0996a358e6b0cd5e9ae935bc003ca61157f35ea5588b838f8835e400d007f0132018631fcb17813e⟩,
⟨6898,0x49410007083041600a004f821c10007903801a006e020,18,0xa349af6346e55fcd7a956223c4496cb838f8835e431fc06181322c5e04f807f0034⟩,
⟨6902,0x4702000ff07903b81c20c105802a414009f048021c10007903901c40d006102e014009004101b80c0040018,35,0x5e1809b18c4356e63808889aba2f3044ec6ad9a9f34446a90d07160c347068e4d1b957f2f222730d669ac835b45af081d800f175258bcd5e9ab616425308ab91565⟩,
⟨6902,0xdd584001c20c105802a414009f048021c10007903881a00c205902080dc060020,35,0x6a7cbc71791354a2730bcc18ff31fa63f0c7d9af6358e6b0cab29572357a3ff480110af356c28084f28b18164236187218ec40d3c5308c9d19c0173c6734d6f0ba9⟩,
⟨6898,0x24a08003841820b0050027c10e08003c81a006e020,49,0xc0e169a2be87101aeb215e55a8ab90f0f35b40f94b06103b34bc69d0a349a0e358e68f0d1d9a37358655fcd5e956223c4496cd7a9ae92e0e3e20d7b103435e4530800780c3026458bc09f0ed701fc67845cf19cd35bc00d05d48c7f⟩,
⟨6902,0xdd588c03c01a80ce06302000f207883841b00c105e02dc1600a9050027412008703c81a00c0037,11,0x4c845a5933b28a4576450d0f5a2b505964b17925b⟩,
⟨6902,0x24a08003841820b0050027c10e08003c81c00d0037,63,0x4264bc20b1e28d02d3c5a590af2ada55c878783e5204a6bd84080802356e6ae8d629ac8359a2b888420ba918fe6b449d60ed7339a6784d6f0034358e6b0cd5e8849298404c84271a3c341c6888d1c99e934126a7cd1c1a7434bc68ecb061469346e496c8f1084f2ac45c1c7c4082901fc6bc8b17813e⟩,
⟨52,0x12504001c20c1058028013e08704001e40d0037,47,0x30385a68e2035d642bcab515721e1e0f9481a1af635b4583081d9a5e34e851a4d071a3c347668dc427956223c4496cd63970735863e20d5e882910921fe8d790b9e33c26734d6f003429842ea463f81322c5e04f876b80fe⟩,
⟨1607,0xdd569b41c20b805802a413009004382000f20680308164060020,15,0x191c809062f15ae1a789d61acb358e6b0cd5b9aba358a6b20d669ad5⟩,
⟨33,0x6d3b591a6dce8e5d84ce10007903c41d00e106082fc1600a9050024010e08003c81a00b204101f00dc060020,28,0x32d00084c8f191c01401ed46f116b906de58ac6ad124b249c5c3867e94c20118003c9d6162f1dae6b0cd5b9aba358a6b20b8384bb⟩,
⟨2775,0x1b7cd90eb235379760e084001e40f107403841b00c105f02dc1600a9050021c0c0049018007c022008,27,0xb072c8de22db03d10c7114662270167843a110e2b505be8d449a742bb86888d160c1b347868e8d1d9a39346e003cb17925b⟩,
⟨1525,0xdd56a6c49410007883a01c20c105f02c01520a0048021c1000790300164092037018008003e018,39,0xf9804f85f0024a1e504c3953c181455fc56b85f506de35e06ba808c001e2ea49d6162f1dae4120d6598ff358e5c1c7c41ab60c6012ec3179ab735746b14d641acd35aa53083b10c7f⟩,
⟨33,0x375424a08003841820b0050021c10007903801a006e020,42,0x79495dd300844f46ad05f500421d883a61ab60c5e18c035110112024421076b98ff35b26b2cd639ac3356e6ae8d629ac8359a6b5492d97071f10191c101003418fe003c07f162f0264030ca61013e⟩,
⟨1525,0x358fa6ece8e5d81fc09004001e40e40710340124082037018008003e005,11,0x648004403bd0f022c0829a008c21084eb481a04bb⟩,
⟨1525,0x369dac808003f81e40e106c02dc1600a9050027813009004382000f207203881a00c004101b80c0040018,30,0xcdf991f13e4034c6f10e202ffa5ffc72c8f29344a591c935913d1ab417d425d874c356c18bc31813ac358e6b0c101000f356e6ae8d629ac8⟩,
⟨2818,0x1baa13384001c20c105f82c01520a004f024010e08003c81c40d005902080dc060020,50,0xb4b079e319a27c886c976b1bc44df47101a9f2cc86a60cf697fd2ffe6884d1012692c8e49ac89e8ef30d481a642fa97172e1c5a985ac0c2c21082ea49d693ac1dae4120c7f9ad935966b1cd619ac8359a6b543238202001e58bca611707⟩,
⟨3908,0x34dd9d1cbb05e4120080028010406e030010007c010005,7,0x1e0401a9969323a6730ce504bb⟩,
⟨44,0x6f5b753ac8d4de7472ec2670bc05002000f207083041600a004001f80f207103401800b204902080dc06002000f8044010005,21,0x4fc1b7822888c6097a00582e80602099710e216683d687940f022ea476b9ac535905c1c3b10534⟩,
⟨44,0x6b235379d1cbb099c28010007903841820b0050024010007e03c81c40d006002c8124082037018008003e005,15,0x6480044002c0f024eb47a2053409760dbca61008c356e6ae8d629ac8⟩,
⟨44,0x1baad4de7472ec26708003841820b0050024010007e03c81c40d006002c8124082037018008003e005,29,0xcd31b78029805107b501a40b28c8e9967005814d01b78d78298402309d69ad635a24eb076b98ff358e6adcd5d1ac535906b34d6a84bb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨44,0x375424a08003841820b0050021c10007903400dc040018,50,0x4800740be06bb8a9e0f292afe4b8cb23960c227a356801610b009761d30d5b05f50c5e18c09d60ed7209063fcd6c9acb358e6b0cd5b9aba358a6b20d669ad524b65c1c58100211f10191c101000f2c5e530801a00fe027c04c80618c7f⟩,
⟨33,0x1baa12504001c20c1058028010e08003c81a006e020,50,0x3b1079e0e9827c83cf8de21c4054f0bc897fd2ffe3964abf92692c8e583077986a40d3200b058100212e0e3e203239aba358a6b20d6c98ff359a6b2cd6a80c321082ea49d693ac2c5e04f876b80fe358e6b0c101003418fe04c800794c2⟩,
⟨44,0x6f5f4dd9a304f026012008003081400820370180080030005,10,0x25d80d10c5e1d30d5b9aba040c64b43c0996a⟩,
⟨1525,0x6f5c1c20b805802a413c098048021c10007903801a00c205902080dc060020,14,0xd66902435906b9cd62802c16423618721869e001e2e78ce68ba9⟩,
⟨2818,0xdd5ea7334610007903841900c105b82c014009e04802000f206803001640820370180080030005,31,0x42bc7b28b4d215039645d00c04006a1eb43ca04bb0ec40dbc317874c356e6ae86ad1ac501182ea476b820232406734103192d29841e04cb51ade⟩,
⟨3283,0x1babcd184001e40e106403041780b705802a414009e048021c10007903801a00b204101b80c0040018,24,0xf5a2e806160b4f2afe2868571101535a86b34d640b0221082ea4d639ac30404003ccb519cd0bea6b78b1794c2⟩,
⟨3283,0xdd5e68c2000e106403041780b705802a414009e048021c10007903801a00b204101b80c0040018,38,0x7918e591808378801a87940f6a12ec3b1036f0c5e1d30d5b8d5a35766b20c6619003202638cc6d8cd301182ea476b9ac735860808c900206325a003c3c0996a0bea6b78b1794c2⟩,
⟨3908,0x5e028008003f81e40d005902080dc060020,5,0xba00f5a2d3457d0ba9⟩,
⟨3283,0x24a08003841820b0050021c10007903801a006e020,30,0x66986891b5a351050d012b0ba66bd4b838f880bea58bc09f0202006804c800794c2325a2e785d490af1e886734cb51ade01fc030c63f8021⟩,
⟨6898,0x6f5c1c20b805802a413c098048021c10007903881a00c205902080dc060020,30,0x7178e2104b85ffc88f91272c1a5918c808fff227a3bccd6d1ac81ab62e60d631ac5005827945908d861c861a780078ed733802e78ce68ba9⟩,
⟨6902,0x34dd9d1cd1844013c09804801c409203a0180080030005,6,0x44062f0e986adcd5d008c⟩,
⟨6903,0x1a9dcd208c03f819c08e04402000fd07603841b40c805e028013009003881640920410180080030005,15,0x4c986e917800be010dc6f180b401920b3c3da84bb06de18bc0461ac8⟩,
⟨6903,0x353a2300fe067023c11c08804001fa0e106402f014009e04c02400f207103781b40b204902080e806e030010006002c005,15,0x26ac2361781087a378c3b10bbd0e9a6adcd7b8ef31b0a4210d640ffd⟩,
⟨2818,0x1bab08003c81c20c806082f016e0b0054828013c09004382000f207103401640820370180080030016,46,0xbbd18a9247855382fa1aba1ab66bdc7fe8a03140439647b50cc135902c0876b992032746500ce0078120686bc8b17812b29842ea4c96800f346e68e8d1e1a2234726824d4f9a3834e868ecabd90af1e886734cb51ade⟩,
⟨2818,0xdd584001c20c806082f016e0b0054828013c09004382000f207103401640820370180080030016,15,0x5fecc7198db1604421081a0a1a34f068e4abd90af1e886734cb51ade⟩,
⟨2818,0x6eac2000e106082f016e0b0054828013c09004382000f207103401640820370180080030016,37,0x610033a301053d8e9f15be42a05d0967610e844206ac15a62c1844f46d68b020404003c5cf0ba920686bc8b1794c224b62868d1c1a3c344468e4abd90af1e886734cb51ade⟩,
⟨33,0x12504001c20c1058028010e08003c81a006e020,61,0x17bb1ffa553810e90a815c030103d687940ec4274caeb074c09764b9433c808100ea0e186ac02e40d1204805811a9f344468f0d1c1a3902562868abd925b0ba66bd4b838f8835e4334c8578f44339a65a8c969ade0042030c8420ba92c5e04f876b80fe358e6b0c101003418fe04c800794c2⟩,
⟨2786,0x36a1b23d6384001c20c105b82c01520a004e821c10007903801a0070037,18,0x7dd8fc624dc2e80aa70b4f169655ec8120ae2210858bca9e190035a86734d6f1ad5⟩,
⟨33,0x9282000e106082c014008704001e40d0037,48,0x191848f06ad9a9f34446a90b061a3c347468e0d1c9a372e2e55ec56f9aeb20682b8873a01fa35bc6b54d669ac82e0e6400d62953c1f106aecd5d080f105220443fc0021358e6b0c10100342984003c5d48c7f026458bc09f00fe⟩,
⟨52,0x3754100070830416e0b0054828412008704001e40e006802c810406e030,50,0x7dd16d01f8c429cc02126a16f632746ad0e661b083a1004b83e7339264d404f072c32cc6594cb505f0091217f83511011202442105d493ad27583b5c42615a535b26b2cd639ac3040455700929ab735746b14d641acd35aa54d800794c2⟩,
⟨2786,0x1b4ed9109281c20c105802a414c0a1048021c100071034016406e018,52,0x2528388097f9a4a08c60240aee9647227a110c6ad0e661d08022004b83e707c46474c9a993b0ec40278396196732ca65903a61ab60be018bc24485fe0c60023006193ac1dae2130d639ac30404557063f8125356e6ae8d629ac8359a54d800794c2⟩,
⟨52,0x6ea8494100070830416008704001e40d0037,51,0x620cb49929337e66f04f9074c1bc438803cf97fd2ffe396493496471de61a9034c8ae200686ae892d9ac52e0e6b207c41ad9359a56943239acb35aa030c8420ba9275858bc09f0ed701fc2130a9b1ac735860808aae002118fe04c800794c2⟩,
⟨2786,0x35939a408e03841820a102c8104030005,6,0x6485f0091253084261536⟩,
⟨2818,0xd6385e028011e08e04402000ff07083041600a905082000f20700340164082037018006002c005,33,0x16d82c242e6c72c843d015a1168c7084811f9c1cb04bc8b45132e1eb43ca07620e9a2b888121015359a6b20c801ac535766ae82ff0ba91dae55703c0884c⟩,
⟨1525,0x9282000e106082c010e08003c81c00d0037,44,0x35906b34d6286793574274c25d807505c81a240900b020ba65c1c7c405f521082ea4b17813e1dae54d8d639ac304045570099000f29846480c96993a328042bc7a219cd32d46b78426002101fc030c63f8034⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1153,0x69b44ce1780b8050023811007f83841820b0054828410e08003c81c40d005902080dc060018,35,0x5784b0696461a7638846ad84fc09cc3f38451048112f22d145d0072c132e1eb43ca07620e9a2b88d669ac8358a6aecd5d05fe001e2ea4b17955c0f02213092d9707⟩,
⟨33,0x494100070830416008704001e40d0037,44,0xd3219f433c9aba13a612ec03a82e40d12048024085d32e0e3e20d7905f5215e3d10ce699c032d464e8c96992035bc00d0d639ac3040454d8aae084c00423b5c07f162f027c530800780c321082ea463f8132⟩,
⟨52,0xda76c874859d10b8044021c0c105882000e206803081040600280100078022005,10,0x7db099e04de22a805680dd1404279429f8012⟩,
⟨254,0x37adb4e070836c17c0bc05d82dc14009f048021c0f207102080dc060020,10,0xbbc14ed0f0e556892115082ade4eb49d616fa⟩,
⟨318,0x1ac8d4d84001c20d806082dc13e08703881800a2011,4,0x1c403cdc29e8e59⟩,
⟨1153,0x375597612504001c20c104f821c100079034016006e020,55,0x3ed84cf026f115402b406e8a03140404f87bc80fe2e0e3e2001a0d5a03fc12ec009000f018633c467c8cf835842400d5b0b0c208e6b14d641acd16204048b0e813912ac0084ce69914338e66f4c8e99ca16246b64d659ac7358632b8a61108418fe4eb00990777⟩,
⟨1525,0x3645ac7ce885e41d00e106483041760b1054827c13a096048022010e08003c81c40d006102080dc060020,35,0x4c8c9a70f98223e449cc06146328a64a009ca1a22341267a4d099a0e3420683c91d90ae15f0023000793ad19ec33c467c8cf82c0663fc8239ac535906b34ce694fb⟩,
⟨1657,0x2f208003f81f00f207603a01c80e2068030017409003e01d00e006e030017807002000a,13,0xe2c0e2812a460c918b13920f00ced99c733346720cc899ca⟩,
⟨254,0x1baa12504001c20c104f821c100079034016006e020,97,0x104d2ef42f0885706791d6a3f787ef8ebb209c6accaa71257115430886030c04132e301c5348f7911021e502ee80fe2df4496c2f385da0bc45c1c7c405f535641ad036094fb0e320f90b2385e800e80e186ad054d009002e00a601200c5e12043bb808c001e030c5d493ad216433d86788cf919f02c34d611ab735742fa04801ab61618411cd629ac8359a2c40809161d0272255801099cd325c6738ce3996933982c48d6c9acb358e6b0c65714c2210831fc9d60132⟩,
⟨1153,0x10a85700f807403281800b00550260070028005,4,0xb101c501128e89⟩,
⟨254,0xdd509282000e1060821c100079034016006e020,79,0x691cd3911231ee039f42408fb61c403788227053d0a76396405a045a01ba035485388aa1808265c603859a2c8e44f426d87941ab402e03b101fe09761d300cb00fe32d26474cde993533346730ce599ca3390671cce68b1235b24048d65800f018642105d493ad275833c4d68161d027225580108b0d35846ad85861047358e6b0c657013229846adcd5d1ac535906b345880c7f⟩,
⟨254,0x9282000e1060821c100079034016006e020,50,0xbc59a9f01686a9425d95670c5e1d30bbd0ad8093042bc8540f88169a415c8289055180e16743d88eb817186734cb5193a35bc03f84801ab7356c6ae85861ac5208e6b20d639acd35862c4065714c2001e25580618ba9026433e00108c7f⟩,
⟨1525,0x369db21d2167442f20c105882000e206803081040600280100078022005,6,0x1a191d337a6450ce519c7⟩,
⟨1657,0x37adb4ed6467442e011006c03241820b805882a412008704001c40d005001800a0040011,20,0x250263746f110a71f7426704d0899e11543ff406e8a02001e4eb49d61ac3357a6b08d629ac8⟩,
⟨1716,0x35edac707f83c81d00e106d03601920c105f02f01760b1054828013e09d04381840ac054,14,0x991934e1f3039ac8939a47341267a4d099a10341e48eca7d913d⟩,
⟨2177,0x369db21d2167444220c105882000e206803081040600280100078022005,4,0x68645cc8e99bd⟩,
⟨52,0x6ea84940e106082c413e09004382000f2068030816406e020,75,0x36bc23901e032f81ae84551919322a2f0806e8034140602b406f99c0324042b836086b429f617c07a200c533a264c4cb388810bea12ec3178be8356e591c4801aba35843568d628ef335904088d6c961d31fe3af8d669ad035963350d6a800f12ac030c84213ad275833c467c8cf818fe3b5c3bb8e9e1d0a3b107638e431b0c6b1cd619abd356c18c034f14c2⟩,
⟨485,0x8804001fe0e106c030416c0b1054027c12008704001e40e0068030814009004101800a0040018,40,0x140378c1689543070c56488939a703426683891d88f630085a0cb521008204804d4c809acd09763bccd64062f17306b14d5b88fc03ca23e80078cf119f22e7cd5b063029842ea48421572⟩,
⟨485,0x11c08804001fe0e106082d816209f048021c10007903801a00c205902080c0050020,40,0x13c12ec04b85f00c5e1ad0d5b890035743568d628ef3359063fc75f1acd35a040906a2161d03ca003c6788cf919f03b5c74f0e851c8636185cf8ba921086b1cd619abd356c18c034f14c2⟩,
⟨1729,0x5c026c11005b02a013009004001e40e206802c81580a003a01c00dc0600280100078030005,27,0x648c13b19160b6209bc4500ed215023ed0570099e114a03740569acd09766b203179ac5356e23f047d0012356c18c05010a03⟩,
⟨2177,0x6eaf4dc10007f83b81d80e106f030416209003881840820370140080030005,19,0x6a7cd5298a92f325de805a10a801be12ec3179ab712006ae867c9ab60c605308c9d1ade⟩,
⟨2665,0x69bc2000fd07083781b40d806683241520a0,7,0x5648b1d17fd30765918d641ac5⟩,
⟨52,0x12504001c20c104f821c100079034018406e020,57,0x276324416c41dc0a8103c022804e38b45168c378c12e0a691de62c886ad8b98358a220436090021ffa280c50101e52ae442bc3c08b18339a6700cb5196032746480d6f003416ca3618721869e1d3c3e84a6100120118003c4ab00c3175204c8678802118fe3b5c07f0777⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨485,0xdeb6c88494100070830413e08704001e40e206802480dc040018,57,0xe6c2e4e51448eb1394345c6838d08123b29f617c0062991d35e60ef46bc0d750118003c0618cf119f233e03bb91e235a02e7c5d48c7f2108580c47e0be82df424004ab0021358e04f8b838f88006812ec3179ab735746b14d6401321dae03f8d669ac3357a6ad831814c2⟩,
⟨957,0xdeb6d3b59024a08803c81c20c906082c414c09f04b024010e08003c81c40d005902800dc040018,42,0x940028b3444684cd08123b215c17c07a200c532d2672423c99bd337e66f005686790024003c06193ad19ec33c467c8c7f1dae1ddc25d862f356e6ae85f40900227a23f0d5b063029846b14d640956⟩,
⟨485,0x37adbaa12504001c20c104f821c10007903400dc040018,61,0x11db319a68b8b139a10247642b82f80f44018a65a0ce4991d323c64701de96471ab4079400780c3275a4eb06788cf918fe1ddc8f1125b17d05be848018ff027c4048b0e88fc12ac0084b838f88006812ec3179ab735746b14d6401321dae03f8d669ad535b26b2cd639ac3357a6ad831814c2⟩,
⟨485,0x1baa12504001c20c104f821c10007903400dc040018,53,0xf292ffa58a06f10fba03c02678b23913d12f4356850100dd35e66700c9001e535b204f8c7f9acb20246b1c5f4161d3586240047e1abd09766ad831786302984003c4ab00c3275804c8678802118fe3b5c07f17071f1000d0d5b9aba358a6b20d669ad5⟩,
⟨957,0x6b235379a208003c41c20d805e02ec14009f030004401a005,11,0x68349919a752a8653ec7ad071a1bc402780500437⟩,
⟨2665,0xdd5099c2000f1070830416209f048021c10007903401800b204101800a0040019,35,0x78ccb419c932526478c8e02cc077a01d471004bb1e6e6ad4c021ab60d486b0c47b88fc11fc5a0cb52161d2984003c8420ba919e233e076b9707358a6b20d669ad5⟩,
⟨2808,0x3645a9b08804001c20da06c032417c0bc05b828013e09d030014009e0300100044010005,9,0xf5834ea378827400a0086e0b30d669ac7⟩,
⟨2818,0x6ea84ce100070830417c0bc054028013e09004382000f207103401800b204101800a0040019,35,0x78ccb419c932526478c8e0af81c403cdc3cf9aee027c01d47799ad909761a64d659ab5358e6ad83521ac311f823f8a61000f21082ea476b9707358a6b20d669ad5⟩,
⟨2828,0x1baad4d84001d00e106c03241820be05c02dc1640a9050027c10e07103001580a8051,25,0x143e348c39b0735928b28a457586f118cd25cc37a0b141a25346238807948f371cb26b40d66925b227a63fcd639ad5⟩,
⟨3010,0xd37674449417904000e006e0300100074028005,8,0x130a02903ca03e40e5831fccb499cc⟩,
⟨3106,0x6f5b755ba9cbb89282f20e807083241820be05d82dc1520a004f821c10007203881a00a003a01c00dc040014,26,0x8ed98cd345c589cd08123b0e322f0885703c00118003c06191e2356e6ae8d629ac8359a6b54b7d1ac735866af4d5b1ab5⟩,
⟨958,0x6eab643ac704001fc0f207103401580a004101d00dc06000a,2,0x1df0b4d⟩,
⟨3212,0x37adba9da76c874dd9d113385e02000ff06482f01760a904001e40d005b02080fc06e0300100074028005,22,0xbc70ffd35460ffcb14177a326e3ee885383ea1f8c414482a80a403422e804c28c2a17525c1cb23872c⟩,
⟨1409,0xdeb6eab753b21ce8899c2f010007f83241780bb05482000f2071034016c0ac054028010406e0300100074028005,31,0x3f184c505810af6280805200a5014c66f4cd883e632ce65943ca0c8c0e586b58d689ac535906b345cf8ba9210863fcd6a9ad935966b1cd619abd⟩,
⟨3106,0x37adbaa12504001c20c104f821c10007903400dc040010,62,0x8ed98cd345c589cd08123b0e3216048570c22275a4788d5b9aba02402e7c5d48699077c2c30b239ad935965be848006a421082c0867c068f2e0e3b5c67c8cf119ec6b1cd619abd356c6ad425d849c35846b14d641acd35aa40485348f88006800844ab069203ca03f89d60132018602300078c7f⟩,
⟨3212,0x6bdb58e10007403841b00cd064828013a08804381800ac054,4,0x34e669207ac0e6b⟩,
⟨3106,0x1baa12504001c20c104f821c10007903400dc040010,60,0x1e6e5ffc71009f21bc4323038c83ea00e80b902e999cd338065a8c9d192d1844591cd6c8699359644f4d6386a435866af4d5b1ab5097642105d493ac1dae5c1cd681ab735746b14d641acd35aa0480007868f0d242c088090a6903ca3e2001a00fe19f033e467880210264030c4ab0c7f⟩,
⟨3283,0x375426708003841900c1058827c12008704001e40d006002c810406e0300140080032011,47,0x1e5c6f1177a1ec253a8d099a0f247655c885714fb0bc40ef83cf812b2df42fa0d749ab60d062404d5e813e358e64143520d5c1aba5308046000f21082ea49d693ac19e233e467c0ed72e0e6b20d669ad50d121a488090a69⟩,
⟨3503,0x35edac8d63e6882000f207403841b00c906082e016e0a9050027c10e08003881800ac054028810407c0380180080028011,19,0xf8c04f072c10e81c684ee92e6191868946dd8f291e6e14f429d8e592984003c92d913d⟩,
⟨3503,0x37adbaad63e9b334426708003841b00c906082c415209f048021c10007903881a00c005602a010406e0300140080032011,35,0x476cc669a2e2c4e684091d90ae077c1e7c6d785e202565be85f40683120253080460ba9275a33d86788cf923c45c1cd681acd0240003cc7f9ad52c8e6b64d6593ac⟩,
⟨3503,0x6eab58f9d013384001c20c1058827c12008704001e40d006002c810406e0300140080032011,49,0x132128a4272c9a712e6247659a4cf61a25341a684c6460f290f3e6bb809f1ac31b5e6ad4d749ab629842ea467b0ed735a06b3434786922c0a580c92d970700ea003c89e98ff35aa591cd6c9acb160440485348cf819f233c466993ac⟩,
⟨3765,0xdd56b1c4620ff07403241820b705902a412c087,4,0x319a476cb141a31⟩,
⟨144,0x1baad63ea6c49410007f83841b00c906082c81520a004f827012008704001c40d006001b8080022008,27,0x24038c80a035dc37887948f611d6a55c863f800f01864788b838f88356e6ae8d629ac8359a44f4c7f9ad52c8e6b64d6593ac⟩,
⟨3771,0xdeb899c10007903401640820300100064028008,6,0x2e982e4339a65a8c968ba9⟩,
⟨144,0x1baad6389282000e1060827c10e08003c81a006e020,61,0xe6c225a5518b138f7424763ca4d3a9a4a3484024075a9572215c0ef809f16fa17d06b0c4801abd1b5e591cd6c98ff359602309d693ac1dae4788b839ad0358a6b20d669ad50d1e1a4889e8cd3160440485348cf819f233c4010813212ac3aec03a8c220240003c0f28f88006803f80618c7f⟩,
⟨3503,0xd6304001c20d806082dc13e08703881800a2011,4,0x1c443cdc29e8e59⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨3765,0x334424a04e026010003e01d00e006002000f0050022005,9,0x3e1326a0278396196832ca1c684ee8c7f⟩,
⟨483,0x19d013385e023009804802000fe07903881a00b205602080dc060005,4,0x32c82c140f18ba9⟩,
⟨612,0x34d826708c026012008003f81e40e206802c81580a004101d00dc06002000f0044010005,10,0x4bd80dd013e6474cde82643394078c0091abd⟩,
⟨144,0xdd509282000e1060827c10e08003c81a006e020,57,0x145225cc4e50b211a22341c6848d08123b249042b813214fb1d6a36bc2f1012b17d06ad83418901357a6b0cd6380901d7644f466980751844496cb018b02202429a4349012003ca5308007895601862ea49d6813219ec33c467c8cf8004231fc76b80fe0eee5c1c7c40034⟩,
⟨485,0x1babd6484001fa0f207083601a00be05e02ec16e0a004f821c0fc060,13,0x146c2e4e61a08ad8f671e4455c8a3196fa23c442b4bbd10af⟩,
⟨612,0x6eaf37610007083601820b7058827c10e08003f01e40d006002080e8060028,33,0x1a741ed66aa06f19799177a40085010a0b1cb20794bbd102419826b34d64161d358a23e847f9aba19e233e467c19c02ae440ec92410af173c6734d6f0ba9⟩,
⟨2665,0xce8e6904941e108e03781820b104f826010e0700140080030011,18,0xd669ac820486b14b71090029f617c006207002474684cd3a1a75001e33c467c8c7f⟩,
⟨2818,0x1bab13383f01000790340104060020,8,0xf28301061510a817422ea4cb51ade⟩,
⟨3106,0x6eaf3a39a412504001fa0e106c030416209f048021c0fc06001800a0040018,32,0x12006b140f28e21027c14f472c924309d2684c5349a751ee802d025d862f2984003c6788cf919f031fcc90193a35bc6b0cd5e92482e0e3e20ab910af⟩,
⟨3283,0xce8e6932ee24a0f084701bc0c1058827c10e070014008002800c,17,0x1acd35904090d6296e2120053ec38c83de0e0048e8d099a7434ea33c467c8c7f⟩,
⟨3874,0x334997708e03f41c20dd020808002800c,4,0xe320fa4aa70f06⟩,
⟨52,0x9282000e1060827c10e08003c81a006e020,55,0x1a70d64067d358a2400a7d871907bc1c0091d1a1319a669d47ba0f22097601d003a82e4024030885811ab704c86b1cab91ac3215e6af47a205d30f026ba4ce6996a327464b4d6f00902e0e3e2001a14c2001e25580619084175204c86788cf9004231fc76b80fe⟩,
⟨144,0x10007102e010407c0380100074022005,2,0x48809e⟩,
⟨145,0x1bd6dd56ea75379d10a004001fe0e106082c410007903881a00c205902080dc060028010007c022005,47,0x612cc540ffd1c40415c8010a0207462e804f219be33923e98227191e3238646822d00d52a9c5de845510a7132e1eb43cc049801184120d639ac21c862fa048005f001201d887620ba9356e6ae8d629ac8359a6b54a61069e⟩,
⟨145,0x3754100070830416209e048021c10007903401840b204101b80c0050020,42,0x33c991d337a659c04890ae077c40485f4161d120023f025d802c0e986ad86ad062f16423618721869e1d3c02309d693ac19ec3b5c8241ad935966b1cd618202001e5308d5b9aba358a6b20d669ad5⟩,
⟨2849,0x1baad90e9b42000e106c02f81700b705902a414008703881800a2011,35,0x619ca1f128b1edc5148aeb18cd34e64b98b141a313490691897a8f2922464a50b23913d1c4037886ad053d0a7614d072c98ff35b26b2cd639ac335906b34d6a925b⟩,
⟨2518,0xda76c8410007f03c81c80e206802c814008203a01b80c004000a,5,0x19bd32ce27587a203c0⟩,
⟨144,0xd37092813c09c04c02000f207203881a00c005902800e806e0300100060022005,30,0x4bd099c1b7a327406e8a02012e0f98c8e99bd326a6668742196732ca02405e1009e0e5817d02f8012517526adcd5b07620e9818c0d5d0c7f⟩,
⟨4062,0x6f5b753b4ed90eb235379d10a004001fe0e106c030416e0b104e82000e407103401800a004101c00dc060028010007c022005,34,0xd750dbc2e5e27d41d18fcd1f5466f8227191e323402b4bbd045a214e22a860209970f2802306788cf919f06b1cd6107622c0a580cb0e88fc17d02400d629ac8⟩,
⟨4062,0x1bd6da76b234db9d1cbb04001c20d806082dc16209d048021c10007e03901c40d0060028010407003701800a004001f,20,0x1ab4022033c991d337a659c7ef10ae0118003c9d693ac19ec6b0c25d88fc17d02400d629ac8⟩,
⟨144,0xdd509282000e1060821c10007903400dc040018,54,0x4cb897a0f280374ce0196a32403f7804809d616424048b7d0be82c3a1d8848008fc09761d30d5b062f0c6002305d493ac19ec33c467c8ed720906b64d659ac73586080800794c2356e6ae8d629ac8359a6b54b838f88012200d007f00210264030c4ab0c7f⟩,
⟨4062,0x1baadd4ec8753610007083601920c105b82c81620a904381e40e206803001580a805102080dc060020,40,0x309638803c382431bd03da07b88de234e650f8d241a461cd84bfc945929628a457587dd18cd25cc58a0d129a311e5239640078cf619e233e4d681acd31fe6b5492d913d2c8e6b64d659ac7⟩,
⟨1409,0x6f5b755ba9d90e7444ce24a08003fc1920bc05d82a410007903881a00b605602a014006e0300100074028005,8,0xb022f085d48c7f358a6b20d669ad5⟩,
⟨1409,0x1bd6dd509282000e1060821c10007903400dc040010,75,0x4c84a29134e25cc67b0d129a0d35465e2c92b954e2ef41e5c6f10c8c0e3216048570ba919ec33c467c1ad0356e048034c87620e986ae892d913d2c8e27587ef16fa12001a9084206920d1e0240b838f8801223b5c9d690122c3a23f0d5b1ab509761270010895635846b14d641acd35aa6b64d659048358e6b0c1010034298403f89d60132018602300078c7f⟩,
⟨1409,0xdd509282000e1060821c10007903400dc040010,53,0x8aa08d8265c5018794087a6700cb519400b023f7880916fa2c3a1d8848008fc0e986ad82f01ab509762ea49d693ac1dae6b08d5d1ac52e0e3e2004880210186255834786920d326b1cd6186a40120080801a0c7f0264003ca61108435906b34d6a80fe⟩,
⟨3010,0x1a6e12503c41820b104f026012008001c00dc0600280100064022005,23,0x22a44cb845a0f2810eccb405c80ec464acc93830c17d01d381031ab611ee23f0b4196a42c3a31fcd610075⟩,
⟨4062,0x33a009e04c024010005b02080e006e0300100064022005,15,0xedc4cb845a0f281e0421e9968327617203b1192b324e1d38103008c⟩,
⟨1657,0xdeb6d3b5919d110883601920c105c02c412008704001c40d005001800a0040011,6,0x33c991d337a23f0d629ac8⟩,
⟨144,0x6ea8494100070830410e08003c81a006e020,48,0x5c8174cc9519ca32ce19e459096fa120023f07ef101217843aec03a85810d481a6409000902e0e3e200489ac535906b64d669acb35aa2558061908417524eb067b0cf119f2008476b80fe358e6b0c101003418fe04c800794c2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨145,0x37af977070830416209e04802000f2070030816408203701800a0040005,13,0x1024359a5874d6408fa358a6adc016062f1c861a78a611ab5⟩,
⟨1409,0x19bb06082c40e0028,7,0x6b348121ac82c3a6b1447d1aba⟩,
⟨4063,0xce883fc1fa0f6070830416e0b1054028013a09004381c80e006602400e8058028,17,0x15e7273e5a0c94b18e124be40208120fcc32026b34d6409ca1ab66b1445288fc⟩,
⟨145,0xcbb89282000e1060821c10007903801a006e020,68,0x2ffe3880d7504672ef425e84800d5a358a10f4d640e66359a4090b0e96032c0a3f7c82b8ba0168a265c3d687940d241a3c34487620c5e1d304e99ab70b0242b42e98b022e0e3e20048895619e233e467c00211dae6b1cd61820232800818c96800f026400d0a610781173c2ea48578f44339a65a8d6f00fe018631fc0481ab5⟩,
⟨4063,0x36a1a6f0b804001fa0fa07b03c81c80e106e02a414c08704001e40e20680308164082030,14,0xd4f18a92bc859187fe8fff2004356c50109e51b0c390cd641ac5⟩,
⟨4063,0xcbb89282000e1060821c10007903400dc040018,67,0x27147108a03305a3964d7517071f103f7cbbd154e24b83f2482b825c215017bc4bc8fcc1f6a2e805a28c040e58265cd6407ad0f285a24b549900358a1d8847d08ff35766ae83a69ab70c5e25585d48cf119f233e00108ed7358e6b0c10100340264003ca6119c00f0242bc7a219cd32d46b7807f00c318fe024081a0091⟩,
⟨4173,0x6b1f4de0f80388164082019,4,0xd386b2033e9ac5⟩,
⟨145,0x65dc494100070830410e08003c81a006e020,65,0x1aa4353c5e6cc5490021ffa280c5010e5935d4415c5d007ad0ec43c88bbd16032c0a1d304e99ab7120023f0d5d104d00e842b475d8b022e0e3e2034f01201fbe40d00489ab512ac42105d48cf119f233e00108ed7358e6b0c101193a33800818c96800f026400d0a6110af1e886734cb51ade01fc030c63f8090⟩,
⟨4063,0x24a08003841820a804382000f207003400dc040018,53,0x700087453bcb7185d32e0e69d48120f881ee06b347218e59359002b4d62845911f833c467c0ed732406500103192d215e3d10ce680fe016842a060207940ec41d30318003401862ea4cb5000f18fe12ec048813229846adc2c0802112ac64e8d6f0090⟩,
⟨4063,0x12504001c20c104382000f207003400dc040018,59,0x5c1cd750f881c863964056845a2ef425e84801ac535906b34812161d2c0658147ef905721502e8060209970f5a1e503b1074c0be818c05d48cf119f233e076b9ac735860808c900206325a003c01a14c20f0242bc7a219cd32d46b7807f00c318fe024025d8091026416040108956⟩,
⟨4174,0x6f5c49408003c81a00b20300100064022005,6,0x75d8f8800ea1a780900c7f⟩,
⟨1729,0xce885c028013608802d815009804802000f207103401640ac05002080dc0600280100060022005,5,0x4590d822ea43c080ad⟩,
⟨4274,0xd37e6e823810007f83f41c20da06c03241520a004f0260120061020806001e005,11,0x58e8ac9184b2ffe388409b0463356e5918d641ac5⟩,
⟨1729,0x6f5c2000ff07082e014009e04c024010e08003c81c40d006102c810406e0300140080030011,35,0x63749408de313562ef485906c11de62c885cc0d5b358a3ff401600ad140403745b289e51b0c390c74f0fa117523b5cc90193a32c06700103192d001e1e04cb50630⟩,
⟨1113,0x19d1125050023c110054027813008003f01c40c005901b80c005002000c0058022005,19,0x64cccd106c61c1614f421d043d087c110c05684590ec41cec3a605f411f41e0463f8630⟩,
⟨3595,0xd63e9bb3a21780a004001fe0fd07803841a00c105b82c415c0ac04f02000f2068030016408203701800a0040018,18,0x5d010570f5a6ba83b1177a0e9817d04801aba175233c467c8cf81dae18c0a6110ad⟩,
⟨3595,0xd63e7442f014008003fc1fa0e106082dc1620a904f021c10007903881a00c0059028810406e0300140080030011,19,0x691cd3911241ed4591889e8de33590356cd628e0b0a7614d072c8cf11dae40d0b029603⟩,
⟨4274,0xd37674734614004f020008203801b80c005c020,7,0x1e503b109970e9825e8d5d0781⟩,
⟨4491,0x66e82f014004f026012008003c81bc0d005902080dc06002e010006001e00a,14,0xcdb89ae07702d144cb87ad0f281d88231874c17521e047a20630⟩,
⟨52,0x494100070830410e08003c81a006e020,59,0x1dc6ad82cd2502027cc6e8de312f226ac5de918b358a42c87fe80ad1406280806e8e0b08b2174c58117071f101b047ef8630209c12ec04890af1e881e0410319cd338065a8ca0192d32406b780481ac73586080801a0ed701fc5308046000f12ac030c5d4813219ec33c40108c7f⟩,
⟨144,0x358e0c1058826012008704001e40e006802c010406e028,8,0x339a2c38d6f10202024587409c93ac⟩,
⟨145,0x69bf34810007f03c41c20be05e02e016e0b205882b81580a004f826813009004382000f206802080dc042018,40,0x3164456891d084534266a8cbc40fdb1f763ed07e31a8e345c2e809cf80b4169e2d2c007908417526b1cd619abd109220408f104bb0c5e6b68d63190135a864e8ce69ade35aa6b34d641ac5⟩,
⟨145,0x100070830416e0b1054024010e08003c81c00d004101b80a0042018,34,0x5a30fcc1742476cbbd1a2e29d46840d07923b012253ecb7d08f62d065a908121ad5359a6b20d6288fc175233d86788cf919f021244081ab723c420442c094c2⟩,
⟨254,0x2000fd07a03c81ca0e106d036019a0c105f02f014009f04e826810e060,8,0x2ada619491d0f5c34266a88d519781⟩,
⟨254,0x1babdbeed3b643ac8ce884001fc0f207083681b00c105f02f01700b705902a414009f04e826810e08003c81c00d006001c00dc050011,34,0x8ad18b234586a449b0123a344058a0b1388d21ab435100590de201fc63547dd0fc620aa21cc5d00b4f0b302d2c0078b9f21086b1cd619abd23c46734d6f1ac8⟩,
⟨145,0x8003841820b7058824010e08003c81c00d004101b80a0042018,47,0x415c5d091d62ef468b8a751a10341e48ec07f14fb2df42400d629ac8359a64008101025204840a0809161d012212ec3178ba935a24eb067b0cf919f020408f1081110043b5c0481ac735866af44248cf1100a6adca610581⟩,
⟨254,0x1a6f08003841b40d806082f816209f04e825810e0720380180090021,17,0x11282268691c4229a7234ea3d58c0216832d4840208121901359a6b206ad9ac5⟩,
⟨1113,0x6eaf6fbb4ed90eb1c1fc0f204001e40d005b01f00e006e016,16,0x1dcc308444e08a01f6c16bc7e30a8117402d3c857908432c06734cf09ade⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨144,0x494100070830410e08003c81c00d0037,55,0x476cc671a2e2c4e684091d84591ab46b2034c9acd32004080812902420504048b7d0d442c3a240047e00fe0b961a2404888021dae02408f117071f1020404028811356e16044ab1ad1275833c467c80210ff42e7c5d48c7f21086b1cd619abd109200d0a610132⟩,
⟨145,0x1c209804802000f2068030810406e021,8,0x35906b14d669aba16206adc4148805⟩,
⟨254,0x1ac8d4d84001c20c105b827c13a08703881800a2011,7,0x3ce0aa18e201bc414f429d8e59⟩,
⟨510,0x1baad36e5d849410007082f81780bb05c02dc15c0ac054828013e09d048021c10007903901c40d005802800dc060021,35,0x6334b9796272f3048ecab91002215c280c1e01aa90fe866f4ced99ca338e6734b238b121ab46b640ff1acb0118003c84213ad27586b1cd619ac8359a2c4063f8be8⟩,
⟨510,0x9282000e1060821c100079034016006e018,52,0x29d468b4bbd10af248e42a05a69057166e3ae0ce69ade03fc03f825d94fb0c5e2040b7d0811356e2400d5d1ac53590496cb019605359a04e45880956018633d86788cf919f000845cf8ba921086b0cd5e884901205c1c7c40091006804c863f94c2⟩,
⟨958,0xdd56c8758e08003f81e40e407103401640a004101d00dc06000a,11,0x3ed84e70fc61d3a2e801df03c0169a2ea4d6c9acb⟩,
⟨1113,0x6dc2000fd07603701780ac0500274134090,6,0xa2c978a27286a7cd161a2d⟩,
⟨1113,0xda705e02000fe07e83b01c20c105f02f016e0b205602a414009f04e826812008704001e40d0038,19,0x48e8c591a8c34266354d4f1aa31f745eec7e310551740415c8eb04592a9c42109d611e2⟩,
⟨1113,0x369c10007f03841820be05e02dc1640ac054828013e09d04d024010e08003f01e40e206802800e006e030,13,0xfb6168a3f0c82890a008b23ff450119cd338042b89d693ac⟩,
⟨1432,0x1baad3684001c20da06082f81780bb05c02dc1580a9050027c13a09004382000f207203881a00c005902080dc060011,28,0x30cc5c9ca2891d6272868b8d099a0e342048ec22c83be35b263fc5909acb35aa02300078ba927586b1cd618ed723c42fa0b7d14fb⟩,
⟨1729,0xd6485f80fe0710320150082037,3,0x2c687da8e74⟩,
⟨254,0x3757a6ece884001fc0e106c030416e09f04e821c10007903881a00c004101d00dc060011,23,0x36f00f00f3712f438804e489fa140603f83608fc617402dd05a690af001e2ea4d619abd33806734cf09ade⟩,
⟨254,0xd3704001c20c105b82c413e09004382000f2071034016408203701800a0042018,36,0x20ae2e848eb177a345c53a8d081a0f247603f82cc04bb29f618bc40816fa17d0580c4011ab7120023f0d5d0cf619e233e467c1abd173e21245d490840122530876b91e2⟩,
⟨1432,0x4001fa0f007083781b00be05882a014009f04c02581200870300104050021,13,0x13292d0e4d3c9d191d43456684cd3a8f742a9c2040d5b88fa⟩,
⟨2050,0x10007f83f41c20d805f02b81580a004f827410e060,7,0x48ecb349a1334ea3dd0aa71572⟩,
⟨254,0x4001c20c105b82c413e09004382000f2071034016408203701800a0042018,30,0x13208c3356e204040116032c0a1660ab910b035d66b546609acd35b46b20d631ac501fc47886788cf9358e6b0cd5e884920680244a610ed7⟩,
⟨612,0xd64eb1c2000ff07e83e81e00e106d03601a00c105f02f016e0ae056028013a060,5,0x18682e4e3d9cd7510ad⟩,
⟨254,0x494100070830410e08003c81a006e018,56,0x135438bc4e28e21305a378c5de8a03140439641320ef31ce85de80fd19c035d66b78d6a8cc1359a6b20b4496a9358a230c47f9abb3574203c40880fe1dae07f8007895601862ea46788cf919f000843fc1ac735866af4424903401205c1c7c40091006804c863f94c2⟩,
⟨506,0x6c8846010007403841a00c906082801200880438180082021,16,0x2a942004c060f2931fe6b1cd619abd10922040d5b9aba358a6b20d6694c2⟩,
⟨510,0x3755b2212504001f00e106082f81780bb05c02b81580a9050027c12008704001c40d006002c00dc042019,36,0x13e438806f117ff2ffa07e83fa19bd33b66728ce399cd2c8e44f45890d5a35b22930d6580c3275a4eb0d639ac3357a2124b838f8810206adcd5d1ac535906b34a610c7f⟩,
⟨510,0x9282000e1060827c10e08003c81a00b0037,44,0x29d45de8d1690af248e42a05a69057166e3ae0ce69ade03fc53ec40816fa356e2400d5d1ac53590496cb019605359a04e45880956210833d86788cf919f0008442480902e0e3e200488034026431fca6100fe⟩,
⟨612,0x6eab4da100070830417c0bc05d82e016e0ac054828013e09d048021c10007903901c40d006002c81580a804802080e806e030,26,0x8ed98cd345c589cd08123b08b20ef858616471ab46b20d6c9acd35966b54046000f17524eb0d639ac323c43b5cb7d14fb⟩,
⟨1113,0x2e016c04001fc0f8071034019006002f,5,0x98a141c27e04e48991⟩,
⟨1113,0x3757a6ece884001fc0e106c02f014009d04d02000f207103401800ac05402401040740370180050010005,32,0x2646683421b9a7500363d606840de203c025e822c8d5a35901b047e30873336065ac5d0154e160a2d345a58b48215e2ea4d619abd33806734cf09ade⟩,
⟨33,0x494100070830413e08704001e40d0037,54,0x9239a2e20ae68405d0923b1004116413214fb10205be892d96032c0a6adc24e090011f86ae8d61104d06f41a4834786891dae07f84ab00c319ec33c467c8cf800422e7c5d49084358e6b0cd5e884901205c1c7c4009102645308090000f099403f801a0c7f⟩,
⟨33,0x24a080038418208704001e40d0037,21,0xb803590413433e9ac53574204401080fe20680240d639ac3357a212401a14c221082ea463f8132⟩,
⟨52,0xdd509282000e106082dc13e09004381f80f20700340160040018,39,0x1ed46f119202d9832888571a8924d068e86ad123f35d818bc808961d356e23f0d5d1ac535906b64c7f9acd20246b2cd6a895601864eb49d6155c2ac46b1cd618cae18fe6ad831814c2⟩,
⟨144,0x33481e008e04402000fd07083781400980480180082030010006001c005,6,0x72c8f73015a02d025d862f⟩,
⟨254,0x47022010007f83f41c20c105c02dc16009f048021c0c004101800a0040018,23,0x4b948ea88fa356e02408ac047922764da0d3a1a22341c68ecd1c9a372afe5308007955c23c45588bc89572⟩,
⟨63,0x1b50ce887f025010007e83701900bc054026012007903401600a004101800a0022005,7,0xfc1b68d5b03cc23f00461084⟩,
⟨144,0x24a08003841820b704f824010e07e03e01e40e00680300160040018,54,0xa4617122ee05de8b3296032c0a00fcd079aa9354669949b604e908f2600472c80901ee629a405a04bb184418bcd5b858101fc6b6881d8b8a249055c8bc899cd32a664e8c9010af21506b7801a1ab60c6053080078956018642105d48c7f1eee55708f11562⟩,
⟨510,0x70422010007f83841b80b7050027c12c0600180080022005,10,0x568e5908f23dcc9b41a74341c68ecd1b9572⟩,
⟨612,0x49411c08d00e804001e00e8050022005,5,0x6d10e000fa8062009e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨510,0x69b849410007c03c41c20c105b82a013e09004382040fc06002c00c0050014,40,0x342454c891d871a04c85de85f408f72d065a90abf81fe01c45e44c8e9935325c42b8677192a3250649cc9684bb195a6ad4d5b08fc2984003c9d693ac1018301463f8f770eee55708f11562⟩,
⟨1113,0x1ba9d4e69b42000fe079030417c0b805802a414007e03c81a00b004101b8080032005,8,0x2c183568abf814c2f2264b465110ae⟩,
⟨510,0x6ea8494100070830413e08703c81a00b0037,43,0x32b4c969ab619dc48fcbc8926814341164808961d03fc6b14d6418ff359a4048d6a8956018642109d693ac1eee5570ab11ac7358632b8a61012001205c1c8410ce119c033604060ccd004231fc099000f⟩,
⟨1113,0x33a397712504702000fd07903841bc0c1054027c10e07203801900c0048014008002800c,20,0x19a63dccb5d9804201063307eb9acd1fb66b207910fb41ab66b14d5b88fc11f431fcaae1791⟩,
⟨144,0x494100070830413e08703c81a00b0037,57,0xd5a1cfa6b207ba1acd35a0334c7911024356e58742c08a1a1a8811643480b820bce01d025d9ab61714153402400b8029832b492415722f226734c9d192d215e42a0d6f01fe02400240d639ac3195c53080078956175204c8666880c19b033806708c7f2e0e4208010955c⟩,
⟨510,0x24a08003841b00c105b82a013e09004381f80f806001800a0040018,19,0x3f8c9d1920184442bc8541ade35aa6b34d641ac5356e23f047d0c7f1eee6ad831814c2⟩,
⟨1113,0x1baa12504001c20d806082dc15209f048021c0fc07003000c0040018,29,0x192035e842b85f41268183648fcd629ac82c3a63fcd66901120246b2c8241ad5275a4eb07bb955c2ac46b1cd619abd356c18c0a61125b⟩,
⟨510,0x24a08003841b00c105b827c12008703f01f00e006001800a0040018,16,0x356e30882c080fe3274648085790a835bc11640ff1ab60c60530863f8f77⟩,
⟨1113,0x6ea849410007c03841820b7054027c12008704081f80e006002c80c0050019,44,0xe34200806290ae19dc6474c9002cc077a2fa003a88f709765a0cb520cf81c406ad446a8f37356c6010c0e08fc0d486b14d6418ff359a4048d659ad5001e4eb49d6080c18fe1ddcaae15621dae6b1cd6188fe⟩,
⟨1432,0x669049411c08804001fe0fd07083601820b7058027c12008703000f0060020,25,0x719097605d8056954e1e0c1c0023c8f7424744da0d3a1a0e347668dc72c957b1eca003caae11e22ac45e44ab91248⟩,
⟨1729,0x37af9a208003fc1fa0e105b828013e09804b02400e806002c80f00700370180080032005,20,0x26d011e4d0982c534ea02987ba057301c417741bc84bb02566ad476b8120324064b4c9d1572⟩,
⟨485,0x494100070830415009f048021c10207902c80dc060028,44,0x11ec0794b4196a430084090d669ac81ab66b1447e1ab60d82166092417913274648085790a835bc1164d5b88fa2984003c8420ba9180a55708f115621da61a240ff0ed72e0e42086708ce019b020306668c7f⟩,
⟨1113,0x364410007e83c41c20d806082e016e0a904f821c0c0048,38,0xc33943c30aa55bcd63928b2ba05148aeb15cc22763570aee16cc2514569c887160c2cb26a24d3a1a3f344451a4d161a0e347868e8d1d9a39346e55fcbc8955c23c4558892d961d⟩,
⟨2036,0xdebe6882000ff070830416e09f04b02400e806002c80f00700370180080032005,18,0x92804791cb20b1416680a60ae617741bc84bb02566ad4a61155c1dae0480c90192d⟩,
⟨2049,0x1baa08003841820b805b82a413e09004382040f205902080dc060019,35,0x3ca8aee913d20261a90d5e9ab60fe849208500cee08b26b20b0e9acd20246b54d6e800f21082ea49d693ac199a20306028cd819c03384aae11e21dae3b4c344925b⟩,
⟨2636,0x24a08e04402000ff07e83841b00c105b82c015209f048021c0ec07403000f0060020,7,0x3378d5b8a1a0b3031fcaae1791⟩,
⟨2828,0x37ae0b703a00f0070037010006401a005,7,0x17742b982e4014c01d0090192d⟩,
⟨144,0x24a080038418209f04381e40d0037,60,0x24a011e402b82c500ea12ec38c83ea16183568d640699359a20088121ab72c065814b0e858114986b1cd619abd356c1b04c9d1920215e42a0d6f080103ca1a2409001fe1da63b5076b80902ac44788aae14c2001e25580618ba9026420306028cd819c033847bb8ccd18fe5c1c8410021⟩,
⟨485,0x10485e016e07903401940b003c01c00dc028005,5,0xa7b0adc2e080d30fc6⟩,
⟨1729,0x65d842220903e01c00c803c01800b404801f00a0044010005,8,0x1a2636fc00c02ca07fa027ccd8991d⟩,
⟨485,0x6ea8494100070830415008703c81a00b0037,73,0x2092afe229845486c1111e16bcd1e087315026a8c5c20b462f103ed87dd01e52e2e5e440710075339664d4cad10ae19dc048025d85c8325664a8c941927325a18c0d5a874e03fe6ad847e1ac2358a6b20d6c9acd35964048d6a8956018642105d493ad275820306120c0519b033806708f77199a5c1c8410021358e6b0c101009018fe04c800794c2⟩,
⟨63,0x674438212808003fc1fa0f1070837017c0bc05b82a013009004381e40d005802080c0050011,25,0x5301c42356c01f984b24b05e6092f972f31a66330bc41a9f354868f0d1c1a37001e6b68d631acd32026b20d6288fc⟩,
⟨1729,0xd3784402000ff07e83e81e20e106e03641780a003c81d40c0030010007c022005,16,0x1ee6612cc228e2101a4356c7bd1a741de66a8873a178b1d1e4154d641ac5⟩,
⟨2049,0x37afa6f12504001fe0fd07d03c41b80be05b81e40e806802c00f006e005,21,0x18a91ffa6a7c10e9aa502465e6c2b998e1034c3f307da0a7b20ae2e105c58ba918fe6734d641ac5⟩,
⟨278,0x9282000e106082a014008703c81a00b0037,57,0x1161ee069d0d51178b0d8241542ce88012ef423d8b4196a42afe30147bb8ccd32401d30656803f20486b34d641ac511f8336005a00b8175264e8d5b84bb032c23e84060206325a003c048179132a66b788578ce12150338084081e52e0e420801081320186255863f94c2⟩,
⟨278,0x494100070830415008703c81a00b0037,38,0xfb0fb414f62e105c58e8f1ce8025c04f05f02a6c0458d6400b8358a12ec47e0196040c6734c9d192d35bc0794a61000f175204c84060c0518fe5c1c841002101206adc47d0956⟩,
⟨485,0x1a9d07883841a2030010007c022005,9,0xe2101a6611472c992035bc6b54d669ac8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨1729,0x6b1c494100070830415009e04802040f205901800a0030005,52,0x21465c44bb815022ef46a7cd5214e711ec69c4d391a7034ea5a0cb520f6a1eca07942f800c915c402d0bc8993a215e42a08409ade20486b54c809acd35906b1447e04bb0e986ad83178630298433344060cd819c0338463f970721046adc47d0ed7⟩,
⟨2049,0x3754100070830416e0a8050027812008103c816408203701800a0032005,57,0xffd31526a7c1fe809f03425de8d3888a911ee3dc022d16832d48038821e9935327646308570cee09761720c941927325a6ad43a70206356c601047e1ac21ab46b14d64069931fe6b348091ad521084eb49d60ccd101830906028cd819c03384d639ac30404530876b8689⟩,
⟨2049,0x100070830416e0a8050027812008704081e40b204101b80c0050019,40,0x2fb060f4bc2178d25245de8d4f9a47347e5b8cd389a7234ea3d947b5180420104090c809acd3590356c8229ac511f80818bc8992d215e42a0d6f08012984003c6668cd819c0338476b8689⟩,
⟨2636,0x1b22d6383841820a805082780f205901f00f00700370140080032005,13,0x54e0b901c683a701fb356c23f0d629ac80d326b340901536⟩,
⟨278,0x24a08003841820a804381e40d0037,42,0x3a600b60e3412501f5069c35906b1447e01fc161864e8c969ade35aa2930a9b080102401b047698116356e23e84ab00c321082ea44060c24180a5c1c8410021358e6b0c101009018fe04c800794c2⟩,
⟨1729,0x6f5b753b2107c03a01c20c105b82c01520a004382040fc041,4,0x14345e448570cee⟩,
⟨2049,0x37afbaad4d899c2000f1074039014c09e04c024010e079034016007c03c01c00dc040018,44,0x2bc6378894c099b1ffa38804bd021d08c6116809185a9087a39982b981f60bce2cc853d9057170406987e30fba319a003c9d61707356c6b64d659ac70e9818c025d862f356e6ae8d629ac8359a6b54ca019cd⟩,
⟨2636,0x334811c08003f41e20e507083041700a90438104030011,6,0x93700b42f225308007961d⟩,
⟨1729,0xdd509282000e1060828010e079034016006e018,67,0x10047fe897a09a80278b0396b2139417c0b4e153c14343288526087335102e10aee0fb631aa3f2440099cd32741b0425d862f0e986adcd5d1ac535906b64b0e98ff359a4044d65901235aa030c8420ba9275a4eb04060c24180a33606708f77199a6b1cd618202012031fc099000f24b60458b83908200426ad831814c2⟩,
⟨2849,0xcdd08c03fc1fc08e046022010007f83f41d20e106082f816e0a904f02400f207203801600820370180080030005,24,0x30965e6071018de2e5e6b348049659202a5e1864300d2016812ec0cb074c356e6b1cd6186302f22351010114c2⟩,
⟨2849,0x11c08c04402000ff07e83841820be05b82c01520a004f024010e07903901c00b004101b80c0040018,21,0x1acd202a6b20c801ac535766ae85909a9f354868f0d1c1a372af62868d639ac30404003ca611791⟩,
⟨3283,0x6b234db97608804001fe0fd07d03a41c20dc05f02f01520a004801c80e0060018008003e005,17,0x18d42f0c5e68bcc9a9f354869c4d380f73309638806de00d20f6a3510d6184bb⟩,
⟨3347,0x6bdb591a6dcbb04402000ff07e83e81c20dc06c82f014009804801e40ea060018008003e005,17,0x184b1ee638806de00d20f6a69d06ad1aa21cfa5e2c7479055358e6b0c25d9ac8⟩,
⟨3347,0x1bd7da76bdb591a6dcbb09282000ff07e83e81c20dc06c82f016e0a004c02400f20680300160078037018008003e005,29,0x18a8309a612c7fe8e20043a03480918d5a0ae639f40d301f61f9a3ed853d905717082e2c6898ba918fe4eb0d639ac33240673425d9ac8⟩,
⟨3595,0x1b4ed646a6f3a397608804001fa0fa07403841b80d805e02dc14009004381e40ea06001800a004001f,17,0xdbc01a41ed47b808d234e86894d511aa31f745e2c7e31055001e4eb025d9ac8⟩,
⟨1729,0x9282000e1060828010e079034016006e018,69,0xe5935d400d409280790ae606987db0a7b20ae2e105c58e0b1a26334cbbd0be82c326b14d6400b4359a6b4025d9020204806583a61ab72c065814b0e858116422e28bc899cd327464b4c9010af21504204d6f06c112ac030c5d493ac199a20306028cd819c03384b83908200426b1cd618202012031fc099000f022c6ad831814c2⟩,
⟨2849,0xf883fc1d00be05b82c0152087,4,0x24ce6894d431a8b⟩,
⟨2147,0x3755a6d0f804001fe0f107403901c20b004c02400f20680268050018005,26,0x1b780191ab4218c11218041ffa5b60b6f01a61f8c63847dd18cd01184eb0d6c9acb358e6b0cd5b9aba358a6b20d669ad5⟩,
⟨2147,0x1bd6dd569b42000e105f02f01700b705802a4142098048021c102079034010402800c,22,0xb6b959c31b249b84318de22d982c848570cee001e42109d693ac19c240488089ac735863360d669ad5⟩,
⟨2049,0x6ea8494100070830410e079034016006e018,74,0xb670e201ffa1db020085c512f4227444785af0ba03998747887315026a205c20b462bb83ed8c6a8fc9012e2004d7019cd32c064e8431809e0be00494244874c356e6ae8d629ac835b26b34ad2901135964048d6a80c317524eb04060c24180a33607bb8ccd358e6b0c10100900264003c92d81162e0e42080109ab60c6053086788cf419e631fca9b06c1⟩,
⟨3347,0xd6469b73fa11007f83f41e40f1074839017c0bc05b82c01520a604d026012007203800e806002000f8044018005,21,0x13721360613822d0479178c388016294ef318a03481b796592cae35100461ac3356e6ae8d629ac8⟩,
⟨3347,0x37afb22d6469b73fa10007f83f41e20e407082f81780b705802a413c09a04c024010e07903901c007803a01c00dc06002000f8074028011,26,0xc64111d3008577473e913d1ab405f01ca0de22d982c8468998ff35a00230d639ac324b66480c9d1aba358a6b2004f000f⟩,
⟨3206,0x3647ac8d36e5d822010007f83f41e20e907083701820b005482400f20720380160082030010007c022005,15,0x5b70d44984e30806a847100dbc1bc4321806907b52cb63510d639ac3⟩,
⟨3206,0x1bd7d6409282000ff07e83c41c20c105c02dc1520a104f024010e07903901c00b003c01b80c0040018,45,0x16732d2e5b64b6b18042bba35681ca0de22d982c846430d130e00031005a0a4c0be00494244819635c01d30d5b9aba358a6b200460ba935860808007925b35786ad831814c219e233d06798c7f2a6c6480c96993a⟩,
⟨3206,0x9282000f1070830410e079034016006e018,48,0x24615cc4328a7b1ffa2e080d30fc62dbc3eecc69926e2b385b645909ada202a40ecc809acd190c003c06181321018301466c0f77199a5c1c8410090022c33c467a0cf30d8242a067010af19c200845c519cd35bc20045d48c7f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨3334,0xdebed3b645ac7ce8e5d813009003c81680b004901d00dc06002000f8074028005,28,0xb8a39985a30d0604403ed800d8033034225e8233046108b40b1401a836f01184eb0c901ab735746b14d641acd013c0310c9d04bb⟩,
⟨3347,0x6f5c16e07903401940b003c01c00dc028005,6,0x53d8573170406987e319cd⟩,
⟨1729,0x494100070830410e079034016006e018,76,0x12f4272826c16642d283ff4439977a2f762e10bdd18dd1f6c3ee86899aa3344057749358d441ab4341804b809e0be0049405a1ae00e986adc25d9aba032a6b14d641acd320040808121028190c2e28ce6993a325a42bc8541ade100254d86798cf10d826ad831800c317524eb04060c0519b033806709ac7358608080480c7f0264003ca61125b022c5c1c8410021⟩,
⟨2049,0x37adac707c03841820b7054828012008704081f80e0041,10,0x50d161d2f22404480910ae19dc6b789d693ac⟩,
⟨3206,0x26708003841820a9050027812008704081e40d005802080dc050019,44,0x1ef43bcc7950e741fae5774d6419001f68356cd62858135766ae834805e01a88179c1c304bb171405302a680480170344cce6992d100242105d48ccd1018301466c0ce1358e6b0c10114c224b65c1c090000f⟩,
⟨2147,0xdeb69b42000e106082e016e0a9050824010e08103c81a0082014,30,0xd5b8494357402940501ac51bc46b20b661acd164240448091ad510c642b86771ade2984003c84213ad275833606709ac7358633c467a0cf3⟩,
⟨1729,0x24a080038418208703c81a00b0037,38,0x73a1ac807d46b1424a1aba0d201d342f005e70b9001d025d854d009002e0ce6993a325a218c64301200d8225585d4880c1eee3334b839082004208080480c7f0264003ca610116⟩,
⟨3206,0x1b4ed6469b73a397608804001e40f107403841b80d806082f01740b7054828012008703000c004001f,15,0x36f006907b51ee03568d39124e2496003c9d61ac32c3a6b14d6404bb⟩,
⟨2775,0x36f9ac8d36e74423811008003f41e40f107403841b00c105c02dc1520a0048021c0c0041018008003e018,22,0x1b78ad71ab45830abf970e190c02d0bc8808c001e4eb0d61961d35b212ec3179ab735746b14d6414c2⟩,
⟨3206,0xdebeea82000f107083601820b805b82a414009e048021c0fc07c038018008203c01b80c0040018,41,0xffd08020684b6f097a09a80278b5909ca0be05a70a9e0b2114345c5c8500ad7097618bc3a61ab735746b14d6418ff359a4044d659ad5275a6b1cd618202324064e8103192d001e18c0a61161d⟩,
⟨3206,0x1bd708003c41c20d806082e016e0a9050027812008703f01f00ec074038018008203c01b80c0040018,25,0x7b51bc4351031790a632024110d5b9659353e3378d1e1a38143455ecbc890af21503218b0e9ac30404003ca611920⟩,
⟨3334,0x6b234db97608804001fe0fd07903841b00c105b82c01520a0048021c0e407003000c004001f,11,0x36f03da80d31a88396450d0f65001e6b0cbc884bb⟩,
⟨3347,0x3645a9bcbb04402000ff07e83e81c20be05e02dc14009004381e40c005902480c004001f,18,0xa3612972e4e4794c338f67309636f07100ef301a41ed46c1000f358e3b5cd6684bb⟩,
⟨3206,0x9282000e106082a414009e048021c10207902c80dc060018,72,0x269c4c80bfe86bc28a43dc07a9870025cc69d0a7799ec344a6834d039aa235465e2c92b913d1ab4344c669977a2c32341805a04bb0c5e1d30d5b9aba358a6b20bc89047359a64008541081204840a06710cec190c18c09d6080c180a33807bb8ccd24b63b5c76a0ed3324064e8103192d10026b1cd6182022e0e42086708cd8210831fc00794c2⟩,
⟨1698,0x1baad3683c41c20b705802a412008703c81c00b2019,5,0x6a220224210d639ac3⟩,
⟨3283,0x34da24a08003c41c20c1054828012008704081e40b2019,23,0x4110c621a381a88595cb2a957f14345e4485790a821021a88b0e8cd819c033847bb8ccd18fe5c1c8410689⟩,
⟨3212,0x6bdb58f9a4cbb84702000fd07d03a01c20d806483041700b1054829814008703001580a8041010007002800c,15,0x4c84a29134e25cc67b0d129a0d35463230bc587191e445e4489e9257⟩,
⟨2049,0x49410007083041520a004f024010e08103c816406e030,70,0x94a028e08f2449c71005e8058a015c16602e400ea12ec646177a356e586489e9aba14343568d6283ea1de63510d6417910d32411cd669ad0320042a0812102819c433b06698b0c0d241a3c3448120190c0818c9d192d32402004009108417524eb04060c0519b033806708f77199a6b1cd61820218fe003ca61125b2e0e420876b8ed3⟩,
⟨3206,0x6eab4da10007883841820b805b82a414209e048021c1020790340164082018,47,0x61247be9a751c4049a8c0215dd08c635682218d840de83c181f500c801886500c9d0863013c04942f804890e986adcd5d1ac535906b34ad2901135aa003c8420ccd101830906028cd8358e6b0c92d8ed719e254d831814c2⟩,
⟨3212,0x34da11c08803c41d20e106082a414209003e01e40ec074030016408203c0180080030005,26,0x730199b208836f4b2d87b51b0435e07420d5a07d4032004f1ac8024a17c057104890c5e6adc66f164029846b1cd619536⟩,
⟨3283,0x3591a6d08e04402000fd07883a01c20d806603041700a9053028412008702080c0040018,20,0x25245f609419a4a34846010aee8d5a0f6a2930244862f356e6ae8d628de235905308d618cf1⟩,
⟨3206,0x69b42000f107083041700b7054828413c09004382040f206802c8104060018,44,0x1ffa0874b6f021f1bc63eecc698d5b358a49b8d5d18042b386b68d5b96d920762b888249901359a334cb660b21191864e8c9010af21506b78643000f199a20306028ce019c2496c76b8ed41da633c467a0cf3⟩,
⟨3206,0x34da10007083041700b7054828413c09004382040f206802c8104060018,47,0x4bfcbff929434943880aee913d08c635106ad04431b041bd01f500c80188027809285f009121d30d5b9aba358a6b20ca0193a208e6b34d6f102419d8321831814c2001e42104060c24180a3360d639ac324b63b5c6789536⟩,
⟨3212,0xd3683c41d20a903c81c00b2019,5,0xeea0d2e3510b200689⟩,
⟨3283,0xf804001fa0f107403841b00c905802a414c087,10,0xbec18d925244a0cb6b9a4a34846010aee96cc⟩,
⟨3294,0x69b423811807083201820a104f01e40b20370100064018005,12,0x16c12503a61ab70e346ae81f50d5b0d2e54d80900689⟩,
⟨3212,0x1a6d08003c41c20c905f02dc1600a9048021c0fc07c03c81c00b2019,8,0x19a62c8485790a819181a8892d8ed7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨33,0x12504001c20c104381e40d0037,47,0x125005b1ab70e986ae838d1ac507d46b2034c9acd2048323066f0b0c327464b44318120190c54d867a0cf110023b4c3608116358e6b0c10100902e0e3ddc6708ce019b04208602880c199a008409914c2001e030c5d48c7f⟩,
⟨144,0xda76c842fc0e106482f816e0b0050027c12208703f81c4082037,11,0x2c707878fcd231c4364d0719f2229844dc8a891e2⟩,
⟨278,0x6eab4db9d012504041fc0fc07082f8140098048821c0f2071034016006e030,48,0xe842c7058d0fb6047427b03380d5a01205c1c4ed083e337a667cced89cb0f0e429c66b8c060eee6728ce419c7339a2d3457d01ff162432885c7800f21082ea463f90b32de46b20d669ad50c606ad8d691aca35b26b2cd639ac3⟩,
⟨278,0x24a070830415009104381e40d0037,55,0x4410c551867231c464c86c9a0e33ee67cccf9114c23c42070406881d0f645c1c7798f88226e503434c869e0d483b5c08b1ad935a46b2c8109aca0c606b1cd5b1ac311f823f8a61095601865ef8b790cff19ea31fc5a617c021664210be09ac8359a6b545a48021⟩,
⟨260,0x9281c20c105b027c12208703c81a00b0037,46,0x65103c015b440f008215d71ad46b1c9728b1f358668885cf8fdd357a67d03dc91e4232220b47c98f9a1f105c1ca61008c001e030c84210b32f7c5bc867e0cff19ea5f04be01ad5169244d808b0b8f00422ea463f9151⟩,
⟨306,0x6a42020e105f02dc1600a9050027c122087,7,0x615c8c8918e33ec6838d121a20⟩,
⟨1729,0x3755a6c12506a02300fe07e03c01c20bc05c02dc1600a9050026012208e04382000f206802c00dc060028,40,0x24e063fc69c0d5c1bc43790094085b0bba29dc2b7118720a2207085387ab33926720ce68c061d702d34651102335a4575c43a08e4024018c0d5b1abd001e2ea463f9acd35aa44d85b2925b⟩,
⟨260,0x4940e1060827c12208703c81a00b0037,39,0x68c014691d62fe66380c669ac72b8c5730d6192e50d824ba409911e224b604108a894c20024003c4ab00c321665ef8b790cfc19fe33f867a97c12f802d2489b0116171e00845d48c7f⟩,
⟨260,0x24a070830412208703c81a00b0037,56,0x163e07a08aa0de21c40461c534125b2e0e276840d1977337a272c3c38cd7180c6728ce68b4d15f42c486511ad920786b2c8109aca358e6b0c5cf820003fe04105c794c2001e030c5d497be2de433f067f0cf518fe6ae85a617c021664210be09acd35aa2d240108116⟩,
⟨1729,0x1b2207082e01600a9050026012208e04381e40c2059,6,0xd5e9ab6163e18c06c3069e⟩,
⟨1963,0x1d20e705f02dc1640a904b0238110087,8,0x34600a348eb17f331c00048007925b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<108 then (if page<54 then (if page<27 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then 0x840104020003e007a00f001d803a00722be001c0037006c00d40198032006200c0017802e005a00ac01500290050009c01300250048008c0110020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0x102020003f807e00fa01f003d807a00f201e003b807600ea01d0039807200e201c0037806e00da01b0035806a00d201a0033806600ca0190031806200c2018002f805e00ba017002d805a00b2016002b9aee00ac015402a005300a40144028004f009c0134026004b009401240240047008c01140220043 else 0x17402e405c00b71fbc2f0805b00b501686b9405980b2016202c00578eb504c86b8805700ad015802ac05500a90150029c05300a50148028c58600a201420ef4050009f013c027404e009b0134026404c0cde012e025804a809401260248047808e011a0230045808a011202200438086010a02100418082)) else (if page<4 then 0x1f003dc07b00f501e803cc07900f101e003bc07700ed01d803ac07500e901d0039c07300e501c8038c07100e101c0037c06f00dd01b8036c06d00d901b0035c06b00d501a8079406980d201a217d406800cf019c033406600cb019403240640a67018e031806280c40184030406000bf017c02f405e00bb else (if page<5 then 0x26a2b8809a16bc026604c40981af600582204097812e025a04b0095812a025204a00938126024a049009181220242048008f811e0826047408e011b0234046408c01170902045408a011302240444088010f021c0434086010b021404240840107020c041408181020202040007f80fd01f803ec07d00f9 else 0x2ea05d00b9817202e205c00b7816e35c605b40b6016b02d405a40b4016702cc05940b2016302c405840b0015f02bc05740ae015b02b405640ac015702ac05540aa015302a405440a8014f029c05340a6014b02941fd00a48148028e05180a28144028605080a08140027e04f409e013b027404e009b8136))) else (if page<9 then (if page<7 then 0x36a06d00d981b2036206c00d781ae035a06b00d581aa035206a00d381a6034a06900d181a2034206800cf819e033a06700cd819a033206600cb8196032a06500c98192032206400c7818e031a06300c5818a031206200c38186030a06100c18182030206000bf817e02fa05f00bd817a02f205e00bb8176 else (if page<8 then 0x3ee07d80fa81f403e207c00f781ee03da07b00f581ea03d207a00f381e635d207900f101e303c207800ef81de03ba07700ed81da03b207600eb81d603aa07500e981d203a207400e781ce039a07300e581ca039207200e381c6038a07100e181c2038207000df81be037a06f00dd81ba037206e00db81b6 else 0x47408e411c0237046c08d411a0233046408c4118022f045c08b4116022b045408a41140227044c0894112022304440884110021f043c087410e021b0434086410c0217042c085410a021304240844108020f041c0834106020b041408241040207040c081410202030404080410001ff03fa07f00fd81f8)) else (if page<11 then (if page<10 then 0x4f609e813c827804ee09d813a827404e609c8138827004de09b8136826c04d609a8134826804ce0998132826304c40984130025f04bc097412e025b04b4096412c025704ac095412a025304a40944128024f049c0934126024b049409241240247048c0914122024304840904120023f047c08f411e023b else 0x5760ae815c82b8056e0ad815a82b405660ac815882b0055e0ab815682ac05560aa815482a8054e0a9815282a405460a8815082a0053e0a7814e829c05360a6814c8298052e0a5814a829405260a481488290051e0a38146828c05160a281448288050e0a18142828405060a08140828004fe09f813e827c) else (if page<12 then 0x5f40be417c02f705ec0bd417a02f305e40bc475d82f005de0bb817682ec05d60ba817482e805ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b4816882d0059e0b3816682cc05960b2816482c8058e0b1816282c405860b0816082c0057e0af815e82bc else 0x6740ce419c0337066c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327064c0c94192032306440c84190031f063c0c7418e031b06340c6418c0317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307060c0c14182030306040c0418002ff05fc0bf417e02fb)))) else (if page<20 then (if page<16 then (if page<14 then 0x6f40de41bc037706ec0dd41ba037306e40dc41b8036f06dc0db41b6036b06d40da41b4036706cc0d941b2036306c40d841b0035f06bc0d741ae035b06b40d641ac035706ac0d541aa035306a40d441a8034f069c0d341a6034b06940d241a40347068c0d141a2034306840d041a0033f067c0cf419e033b else (if page<15 then 0x7700edc1db03b507680ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c4eb03a207420e801cf839e073a0e701cd839a07320e601cb8396072a0e501c9839235c80e441c8038f071c0e341c6038b07140e241c40387070c0e141c2038307040e041c0037f06fc0df41be037b else 0x7f00fdc1fb03f507e80fcc1f903f107e03c881f783ee07da0fb01f583ea07d20fa01f383e607c80f8c1f103e107c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd07980f2c1e503c907900f1c1e303c507880f0c1e105f807820f001df83be07780eec1dd03b9)) else (if page<18 then (if page<17 then 0x87210e021b8436086a10d02198432086210c0217842e085a10b0215842a085210a02138426084a109021184220842108020f841e083a107020d841a0832106020b8416082a105020904110820103c207040d0818102c20504090810101c20304050808100c201040108000ffc1ff03fd07f80fec1fd03f9 else 0x8f411e423c047708ec11d423a047308e411c4238046f08dc11b4236046b08d411a4234046708cc1194232046308c41184230045f08bc117422e045b08b4116022b845608aa1150229845208a21140227844e089a1130225844a089211202238446088a111022184420882110021f843e087a10f021d843a) else (if page<19 then 0x97a12f025d84ba097212e025b84b6096a12d025984b2096212c025784ae095a12b025584aa095212a025384a6094a129025184a20942128024f849e093a127024d849a0932125c24b04950928124c24904910920123c247048d0918122c24504890910121c24304850908120c241047f08fc11f423e047b else 0x9f413e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e309c419e427084e009be137826e84dc09b6136826c84d809ae135826a84d409a6134826884d0099e133826684cc0996132826484c8098e13182628a4c14d2131026184c20982130025f84be))) else (if page<23 then (if page<21 then 0xa7214e029b85360a6a14d029985320a6214c0297852e0a5a14b0295852a0a5214a029385260a4a149029185220a42148028f851e0a3a147028d851a0a32146028b85160a2a145028985120a221440287850e0a1a1430285850a0a12142028385060a0a141028185020a02140027f84fe09fa00fc27e04fb else (if page<22 then 0xaec15d42ba05730ae415c42b8056f0adc15b42b6056b0ad415a42b405670acc15942b205630ac415842b0055f0abc15742ae055b0ab415642ac05570aac15542aa0ad80aa615482a885500a9e15382a6854c0a9615282a485480a8e15182a285440a8615082a085400a7e36bc09f053e0a7a14f029d853a else 0xb7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a60b48168c2d105a10b40167c2cf059d0b38166c2cd05990b2e16582ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0e16182c285840b0616082c0057f0afc15f42be057b0af415e42bc0577)) else (if page<25 then (if page<24 then 0xbec17d02f98c2203fc03f82f90ad70be217c02f785ee0bda17b02f585ea0bd217a02f385e60bca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce0b9a17302e585ca0b9217202e385c60b8a17102e185c20b8217002df85be0b7a16f02dd85ba else 0xc6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a031386260c4a189031186220c42188030f861e0c3a187030d861a0c32186030b86160c2a185030986120c221840307860e0c1a183030594810c14182430406070c0c181430206030c04180430005ff0bfc17f42fe05fb006817e42fb9ae0) else (if page<26 then 0xce419c4338066f0cdc19b4336066b0cd419a433406670ccc199446606640cc41984d7886600cbe197832e865c0cb6196832c86580cae195832a86540ca6194832886500c9e1938326864c0c961928d7086630c926b7c32406460c8a191032186420c82190031f863e0c7a18f031d863a0c7218e031b8636 else 0xd641ac435806af0d5c1ab435606ab0d541aa435406a70d4c1a9435206a30d421a88350069f0d3c1a7434e069b0d341a6434c06970d2c1a5434a06930d241a44348068f0d1c1a34346068b0d141a2434406870d0c1a1434206830d041a04340067f0cfc19f433e104d0cf619e833c06770cec19d433a0673))))) else (if page<40 then (if page<33 then (if page<30 then (if page<28 then 0xde81bcc37906f10de01bbc37706ed0dd81bac37506e90dd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd0d981b2c36506c90d901b1c36306c50d881b0c36106c00d7e1af835e86bc0d761ae835c86b80d6e1ad835a86b3 else (if page<29 then 0xe661cc839887300e5e1cb8396872c0e561ca839487280e4e1c9839287240e461c8839087200e3e1c7838e871c0e361c6838c87180e2e1c5838a87140e261c4838892550e201c3c387070d0e181c2c38507090e101c1c38307050e081c0c38107010e001bfc37f06fd0df81bec37d06f90df01bdc37b06f5 else 0xee01dbc3b7076d0ed81dac3b5076935da1da03b387660eca463c3b987630ec41d843b0075f0ebc1d743ae04980eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd839a8734)) else (if page<31 then 0xf5a16603d607aa35e61ea43d407a70f4c1e943d207a30f441e843d0079f0f3c1e743ce079b0f341e643cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c6078b0f141e243c407870f0c1e147a20b180f081e0c3c107810f001dfc3bf10b20efa1df03bd877a0ef21de03bb87760eea1dd03b90771 else (if page<32 then 0xfd41fa43f407e70fcc1f943f207e30fc41f843f007df0fbc1f743ee07db0fb41f643ec07d70fac1f543ea07d30fa41f443e807cf0f9c1f343e607cb0f941f243e407c70f8c1f143e207c30f841f043e007bf0f7c07cc3de87bc0f761ee83dc07b70c8e1ed83da87b40f662c08d7a87b20f621ec03d787ae else 0x105620a84148828104e20984128824104620884108820103e207840e881c1036206840c8818102e205840a8814102620484088810101e2038406880c101620284048808100e20184028804100607e840007ff0ffc1ff43fe07fb0ff41fe43fc07f70fec1fd404887f30fe41fc43f807ef0fdc1fb43f607eb))) else (if page<36 then (if page<34 then 0x10d821ac435086910d0219c433086510c82188430886010be217842e885c10b6216842c885810ae215842a885410a621484288850109e2138426884c109621284248848108e21184228844108621084208840107e20f841e883c107620e841c8838106e20d841a8834106620c84188830105e20b8416882c else (if page<35 then 0x115a22b045588aa115222a045388a6114a229045188a21142228044f889e113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a22104418882110021fc43f087d10f821ec43d087910f021dc43b087510e821cc439087110e021bc437086d else 0x11da23b047588ea11d223a047388e611ca239047108e111c0237c46f08dd11b8236c46d058111b2236046b88d611aa235046988d211a2234046788ce119a232c46508c91190231c46308c51188230c46108c1118022fc45f0139117a22f045d88ba117222e045b88b6116a22d045908e3116222c045788ae)) else (if page<38 then (if page<37 then 0x125a24b0495892a125224a04938926124a249049189221242248048f891e123a247048d891a1232246048b8916122a2450489891212222440487890e121a2430485890a121224204838906120a241048189021202240047f88fe11fa23f047d88fa11f223e047b88f611ea23d047988f211e223c047788ee else 0x12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af895e12ba25704ad895a12b225604ab895612aa25504a9895212a225404a7894e129a25304a5894a129225204a38946128a25104a189421282250049f893e127a24f049d893a127224e049b8936126a24d04998932126224c0497892e) else (if page<39 then 0x135a26b04d589aa135226a04d389a6134a26904d189a2134226804cf899e133a26704cd899a133226604cb8996132a26504c98992132226404c7898e131a26304c5898a131226204c38986130a26104c18982130226004bf897e12fa25f04bd897a12f225e04bb897612ea25d04b9897212e225c04b7896e else 0x13da27b04f589ea1cd027a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713aa27504e989d213a227404e789ce139a27304e589ca139227204e389c6138a27104e189c2138227004df89be137a26f04dd89ba137226e04db89b6136a26d04d989b2136226c04d789ae)))) else (if page<47 then (if page<43 then (if page<41 then 0x90028b45160a2b145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b1432286050b8a16142a28505098a12142228405078a0e141a28305058a0a141228205038a06140a28105018a02140228004ff89fe13fa27f04fd89fa13f227e04fb89f613ea27d04f989f213e227c04f789ee else (if page<42 then 0x14e229c05378a6e14da29b05358a6a14cc29945320a6314c429845300a5f14bc297452e0a5b14b4296452c0a5714ac295452a0a5314a429445280a4f149c030c5258a4a149229205238a46148a29105218a421482290051f8a3e147a28f051d8a3a147228e051b8a36146a28d05198a32146228c05178a2e else 0x15602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d0a9915302a5c54b0a9515286b985498a9215222a405478a8e151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a14f229e053b8a7614ea29d05398a72)) else (if page<45 then (if page<44 then 0x15e42bc45780aef15dc2bb45760aeb15d42ba45740ae715cc2b945720ae315c22b8056f8ade15ba2b7056d8ada15b207e456b0ad515a82b4c5690ad115a02b3c5670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac115802afc55f0abd15782aec55d0ab915702adc55b0ab515682acc5590ab1 else 0x166a2cd05998b3216622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c90591809035d62c885900b1e163a2c7058d8b1a16322c5c58b0b1516282c4c5890b1116202c3c5870b0d16162c285848b080bf42c1c5830b0516082c0c5808b0015fe2bf857e8afc15f62be857c8af715ec2bd457a0af3) else (if page<46 then 0x16e22dc05b78b6e16da2db0d738b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b16942d24010811616902d1c5a30b4516886bbc5a18b4216822d0059f8b3e167a2cf059d8b3a1672041059b8b36 else 0x175e2eb85d68bac17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c0b4a2e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c11ae817022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b7616ea2dd05b98b72))) else (if page<50 then (if page<48 then 0x17e02fbc5f70bed17d82fac5f50be917d02f9c5f30be517c82f8c5f10be117c02f7c5ef0bdd17b82f6c5ed0bd917b02f5c5eb0bd517a82f4c5e90bd117a02f3c5e70bcd17982f2c5e50bc917902f1c5e30bc517882f0c5e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0 else (if page<49 then 0x186430c46180c2f185c30b46160c2b185430a46140c27184c30946120c231842308060f8c1e183a307060d0c191830305c60b0c151828304c6090c111820303c6070c0d1818302c6050c091810301c6030c051808300c6010c0118002ffc5ff0bfd17f82fec5fd0bf917f02fdc5fb0bf517e82fcc5f90bf1 else 0x18e431c46380c6f18dc31b46360c6b18d431a46340c6718cc31946320c6318c431846300c5f18bc317462e0c5b18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346260c4b189431246240c47188c31146220c43188431046200c3f187c30f461e0c3b187430e461c0c37186c30d461a0c33)) else (if page<52 then (if page<51 then 0x196a32d06590cb1196032bc6570cad195832ac6550ca91950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324c6490c911920323c6470c8d191632286448c88190e32146420c83190432046400c7f18fc31f463e0c7b18f431e463c0c7718ec31d463a0c73 else 0x19f033dc67b0cf519e833cc6790cf119e033bc6770ced19d833ac6750ce919d0339c6730ce519c8338c6710ce119c0337c66e8cdc19b6336866c8cd819ac335466a0cd219a233406678cce199a33306658cca199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6) else (if page<53 then 0x1a7434e469c0d371a6c34d469a0d331a6434c46980d2f1a5c34b46960d2b1a5434a46940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a0d121a2234406878d0e1a1a34306858d0a1a1234206838d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf9 else 0x1aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e353858f8d4d1a98352c6a50d491a90351c6a30d451a882ce06a18d421a82350022c8d3f1a7c34f469e0d3b)))))) else (if page<81 then (if page<67 then (if page<60 then (if page<57 then (if page<55 then 0x1b7036dc6db0db51b6836cc6d90db11b6036b86d68dac1b5636a86d48da81b4e36986d28da41b4636886d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc8d78 else (if page<56 then 0x1bf037dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd11ba0373c6e70dcd1b98372c6e50dc91b90371c6e30dc51b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db9 else 0x1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e261c4a38907118e221c42388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e121c2238407078e0e1c1a38307050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df9)) else (if page<58 then 0x1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda39b07358e6a0d6839a47338e661cca39907318e621cc2398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307258e4a1c9239207238e461c8a39107218e421c82390071f8e3e1c7a38f071d8e3a else (if page<59 then 0x1d743ae475c0eb71d6c3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e961d2a3a507498e921d223a407478e8e1d1a3a307458e8a1d123a207438e861d0a3a107418e821d023a0073f8e7e1cfa39f073d8e7a else 0x1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba47740ee71dcc3b947720ee31dc43b847700edf1dbc3b7476e0edb1db43b6476c0ed71dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb1d943b243608ec81d8e3b187628ec41d863b087608ec01d7e3af875e8ebc))) else (if page<63 then (if page<61 then 0x1e703cdc79b08021e6a3cd07998f321e623cc07978f2e1e5a3cb079583e51e543ca47940f271e4c3c947920f2335d43c847900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c047800eff1dfc3bf477e0efb else (if page<62 then 0x1ef03ddc7bb0f751ee83dcc7b90f711ee03dbc7b70f6d1ed83dac7b50f691ed03d9c7b30f651ec83d8c7b10f611ec03d7c7af128a1eba3d6c7ad0f591eb03d5c7ab0f551ea83d4c7a90f511ea03d3c7a70f4d1e983d2c7a50f491e903d1c7a30f451e863d087a08f4024a03cfc79f0f3d1e783cec79d0f39 else 0x1f703edc7db0fb51f683ecc7d90fb11f603ebc7d70fad1f583eac7d50fa91f503e9c7d30fa51f483e8c7d10fa11f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f911f203e3c7c70f8d1f183e2c7c50f891f103e1c7c30f851f083e0c7c10f811f003dfc7bf0f7d1ef83dec7bd0f79)) else (if page<65 then (if page<64 then 0x1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe81fce3f987f28fe41fc63f887f08fe01fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd11fa03f3c7e70fcd1f983f2c7e50fc91f903f1c7e30fc51f883f0c7e10fc11f803efc7df0fbd1f783eec7dd0fb9 else 0x207240e081b9036206a40d08199032206240c0817902e205a40b0815902a205240a08139026204a409081190222042408080f901e203a407080d901a2032406080b9016202a40508099012202222ccd781010201e4038806900c201640288049008200e401880290042006400880090001ffe3ff87fe8ffc) else (if page<66 then 0x20f641e883c907820ee41d883a907420e641c8838907020de41b8836906c20d641a8834906820ce4198832906420c64188830906020be417882e905c20b6416882c905820ae415882a905420a641488289050209e4130825904a209241208239046208a411082190422082410081f903e207a40f081d903a else 0x217842ec85d10b9217042dc85b10b5216842cc85890b0215e42b885690ac215642a885490a8214e429885290a42146428885090a0213e427884e909c2136426884c9098212e425884a9094212642488489090211e4238846908c211642288449088210e4218842908421064208840908020fe41f883e907c)))) else (if page<74 then (if page<70 then (if page<68 then 0x21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e821ce439887290e421c6438887090e021be437886e90dc21b6436886c87ab21b0435c86b10d521a8434c86910d121a0433c86710cd2198432c86510c92190431c86310c52188430c86110c1218042fc85f10bd else (if page<69 then 0x227a44f089d913a227244e089b9136226a44d08999132226244c0897912e225a44b0895912a225244a08939126224a449089191222242448088f911e223a447088d911a2232446088b9116222a4450889911222224440887910e221a4430885910a22124420883910622064408880910021fe43f887e90fc else 0x22fa45f08bd917a22f245e08bb917622ea45d08b9917222e245c08b7916e22da45b08b5916a22d245a08b3916622ca45908b1916222c245808af915e22ba45708ad915a22b245608ab915622aa45508a9915222a245408a7914e229a45308a5914a229245208a39146228a45108a191422282450089f913e)) else (if page<72 then (if page<71 then 0x237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d791ae235a46b08d591aa235246a08d391a6234a46908d191a2234246808cf919e233a46708cd919a233246608cb9196232a46508c991922322464065981f2231c4634099118a231246208c39186230a46108c19182230246008bf917e else 0x23f847ec8fd11f923f047dc8fb11f523e847cc8f911f123e047bc8f711ed23d847ac8f511e923d0479c8f311e523c8478c8f111e123c0477c8ef11dd23b8476c8ed11d923b0475c8eb11d523a8474c52691d223a247408e791ce239a47308e591ca239247208e391c6238a47108e191c2238247008df91be) else (if page<73 then 0x247a48ec91d1239247048dc91b1235246848cc9191231246048bc917122d245848ac91512292450489c91312252448488c91112212440487c90f121d2438486c90d12192430485c90b12152428484c90912112420483c907120d2418482c90512092410481c90312052408480c9011201240047fc8ff11fd else 0x24f449e493c127724ec49d493a127324e449c4938126f0ec849b8936926c24d649a4590926824ce4998932926424c64988930926024be497892e925c24b6496892c925824ae495860d925424a6334c9291251249e493850d124d249849289249248248e49189229244248649089209240247e6bb0882923e))) else (if page<77 then (if page<75 then 0x25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0253e4a7894e929c25364a6894c9298252e4a5894a929425264a489489290251e4a38946928c25164a249441287250c4a14942128325044a04940127f24fc49f493e127b else (if page<76 then 0x25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b3896692cc25964b2896492c8258e4b1896292c425864b0896092c0257e4af895e92bc else 0x26764ce899c9338266e4cd899a933426664cc89989330265e4cb8996932c26564ca89949328264e4c98992932426464c889909320263e4c7898e931c26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c18982930426064c08980930025fe4bf897e92fc)) else (if page<79 then (if page<78 then 0x26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b2936426c64d889b0936026be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6934c26964d289a49348268e4d189a2934426864d089a09340267e4cf899e933c else 0x27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c) else (if page<80 then 0x27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f293e427c64f889f093e027be4f789ee93dc27b64f689ec93d827ae4f589ea93d427a64f489e893d0279e4f389e693cc27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc else 0x287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc))))) else (if page<94 then (if page<87 then (if page<84 then (if page<82 then 0x28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c else (if page<83 then 0x297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca41148028fe51f8a3e947c else 0x29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd)) else (if page<85 then 0x2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd else (if page<86 then 0x2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d else 0x2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d))) else (if page<90 then (if page<88 then 0x2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd else (if page<89 then 0x2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0316052c08580cb0116012c0057fcaff15fd else 0x2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e)) else (if page<92 then (if page<91 then 0x2d7c5af4b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e else 0x2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf) else (if page<93 then 0x2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff else 0x2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f)))) else (if page<101 then (if page<97 then (if page<95 then 0x2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f else (if page<96 then 0x2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf else 0x307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff)) else (if page<99 then (if page<98 then 0x30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b30946124c241847308c6114c22184330846104c20183f else 0x317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f) else (if page<100 then 0x31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf else 0x327c64f4c9e193b327464e4c9c1937326c64d4c9a1933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff))) else (if page<104 then (if page<102 then 0x32fc65f4cbe197b32f465e4cbc197732ec65d4cba197332e465c4cb8196f32dc65b4cb6196b32d465a4cb4196732cc6594cb2196332c46584cb0195f32bc6574cae195b32b46564cac195732ac6554caa195332a46544ca8194f329c6534ca6194b32946524ca41947328c6514ca2194332846504ca0193f else (if page<103 then 0x337e66f8cde99bc337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466684cd0199f333c6674cce199b33346664ccc1997332c6654cca199333246644cc8198f331c6634cc6198b33146624cc41987330c6614cc2198333046604cc0197f else 0x33fe67f8cfe99fc33f667e8cfc99f833ee67d8cfa99f433e667c8cf899f033de67b8cf699ec33d667a8cf499e833ce6798cf299e433c66788cf099e033be6778cee99dc33b66768cec99d833ae6758cea99d433a66748ce899d0339e6738ce699cc33966728ce499c8338e6718ce299c433866708ce099c0)) else (if page<106 then (if page<105 then 0x347e68f8d1e9a3c347668e8d1c9a38346e68d8d1a9a34346668c8d189a30345e68b8d169a2c345668a8d149a28344e6898d129a2434466888d109a20343e6878d0e9a1c34366868d0c9a18342e6858d0a9a1434266848d089a10341e6838d069a0c34166828d049a08340e6818d029a0434066808d009a00 else 0x34fe69f8d3e9a7c34f669e8d3c9a7834ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50349e6938d269a4c34966928d249a48348e6918d229a4434866908d209a40) else (if page<107 then 0x35826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d589ab0355e6ab8d569aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e9a9c35366a68d4c9a98352e6a58d4a9a9435266a48d489a90351e6a38d469a8c35166a28d449a88350e6a18d429a8435066a08d409a80 else 0x1ade35ba6b70d6d9ada35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac2))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6592 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6656 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6720 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6784 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6848 : ∀ i : Fin 29, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6877) : wantedMask i=outRhs i := by
  by_cases hh54 : i<3456
  · by_cases hh27 : i<1728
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
      · by_cases hh20 : i<1280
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
          · by_cases hh18 : i<1152
            · by_cases hh17 : i<1088
              · have h := outPg1024 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · have h := outPg1088 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
            · by_cases hh19 : i<1216
              · have h := outPg1152 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · have h := outPg1216 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
        · by_cases hh23 : i<1472
          · by_cases hh21 : i<1344
            · have h := outPg1280 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · by_cases hh22 : i<1408
              · have h := outPg1344 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := outPg1408 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
          · by_cases hh25 : i<1600
            · by_cases hh24 : i<1536
              · have h := outPg1472 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · have h := outPg1536 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
            · by_cases hh26 : i<1664
              · have h := outPg1600 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · have h := outPg1664 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
    · by_cases hh40 : i<2560
      · by_cases hh33 : i<2112
        · by_cases hh30 : i<1920
          · by_cases hh28 : i<1792
            · have h := outPg1728 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · by_cases hh29 : i<1856
              · have h := outPg1792 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
              · have h := outPg1856 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
          · by_cases hh31 : i<1984
            · have h := outPg1920 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · by_cases hh32 : i<2048
              · have h := outPg1984 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := outPg2048 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
        · by_cases hh36 : i<2304
          · by_cases hh34 : i<2176
            · have h := outPg2112 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · by_cases hh35 : i<2240
              · have h := outPg2176 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · have h := outPg2240 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
          · by_cases hh38 : i<2432
            · by_cases hh37 : i<2368
              · have h := outPg2304 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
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
      · by_cases hh47 : i<3008
        · by_cases hh43 : i<2752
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
          · by_cases hh45 : i<2880
            · by_cases hh44 : i<2816
              · have h := outPg2752 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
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
        · by_cases hh50 : i<3200
          · by_cases hh48 : i<3072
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
          · by_cases hh52 : i<3328
            · by_cases hh51 : i<3264
              · have h := outPg3200 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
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
  · by_cases hh81 : i<5184
    · by_cases hh67 : i<4288
      · by_cases hh60 : i<3840
        · by_cases hh57 : i<3648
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
        · by_cases hh63 : i<4032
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
          · by_cases hh65 : i<4160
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
              · have h := outPg4224 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
      · by_cases hh74 : i<4736
        · by_cases hh70 : i<4480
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
          · by_cases hh72 : i<4608
            · by_cases hh71 : i<4544
              · have h := outPg4480 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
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
        · by_cases hh77 : i<4928
          · by_cases hh75 : i<4800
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
          · by_cases hh79 : i<5056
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
              · have h := outPg5120 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
    · by_cases hh94 : i<6016
      · by_cases hh87 : i<5568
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
          · by_cases hh92 : i<5888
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
              · have h := outPg5952 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
      · by_cases hh101 : i<6464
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
        · by_cases hh104 : i<6656
          · by_cases hh102 : i<6528
            · have h := outPg6464 ⟨i-6464,by omega⟩
              rw [show 6464+(i-6464)=i by omega] at h
              exact h
            · by_cases hh103 : i<6592
              · have h := outPg6528 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := outPg6592 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
          · by_cases hh106 : i<6784
            · by_cases hh105 : i<6720
              · have h := outPg6656 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · have h := outPg6720 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
            · by_cases hh107 : i<6848
              · have h := outPg6784 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := outPg6848 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6879, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352) j)) : ∀ i<6877, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
