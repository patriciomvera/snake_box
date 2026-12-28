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
    let pair : Nat × Nat := if page<108 then (if page<54 then (if page<27 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then (0x2f32ff55018b100807320f090203c4041c19040303c8041c09100c06022f8501eb04400c307f090107201f0c0303c0082418040301e32d2f32fb0208018620090809160c0303c008291304032d32cf020238446012020807290c04019d5b2eab02bb552b402008050187338b101f07020f0b02051701023d10011f110501c3041910040401f630b61a1601901a160f11090601f630e601c0160a09070f0803019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d0704043a01f40c01900e380a0709030a0402e933c6710704040801020c0a031b02a201d920010f040b0803048632a9640a0c0614070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050303b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d060301b55b34ed1112130b0d080302bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c030905011868601807090305073f01050c01308801841f1805010218215f210711040e0137a401025b200183051305020402040300,602) else (if page<2 then (0x3c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e070301cf140d030531b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e01001070707032d33d901e007090906070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf051c010e11300b0236d7032404282506023484671040392f060333c609073048070a070b0d120e0c0304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f040433d44017091805032d02a530e62f10083960080401862d02a53195100839100f09380b042eea1b02bb166a40200704028f01cc31d21d192a06082f2011100c0301cc30b6301f30102110300f050410080e03715b30e61f30102140200907180c0203b1030809270503070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d031507022d338b1003040810180810111018283004141102018732e718686018070908072e130c02028d432eac02eb064238080f111f0b03019c31e128561107020f08210a0401c0201807040302b3019f2139040402b301c0201906050336e31c031127020211080231880c2f202040201118090301f731b50c100102030801102003020509020c10301f1110081003051a00,608) else (0x19f2138030433b101b7071921050401c020020501c11f18030432b2060810251a090107100a0430a402d93010130608104801070808070e0301e118060303338d03d8380319010408080231881f1c044557060404b231e3042508171107091729070c0201872d02a52d32a8045c350803378a010603c0010603bc042510040331863b040801991c0c07032ed803ae04184204020810020a0b0302ae0201e01a020109030c0901049d31d920201155030117100a02049d43319620206603011707090b0c0101c020100f04030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f10040336a04338040117070c080208010231c604172107018806032d01f931a20f10091c011b013f4f0c033c01031c01030c01032f8502b301e11e080408070136e6052b1421050203db2fb103a310542018070201bb061a24040333ad01cf111c03110602110e050c140b060332d104371907200325202217070d0d0231880180043d3b080c070230a40482120e15050333ad01cf111c03050401e32d339b0f090c010b204f200908100102090812021b02bb1601b119100f07035b33ab5b68031510140c090330fa01b60c36070901060809030a09080305039b3a080715030507080106010133d973450107071f070230da38780828071107190904049d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f0702019d31a801e802080707090f09031c0f140d07080705080133c618474004050600,621))) else (if page<4 then (0x1af0848030301cf210b042005035a33de205137050434a601b730030401c027020431e121380718081807035b019d329b7c040401f83291473f040401b5019d32d8073811060301b5019d32df38030e060308130908040332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040402a338284f41050501c03008030401c1300707040336f22d0b0418050238019f09100f0505018732ff38019f09110e0821090331861f1c0401a1050431861c031c09080f0306081040241c0e03019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a1708032f8502bb01c106191006036001900f0918200605262f2b3d1008081b06010502010f0e0302bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050333ac101001a1040501c0011f030501c10619030502e9019d32d11f110f07030710010e0c022d01df7130d801b810310f090720110808020d1002019f1c44030334e82002042d018834a50183110709170804019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c030433cb01e01f0938011f0a162202011b030e0301e11c02041c0e1b010205033a03d61a02010c060201fc030309040201c11628030332c202e901bd022605032eef02b33d0183201f0603049d2ef003ac022a38031e0803028f2d33c60c0401a10604378a09200304180d04081d0b060301b632f5306e3a07080c050900,577) else (if page<5 then (0x2a5328804082f20060302a531883b202048182908022f9002f8041f14240f1a08022f32d11c0e31030e070908083414280e0331884f350704311b21080331880180043706050631880180043c011f011b0803019d2e31937206081f280f0a0a0402e901cb32850608101f110f0a07100c0302bd32ee0111020b031d10211f10200a0f080813120101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f08092208020601900a060107010612210a02318a01800858180a0602328a5d030117010207080201db100e01020304070201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090201b434bd0265020c360705048631d978010205073302010301230d0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201b901e0080f0508030930080a02623707071a1a02040121020f0c010201f72f8502b3206001870702319368184057050232f7080f41073f4907022d2f33f1026319060401a70a0707020f060334b30198020535b219010e040301e0100b0404032d32cf01806022050433d1700c060138060232d10180700c0606060301d709100f0533060231863b0410018c050301a01818030433ef0f020634e24f01190f083007025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0a100f11090334a93741080709100f0809270b02018903ab30fe780708190f080a260b023192743b1804042ffd01f90f09100f060432c51b03cd0214100807191f0a0236e605300f1c050233fb300801c7180c050700,664) else (0x39538040612030315080131b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d050232fd28580f2005032008781f040301b701050708090718082807022e2d33af01be061427070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b0090718081117080236d70711112e05032d33fb01b7030533fb420273040533f930018601300504182018030301c0012003043696010810570a4f270a0e070334b3774903042d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a2003040187339d021c124e041b070a190b04019f30020501b718020533b101be11030501c00f1217040336de24190a12050304b52ebb03a62504182a0213110a0404b531a2011e200a1809061c14071d04010710110302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f180106060204872f8503ea0c38050336f60c142404032d3488716c020a070c0803028e34e80722180304070237820c2c0202050236ff201803030114070101f931881f1c044537202913050b00,543)))) else (if page<9 then (if page<7 then (0x30fc019008292f050402850804032d050403860d010219060707052d33b1280201c60f2404110904048631d97b0507370208080302e9019d32e0091b0c07020107070b0202a301af301a040331a93001873a04042d33f901df12080624070101892c31bb03bf0c0427091206010608110823100101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e0703028f2d33cf67090c0606090301130c0236da28020603a024020636fa081904060e1f0701318604374504082f202109022d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064005042f01f630df18010d1120050c073021210e0331850185241802021c0401170a022ed302a7287a0204183708110a03019d5b30e672020c2f180f0a0a0302a52fc201c41c1f0938040408301f09080e0302eb33ec03300c0a0604049d329c0204081f28110107100b02318a018040200f05035c02fd31d9780f19170a0e0903328a260e0c1711060432ff0f681107200b0607090a0236a1360707020a020306030218030301050109081b1401318a01801f221622060230fa2837202011103f0a07111a0c0136de180c0c2c050201e32d31ab01ff0907311f180d0b200c0336e313090314050301bb140c240402000636eb3c0204038c0c350c03100602038c044106090c0602038c0441060e07060236da250335040303ad0403082d050301c708111c04033191247428251a0a070808030b0201bb061a22040301bb061f1d0218060133d160100309062f070236de241a03140916070101c0201c030315050700,655) else (if page<8 then (0x38c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a93030081878080230b71b02ff4c0601080938090201f730cf0180103137060230a402cd0184010809182008022f853f02fc03053192740c2f04040c0c041804032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a930302067060304872ee903cf081007110f18110a0231f320700804024331d9021c1f061a07042ee901ef6001800810010608090f03150a072b100101805b150c030917070236e6240c14040236da301d0328050103ad30ce3017100801a0070201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f0702019d2f8602d3370709212027090331b8018037030432f003e70718040401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c050334e8070a072005021f01402830050332f003a641071424060304872ee903f6102005032f8502b301804017050331b80180400116050301b72808180402029059019d31e170030c21070f110b0230a302a34d4b2830060334970807110f050201c11e02042e33e77c0417050401ef010701bd2001b61a080712070301b5019d32b926013007030e090230a402f10179300503019d30f12030501f08191f062b0b0331d601ea6901af040402a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030432fd28580827050433df01f8020501c01f020501885b34ed02080708110724050b00,603) else (0x38c0c020435a60b010c040336da1104031c050235a9083860040331924f1015033818070202e833f21c070403028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de010503941d07030336da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a0101d70907090f050301e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c010304040202349511020240050136e3080403040333d9770d060121060203a4180403113f06012ebb02a7287c0408100f30090233d23037030301cc31b850121806082f080331e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a018008381705025b02a531860180044209070332b206083809020c070201f92f8502b301804f050333d4371803032f8502b30180400f0503318c0180082f1008083c0801432d32900a1e37210702328908182f2108103b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e940412806022fac028c183f1811401808330a0131b87a060859050201f92f8503b337040303db31d45b09082f2a07023293441b12040233ce06084f04035a31952020210f30070333ce010631b87a0640170a060231b86f0b0e1f3109070204872f8602e940040431b837202069013207012e32d650121e37200b31050a00,549))) else (if page<11 then (if page<10 then (0x38f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111050102d75028060105040612100a014d0e25020502020f03100a02338c048a020f07050407050e0a011001d0100e04061001d01707010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120c030201de020e020d0504080210260201c601090608030d0f0b1024020206110031c204052801c3050104872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e1042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c070132f326020c670953070102b343020402db1b3d41040201b632fc20401822060232df02db1642281906022602b31842040402f63d380952050101b42d5a2f338c08403d06510a01338e08085428050202ba33bd145324050236da180409035006012e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090133a31812025a18040849090136da15020433af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336e31309030805022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012806022d34b2042054111f070236da0c0c1c44050600,594) else (0x34b37e3a0107071f0702028f2eef03b340041d1716080231a2183f0a072a2e170a1e0a0301c0011f18040401c0211707040301c01722030401c0201801060f020808001e01030e0103060240030102a301c11e19072206013e01030e0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d06013801020801023e01031e01030e020803010401011e0102300103101002020e02020133fe1903050741060231a93001801030080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0c0335b10a130507300f0201070a0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120102d24010280601050406220a0101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038060121060600,465)) else (if page<12 then (0x318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030432f003e707110f181110080402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a10080e0220190b04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c06012d592d32d3481f050c0f0a18181f08080f38110231d902d2019718083006025b019d2f8603a32f3f060330e002cb20510f0729070230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d1003050302eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a060201895b30fc02cd1e064218031c073a0708090f010a290609060516070201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f28082104045b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f080332f70187170305348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f02080b00,607) else (0x1c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b032d33a95001a807210f20080333ae297738040433ae2901882718050331bc03f02e11040435ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a70e23030501af30020607051c0f081106044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027030608018720110405180703020c0807070333d47a4a030401b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb01804020100602019d31911871373f07030707090b0235ab021c29371807060b15040e0c04019d2eea02a718670180040d0805192603020c050502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d0134880180570a18170601328a183f0a071102150801019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060201895b30fc02cd041a60031c090f290c0333d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e001170102041107012d32eb018e2f3b077f0807050d0f0c0101b22c040e050e060201c0201807040301e0180304030e060131bc03ee112c040f06045a03a42d04080705100c080a00,601))))) else (if page<20 then (if page<16 then (if page<14 then (0x380810030140020e0301083802022018020230100202300103100808030101c0201008070501400103200206030120100f0184040501328c010531b101051008473f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070133fe10090f040301e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d050232f701940f0c050c30070136d70711020c020807122f0a0135a30e0119040536d70f0a0f08071907025c2d34a9780f09100807080a07280d01348701bf02080720060201e1170106051b0602029033cb7c072105052d33a95001a80711100f110f0a02039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c0030533ef071130040402a301c0012f0805032d3294038d0742050401c031020449724e01070721080800,477) else (if page<15 then (0x3cf010403cb01040c027203040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f080101af121e120e051a07013192740c1f1031060301953001c00f0918010e030402080c032d35a101060701090f090f07030710160f0133fe100711040333fe170a0730050201e0130507052b060204b531a51c0401851728070230a403e3380710050201c0012e030432f004b7020536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f06012f8602b27709404406024330df7a064f1101170803049d329c06084304110107100c0b0201c12e0907040301e0010e090106050a080131d902d201971838050233ef0f190f191f060234a601af112718050333fe3a020401c0270a030401b70930010e050334a601af1127110504019d31a901af08092e0a0718090201f00807030213060235901d04387f0702180f090201b70c1e1e0807060131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad020408470502180840030138082003012d31f11302b4110f121806080a5e0c03400103041c0240203e021e080101cb2fa1018801b63a0107019708021030020220200202201010090400,545) else (0x348401bb0b152411060133fd60130903320f070101c0201c03030e060130e11c02d2019f031a1c03040d0a0133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d06032d30db1f1c04019c21070331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050401d101f93f0a0710060401eb021804140403070301e11b010204033501f901e0030702fb5e020702ae01aa1c0218021a0201090a0201fc0303060402048731e304253741080408090101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090101c020100f03020c070036c6010134e3010133b0010132bd010104a601010492010136b867020130010122010101801d020110010101fc03040e040101e01e01090b050120100f060401040101020b02002ef002d13207230204081f17024e0c0132dc50301f280502038320181f160a080702019f2f8503b32721073f070103860d010202333007012c018934a00f1120480809070917100d02328a08171820070927080131f3120e78040201f9010d010918160a080231f32071030301895a34c701060701090f090f070307260f0103df010403da010403d7010403d20c02220a0500,512))) else (if page<18 then (if page<17 then (0x21e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf7e026b0617070233d1600b120b0502027e6010020d0603018060100c03050302bd60120a02010907022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c0303063807015b2c01f930d6303b18110807090f0a260b021003351301048631d908420234060c2513220b0134b02403641009020405170a0236e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad010603a5010603a00106039d01060398300c03091806015a5b02a52ed801a20a01822b1008182209050a261920120301f8319030101f0917191809072017081108081102542b030608030904140c0a00,474) else (0x31e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c0301018001032001031001030208020201f00f043804014001021001020220020108010201bd4101180401201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100e020f04000180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010907022f864503c7041a010306080201e01e010504080e0700,424)) else (if page<19 then (0x2eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4002020382200b02137906012f8501bb01af141d280602318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac02f06a03022eac03ad022b040203ad020c1f6105012eef02ea404604022eef03aa083e4b050101e0100f03023c060101e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a27050132ae01801f08194808200801038a10086f0c050301c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd09681804023381107613040201c0300f030301c0350204020a02290a09060201c03f03020418060134e7030840301f11070131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b04032ef002ca2028180713070403bb0a68030301c0201f03020c06011731c2202066200b070131e110019903022eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f09040231cc200f091a6a060301c0201f05040301c03f020501e01f02051a061903020408100800,521) else (0x2f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090232bd61020c09085a061f0504380c0232bb7010124e1f09013709020180600718051329070202ff2d2eac02cf0c10601f07201a0b026e2f8502bb6858050402a132200717014f07045b319602a12f071c0205170102113c200e0302a5328604480f09081008026001900f091f1a0f070233fe21020536ef180f180403309f01a90f300a0e060330b61801a83f0a08060908020188018601f72fc002b90f0809072109070f09182008080f130132dc01af180f0a11060240010320020e030132d05c643e0d0501338b3947440402018630eb02b0030d0f090f0d0408072101170f2024120201c00f3003061b0602019d31913001900f28080a1a090230df03d10408070c060236eb3c03090705022004020202a5328a480f0504081003090202e933c618103f0a0605379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902019f300206120e0a18040302060202040408030131881c030c0c0420090f2246290c022d2eda6901c53e1d1012071117480808070f0101bd12111f0905060101bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d940080189100500,579)))) else (if page<23 then (if page<21 then (0x2023c03012c5b32ff01cf08090e1108025b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031001032d339b1f051b05082d339b1f09170a1818270f080b0202060202040438030132ef0408301070060232c51b02ce7c10201030080102bd32ee0e01210f090807091a2520052b0f0132ac245b20081949070231f06f1009170a26070133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e05032c015a33c902018308090e11190b024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e0908050259019d31a9357a3f02080709020206020201c0300b030304041803012fe13001c0030c09180f0910085f10090e02309001992801020c10051e02050f1008090e11101711081716010f0919110f050336f018110e010915110800,484) else (if page<22 then (0x39535030404040395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a090507025e04038c0736040f0203100a0132ac245c5f081a070107100a020c3303020202020608040c3303020406020c040c0a010711070903110c1b080250741c1f030e20100f0a27241c0d0301bb06020601c0011f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080301e00b0218041405070333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070131860180041b221a0522080201c0201c0303060601028e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090236d70916091705040107170a0231a76977201005025e04018d01f807112a02040f0503080d0201e32d34c7071148060360019b042216210707024028170505180605080101be1d021c010207070201c02018070302140700368f0101018001012ed41c038a5060050104892fd901c91f0c05070f1a19270b0202eb2fda1b5101fc0254070502eb2fda1b02cd0202523709084f0b011b02d1018903031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c04031010020233c6010b2d339b1f09170a181816110f400c012f8501eb01e01f090306070220010310023e030120010310043c110400,565) else (0x4001883601051c1e060418600b05018040380601051c07014201b60711012906010e0902754b0d280a050108080232f11b03d2123007071308010180403803040180413707040301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080102861e1f090f19100f0a27220b0401a320020532e102c901881e040501c1021d1e040336fc1d030417050336fc010701be1d030912050301bd12110f0f0109070101c0201e030403aa1d030912010504080132f901b221030334e807221807031607000180010131d21603071007080a0802041c02720401600101080102044002012801012401011e0101100101380802013288018302023c0102040415030001872d0187019e2d5b2fce01af490722730c0132ef01020c2120101a12140803410d01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d4010503a10105039637020432fc7d033404045e019101f807050c2c070407061b1c040401c304021804050336d703091820010314080236e33903011310140700,468))) else (if page<25 then (if page<24 then (0x48731a40e11200a0707091907071e1d030417110230fa01a20204183f0a070402bd019d2e31a604020609010603021b300a262009010710150203da2d2eda02ca031c091710120f09091e0e0502ca1f09170a180f0909020c10300d040c1001021c20090107110f09271f11080808120131de744c0f070a10080709014c1b0d0301b45b019c31b50c10030b010907091709010e091009271f11100107190131e120018503023288010431db047c030231df40037a040340107302040501329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020238082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f090810070202bd32f518091719080107180f111f11080809110120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070235901b7e07071a1a07080301804d022f01051c160800,525) else (0x31b2018040271d011907002f851a02d0091b01a506012f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c040230a3038a02022505022eef03902303022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a201004022f8501b301c01709220579080131fb18087104012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f807020512060103020c300701018633ac2b0907150308070307100f0901262029120133cd1051030232a738312804012eef03b3020302f0435d23040131b51c030c0b052504020607111126200b1e1101019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f0602018931d802d91018080a07100f09010f17260a100233d6084f07091906012f85028b43250b370e083f0306080c020f1012060742060330fa5f2020213f0a0718090131d802d91018080b0610190f173008110e0130a303a317086110060104872f88029c0f100818030620070a26410e0232e002ca1f200a180f090905090810380e022d01f730d8302a01102908070908070a26061229120202902c339b0807102908070908070a07081007090f0b071503049d31d9202066041708180900,628)) else (if page<26 then (0x400102082002012f8602b201c10e111f0601348818103060050334ab08701f2a050201ff050d1e12050201a0070a0720050331b2018d0208291d060301cd30c0722d1031100f09012c1a0c0330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f260406070202010201b433ac04180e011020110709100926091709011e130134a2202001801018060102bd2f6f2f8502ca081801b108022f85028b01c0013e11060201e35b32ac403f030e070306010702060907102f0304020817170133ef071f3104025001a807121e20060201872d31bc03a6483818070210010230a402db01c0030335bc03072a040330fe03d2410804035c2d33a9380a01b60106110f180a07070e0232c401e70a08061006010830481f07120f070132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f0303202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e0821040202902a309f02fe031c0520040807090f0a07071107291814025b5a2b2f32d5200601102908072226082210035b595b01f630db04180e0110201107091926201104338c03f301160a05035a015a5a01f62ead02b2180f1019071107091927280117140202be2e32cb437a160602019d5a2eac028b01c03f111008022f8602a3101c018b1d2b0907090101804f260a05130602028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602190700,639) else (0x1bd0a160a18050201c007160a170105070102831e1e031b03031a080033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070130a502d2083f50050201fb0411074805010232cf01f807110e06025a33d77908100741070134af1301870302028e2f32f5306f05025a33864050040233c60e32480818060202bd32fc102a070719090e09170b022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c03015b30fc02f1423e01053b080101f80106121e0502348101042f33d4019a03032001030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040234c2087803030851271f040232f70187161a0402590e2003035832f7018718040302ea33bc1f310718060234b377221628050132be0e0377392706012ef003a33737040232ac01b0103f030202210801329118020333ae0612030333b80e6f20190500,456)))))) else (if page<40 then (if page<33 then (if page<30 then (if page<28 then (0x5b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801018040201c030501403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c0202030102b001c00204018040201e04024331dc020431df40020431bc207d030301c0201c0303200c020e02011b070004b1010101c0201c03040201c03c02010181050136dd0106039e1c02011130060134d4350321040136dd010503920105038f0105038b3c030918050131b2018d0208291d0a17061a0a00,435) else (if page<29 then (0x40838030120010304100202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f0701028b01c718201113060131ce01bd0a4651121107011010020101cf102003150c06012020040301018061021c030638070230c0745b111f090126061a21030c0104ac010201c03f1468040230e203ee11074205020180601f060b310602338f6030072a0502038d0242030436d8023f030418060236d7251d0e1105022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090101e01c03030e050201e01f020501fc0303060830060101f731b7018024040103ac31b8180f300703070709080809501b0f0130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b027105022ef002ca2047080a690702019d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e1b0400,471) else (0x20838030120010302100202040c020208083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d23070201fe0109052211060201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09015b2d5c30fd02ca020c0121140c3007110d24100201fe0105011e1a0a07024001030208020201ff02160626050301061e1d030418070136da221d030913060132ee10317f050c060235ad019d020635ab0201801b20050408080201c01f20050401071108011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f0303202002030132bd6f20044d1f093808025a012c32bb60030c1018080a07130c0a071f09023614020180601f090906290702019d319101804048050401c03f06030810011f080032b201023287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01e01050438060101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101c03f020501fe0105040810060134b1100f0301039023084f20031e07000180010134e801031c0440030103f0010220010304023e030134d66b04073905012008381d0400,515))) else (if page<31 then (0x1c7041c18030e06022eda02ae0c1001021c09170a07110f09272410030180470830050c0602028a3f0201c40b050201f75b30e6101f09170a180f0927170f0a0f0201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f300404338a256002019a1f2002030517030933200f0402a532860408400f09070334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030634a5047720040601c31c2003052d35ad018b0918030c030609030180403f05040401807f020601c03f020634a306087837050602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c03042d5b2d34a30201830830080432df028a447c01061127080433c9020c57382006043801c00106110f060536d806110708180a070335aa08380180040534a30608783705060435ab7e07111017030205090301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d2e30e301a21e3f090107020e0b01019d319101804044040c0c080132d40180180711102f070230cd0199100f300a060301c10e3005050e09070101b532f518091719090e0a16111f1108080f01308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030102043c03012008381f0400,601) else (if page<32 then (0x32e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f401107203909015f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f09013709015b02a53092741c0f100917090107110e0a270a023413010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101b543319742021c3007032d33e960220e0706020180601f0a080629070132d903fe0f030d06030909260a01018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c070130c0743b141d07180a4c090235f760031c06031a070335f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a018008391f0502432fe001dd4f0a271a150a073f050c030180403f0302040602019d319101804045031807012f01cb2ed802b2181f200a07110e0a0e21210f0234eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e050517070135f7630c10061d030a11090132e102c908018841050202bd338c2908071108090707110708290e0230a102bb01802f18050330e60180430419050235af3c473804032d34e347030530060332c402eb7c030632c403a6043d071106045b2d31ba02e6031d2041070809270c0301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030e10200700,686) else (0x2540020120043c0301018008020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502432fdf01b7090f1101170708500b02712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328801050204084f04022f8602ca20291e080a070332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f03032020020231f202b0180711070821100801271f200e010701090e02170181070202b1261903050c03140a030c09080803019d309101c046030770070234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301490810071107200a160901018a01020180010340100202020e0202040c0202080810030113381070040233840847090847190721090002e9019d329118101860200800,400)))) else (if page<36 then (if page<34 then (0x2d34a107111020018f07023c010238080202040425030033a74f0d071031060136da0c09030434e04d0190030536e3010603a40106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060202cd3e050330050401b70a260a0e050231c2027701051c1d1108035c2d31ba01ef5001a8071130080a0301af12020501b70a300707050235aa1237030434c90f053408010605080101c0300807030224070001c03f0307040302ca4302043f03010607018f06010180010102d0182a0678050132fd40080b020c060232b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01018b01c01827180504270414180967060127041418040307071108180a07110e0a660b0131c3302047040232b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020430a402f043030428082f030231e40718050c2d060203b101041028020231f0054a0a040340031518030726070203c42540210400,467) else (if page<35 then (0x2f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e010917060210010230080202020802013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f05027032a0043b0408500414090230100202300e0202380802023801030801f702051a082707030806020301030c21200127060036e1050a180623060136e1010603a20106039e010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e01014008020108040321019b04250700,365) else (0x32900709200402338407090f29050331ac01c03f03021c0f69080132ec3f0604170f0267080130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090134aa0731030407020f19071921070232fc0110180805040808090e0b0332ee0e011007020f080a07080b0c0a0e023288380401050203190c015f0b0133c6225e0301348819210f50050131fa104148040101e15b7131f01008081031070809400d01329010043d093f060101f008020506020703023c060130a402ca0e0a07090807081108080118273810012eac038a10563305015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f02050609020501f80703021c20060132fa310a13070458070235de071109171910070a3a0408190d0132fd4071030232911868030201b433c30c04590502019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa1076030232a302046d13050133b20971030337092051061206012eff01fc03070911210f0a025b0b035719100809071807051910080907071110170a0f0b0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d145109020b0e10080926200b0e090101e430fd02e92019170a0f17300a02018831d9018a01df19070a0f171808093106090f0135de0711201910113a040904018934a91820191008093b0308110c0231fe01c828010e090315160a0a0232e002ca0f1020110808100907071907220708110132cf30100183040233977902026f32aa205906050132d2047c04280500,636))) else (if page<38 then (if page<37 then (0x5c2d33f82b02047807420902018d01f90608090e2307022d33a901f80721050301f807120f040334d231780e0e0c21070235a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f40030208380202019d2f8603bb352a050230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130a402a3604f49050230e203e7070841050230a402a301af301905022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e05035001af1206200a06035b019d31a9382830302e0307070b014330e570503807051b1424120b02400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e70502041607056c0a0133bb010332cf40020330a3038a10030331e037020433ad07092069280600,468) else (0x35b2721d030235d3010334d0010333f6010334b301045d34b1020433d701040377020301b633a54f10040234b3010433cf087e030335aa070903022d35b0020334d8010333fe010331d90187020334dd018202030134a93057040308010335b1010434a901860108040233a102913058040301e334ce090740050102e9203a1f3f050110010308023e030131aa2d2801c80f1908071928010e10033d0f0110010308043c030132ac018047183805012ef003bb0a0d1e32060133ef0106018732cf01f80711050433cf08701008070731080134af020c6407070218080235a307070c0e2f060135a30721012e05012d35b8020301e334de020334860103358c010433d70187020332a013029d0f2103130a47090310010335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee0830040233d41f180303308803ee081020050235aa08091017050233cf0801800f180818070135a301020c082b02130801319c435f0302400102081002015c2d33a90180780a023c080201b632f134480721060333cb04086a061018200f290a00,429)) else (if page<39 then (0x1fe01091820050132be02087d040231d76b3f030232c2132c030232c2142b0c0401338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e3584080187040233a75f40290400,406) else (0x31ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c07808430419060132ed011e09170a180e0a070f090818180f011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f040234a5021b682117060201ff030607040401ff030904110f060202e833f6081018050330e601802f14040811070103db31d260063720050c080101f730e1019f0838110f092e0a0a012f86028a019f08191f29070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607021c028a01c12e1305040180403f03020408070132840f280742050232e15201ff212136103a080235aa080801b0040335ad023c7f04034330b701a2021c050431907f2008190504432fdf58682001170711080a0430b85868170a1e1101073f0a03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a7010901882d34a3027c07080918180107300d00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030101f00e010938050101f00f0918202e0600,516))))) else (if page<47 then (if page<43 then (if page<41 then (0x18934e10a1727111017100901018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050101800103400808030134a220204838050301e45832ef0f2107080a170f18110f0d0402be019d31d00f1019070901260a0e1907180a100201895b01f62eea1d02ca1f201819090e07191e040631120031bb0304080903110c0801900a0131c2310f0189040131f3120e78040133d0381921570501018858338e104011500701339f1d104011050401862d328b2070070711180b03031801020c0901070f09150201f00f03020438060132ac018047183105012d32ab01ff1809170a370f210a025b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050333b301f00e01051c0719300900,569) else (if page<42 then (0x3cb040333040036d703041e040436d70107038c030919040436f8010503ad04020436fa021d030336fc100d030905012d33eb018d02200e3b07080201804f20030501805f10090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a303902b030330a303a3020418181f0302019d018831b0030431fa17101018050233c6221540040110043c03011008020202060202040438030102e9203a1f37050131c201890f30040130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a030202bc019d31e1486705022fa002ba35030205175f080235ba48184f040230a303a322030333c6180a4504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f0303180a1503031030020231f201d429020c0c24070201bb440908101b060234ac35050517481710310900,446) else (0x1c0380601052b06024201b60711111f01111f0902018701a60f08200a07070a090318019f06182307170118090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f070710050302b803152a040501cb38071704043c01071e21070704053f070304090712070201b7182603057a01b71b230a050401b718290601210f07020280080907200a2607035b34b0020933c90f10200a0707180803019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1308031e2005050707090a0e01510b0101b52d31a402a4400a070721010e02410d0101e333d61009170a260a0f083a0b01018733d0050c310707220610102b0c0131f006030f2907392a080133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a100a030302040105020a060a090305040105020a060109560a02071127030205070722470a023e01b70a07070907120e1110180a0d01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf0403330400,552))) else (if page<45 then (if page<44 then (0x1fe01110d0a19060201fe011117081107070135aa1030481e1d0205080131d94e0201fa020518071e021d2b0c0435901b027c0e050435a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e070204010201fe01061b031d0304080130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c0600206348818103069050333d401f807111020060201f8030413020a02041c0902018933a901f807110718070333a90188700709180f1108022d35ab027c07110d1d030301370c0004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f07020a01b63f0306010707053f0302040105020a060a0a0231b601f509060c070960080131b601c03828015f060102b2232005110603070a560a0102e70707070310060302cb3f0a0707030603070903101a070707030d070408102b07110607030e52360b00,553) else (0x5b33cf0f2020292607035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a040401f807070a070702041d090135aa2020483005022d33a901f80721050333d473071110050301ff050d0f0f0502338649781f0a0e12070132f95506570402338c42061f38050271308901a2020c100f07032d33a3019d180b070710010e0a080e300e025b01870233c90185080927080232f301830810200502348201a90f1009080f050401071027191f0f0201fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d060201ff0e0a0c040303db30bf01910e011009080f09010710271905100333ef01021f02011a0702308845045501b0260a14040708070a070902060704062f150334a20f31482105032d33a901ff080404348821780e011906035c2d33a901807818060434a24048030535a3010633ab01072d33a901f807110504019907070a040433ab01ff020633d801857a080910060334a57e07130e050333cd018318090403048731d001021c1112071708070a27080e0301e332cf018078180e0217080234a50185180a160502018d01f801060809121508023485018006731e0c14070233e60810311807111413090235aa1818030333e76007190611060335a307020535a406210f040301ff081a0e080a0601400103083802023e010335aa400a3e1127020808015c31d701f00305060109182030220c035c32c9018606730e031020090236d802041e04035d2d34a02020410f161d0902420180360710020f1a07370a00,601)) else (if page<46 then (0x199071020040233ef071f030301e332cf7a027c07110e110902019d07031e040301ff03110d040334b201800870100f07020f110a0132fe10290807220707110719100c0132a4200180410f0f050c080103f17130cd3c1818103f0909015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a070180090140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b30f0840040334b3171030194906012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030132f102047818050235ad020183030335aa1030030435aa202048040302ca1f203a040402e92019170a0e060335ad018104113105010801030210020201f807050c013006012d35a406080b2f06010107080f09170a0e1809040701090709170a07100f0a27290d0130a502c9050379240124080134a2103069040234ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b072106022d35a4060819050202e920300a0e11060301fb04080910050208105a06200821370800,530) else (0x20e300301082020030101ff0c1014140501329b0e67030202f033105704024040020238080201018002060301040101019d31de7a3f0139060032c63007290710210a4e090131bf0450280a3e060131f501880f084019070938090131f501882848071031070135af7c07030e050201f80703020c050231d9780d030301f807060b30050101cb30d90180302028070513090228380a0607090f070230a502c9206107110729080133a748071f040233ef07031504035a34c9020633ef0106018732cf01f80711070722080130a102b301800838050201f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030435a30106110403339e3111710e050301f80705030401ff03020c040301ff060b0303018831bd1b02ce2c08381808090a0333ab01f8070a0710060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a307080b0e050201ff030e030d050234bb07200a0707091907070a0535a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07110e02200a0131b801800839040201f807050c040335802d0183030501fb04080911050234a24048030401f9020421040318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073011380700,517)))) else (if page<50 then (if page<48 then (0x1895b33d70f090f0811100f110806021406021812012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206014c0311110b01020909090101fe011110031a0607016a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d2506032d33a37e0f09180a0f07290701210d0401fe011110031d06025b30fd02c92071171b070235a4020b1103021b070332cb7e0f091807120729070121031a03031001023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101807c03030301807e020401fc02012120050131ba081870091816070132ca02022013050131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e0370918085106070102bf32f07c010c0233043a090001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c0101081030390400,550) else (if page<49 then (0x110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010102043c030103f001020404380301040c02020808300301019d329b096c040230a103a20266040240400202023e023f040001fe01050408050201fe010c053005015b32c8018e2226280106030d2b0b0135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c11070134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005015b31d902c901880339060138010132df02ce0183030e2b0601404002023c040201018001034002023d040034a2202047010203033509012f33ff0184067203030e080235af7c06030401fc0303060830060101e233cd7c0f0b0525070135ab0f09100807080a07100f11070d0301fc0303011d050201fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc03111304193c0700,520) else (0x1c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e12012ed44202a50f4805023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b08022ed402e70f410704650701030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b07050401fd0f3005020218070201c03f030e04035d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b126190a040426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040207029d071f19071a070330f301f92620040501993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906124e0801019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a07091809031f05020a0f070a110e0901470c01019d2fd502023801c003041f021e020711263a100132a7102831040101ff0302040830060110070220071107120e10290b012ed44302b348282021400800,606))) else (if page<52 then (if page<51 then (0x2e33fb081006591116080234d00105018732cf01ff11070719070130850386202048050234cc0c0c0c040235af7d0c120818060133d40104318a018008380402318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a0710070201990711020e050233cd7c0715040334a77c07070e0c17070101fb0411030301ff05030911050234b3010501e332cf018602772101160801318a0180082f040334cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070135af01891203035d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f0c060102ea0408090d0b0303092110440c022d32ab335301ff0513095710250b0c0134a50678071818060233ef071f030333d10197071104022f8502b3018040040334a506780e040434a70183071a040301ff0503190f050203d930d90180080199050301f90611110e08060134b21001800303104828101807060133ef0711101106410700048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e06022fac02b31020090503020b0109180f03060870400b00,517) else (0x40c020231a937290707090602080870030140200202021e0202041c0202081802021010600301202858030132f93d180657050101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810493f06015b34b60864023e06012d018834a906010907110f0a07101f0d0333b56b01be0601100b02130505051c060906033d120103105f04040202023c030134a30e6f08040202060202040438030135d806185f0937060135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d35aa0302033006012f33ff018a7503010d2b080103d931d95047040235d80677030331cd02830816401a200702021e0202041c0202318a018008170403081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f3039070201b45b31e701e008170602030630100f031e0f0201b630a102db2750050301e4319f0426021c2001d00f091718091f08191002028f33ce090f05041721011e10110c0233cd0c2f410711081f08012d31bc6f01fb04211750131d0a0135ab0f09100807080a07100f11071d0e0201fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f19410800,538)) else (if page<53 then (0x32b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800404030110100202100e0202180103080802022d328402a7080642570703180103080103020602470400018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a463208022001020801020410020160200202700103101002027c01030c0408030133f006021d11050210100202100c020218010308080202180103080103040404030101d127020301e010080403050120020245040007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e70410400,365) else (0x8020e03013680361c0d04012001030804020233e9630c19030c06011b02cc02018c04031b02d10189030331d86b01ff063b072807031b03cc020c04031b03d109200402081802021b02d1019903031b03cc021c0403101002022d339b1f09170a181808052d339b1f200a18021616110f0b021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e40080131a701e00e0a3712060201b5338c290807090f03073f0a0132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07015c34af0a403905023384403703032f338c092807090f0a1509034031060228050135e2202f090721060101f008020506020703021c060134a2030c10091709010e0a1827180d013393014039090f060133964045030201e0180703040612060103020c0701338620403906480600,460))))))) else (if page<81 then (if page<67 then (if page<60 then (if page<57 then (if page<55 then (0x1800101181b02d1018d22050104010202100201602004030101f00c030301701002020c0202030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020331d90801870302019d31d9503f04025b01b333c6030434aa50221d040235d301032d35a8020333f6010331e177020331d9502f10040232f50878030335b250300f040233cf06027e040335aa0104038c010432fd284f0709050235db01032d35b0020333fe010333cf010432f50187020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820060110010308021e030110010308041c030134b177070207051b070130fc02d813483f050234f901032f33d47a030302eb2542200402101002021808020233d1010401e333cf019e030333d413018603035b34ce020433e7671f030335bf010434e801045b34e60204348e010433cf0197020434da3037070110060101f801061111050201f80712060a050220020e490400,370) else (if page<56 then (0x34e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f410116200802601c020210100202700103100c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070132ad1802e5083875060101db150c03031d060301e7090c0309171c070231fa0201de100216270703031107150309081f0c450a012d31cf4001a01c0606181c090202b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c300a025b33c7030c090c0606030c1124400d0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd02300601181b03d1030218038666030230b71b02ea1057050230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e03022d31bb01e01f0603083052024c0b00,555) else (0x20010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101f30d0304020801090c1f0203480d016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e0601380a070201f00e01054102390701020c090a0f024738080101f00e0109184e060003b20102039a010202fd01021c01030c040180030110027e0301200103100878030120010310400202083840030101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010104d0400,387))) else (if page<58 then (0x39801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d0302349901850202349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c022f33c80d0a0707020f080302010a0809010216260b1402329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e70180020432b601910f10090f290f0a27060402540e000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a001020180010320020e0301018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e0201804f0400,429) else (if page<59 then (0x32e102c9107821050134a22068041d050101f807030e1005012ef01b018801a70f31181020180a0201ff030509070958070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722070106022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f302018003010187328101e007090b04413409012f33e60810311f250701038d04030c15050104030c0312050101e134e411540400,402) else (0x2eea03e7051902025d070035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e050131d940103604012eef1a02e120100f09012c090102022003011801012eac03a3102716050135af7c0f0c0a050130ff02c9206107180607011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f070108021e03010804020202021c030108100202020e0202040c10030130a403833037040260200202348101042f33d47a030302d83842030301895a5a32fc1029080722090434c129080709080703070e0a0308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d001045b34ce020433f6010433d47a180701590600,415)))) else (if page<63 then (if page<61 then (0x1f050c03071f0908010e0a18070301c10e0a070908072901180a0201021c091a10020c0102160b0231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702c80e113806035b32d901d710090f08111f090301a001901f090f19100f08031f05010b0f05061f09090e0a180604010d110904040f0a08065b33c7011e090b0c030717010e0c03011e0a0737080a0702501032019e0e020f0306100a0717010f09100202b00e010907090f070502b00e0a070908072908045b31f102bf10090f0821180903011e05020b150a10050a0901270d0134c20103135a26030118039a4d021d050135ab0d12090803111c24090233c701020304060f09080f03020509020c03211c130130e31b6b01e003250830261a0a0130fc02d31868040233950161030201e333ed01035e18060134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be181138050401e333e6090f08090107100f0a170c0232eb0e32030435a90f3149040301ff03020408050233de0968060210060135ca67070108090601045a20030335ca6e0c0204600600018001010404180301080810030103f1172ed902ea1f025e07026020025f040001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b06026020020234cc0103041c0403012002025d0400,552) else (if page<62 then (0x2e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e00127040430070201e01f03060b2d060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080204180908030c0a17080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e028030602b00e1109040430070302b00e1103060b060402b00e1109010a060401e01f0909022d060302b00e011009040b2908035001e0030b1109080f21013f0b010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060302b00e011009020d070401e01f090b042906030f02a10e030905070208220e030c0231e901e0280831050333c928080f0901071001023d0b010401dc041b0304020434043c0b0101e01f060338050301e01f060b040401ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a090201f91f06031a1e010936090101e007180c040501e01f0903082d0f070208090706400208310801011e09080f2106051f03020c121e0109082e0a0101a91f060b33112c070132b101be2317071106021f0302043807030e2809015b33c7180a0202030a04200a0338182203020711070c050711181927600b00,618) else (0x35e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c0402018833d7018003035d34b10c740a0264070031c2019802010386010202ea0180020120027e030102027c03012008020202060202040478030120100202020e0202040c02020808700301043c020208380202103040030120230e07090109050a260a0101b534a5047720050102021c030135ab027b08040202060202040418030102e9019d329118370502280102020e0202040c02020808106104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c050133ef01045b33ed011069600600,348))) else (if page<65 then (if page<64 then (0x40802020206080301040c046d040033d1010301e333cf08018704010180010102bd32fd020301e32b33a408285f0601019d31d93003032e01e033ac28203f0601019d32890f2030050133d70277030233a7010332d451020332fa2b4f10040108020e03010804020202020c030101e333cf0187030233cf050182030232fa2b5703020808020231d602d30828071039070302d12f8502d3080f08402107090235aa0104039407010804011004020202020469040001b733d4018c0301018001012d34a1070701090718110829200c0106021003010c010133d90180020234a90878080905010801020e020803010e010208080202060267030001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01010801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e640700,390) else (0x18934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040101e333ce1079040134af020a0274050131c21f0169040130ff01f001132319013f08013591010335b1010433ce10020334b109400302359301045d34b8202039050135ba60020201e333de401920050101e333c71f200a0e180a080201e3328601cf3406080703060102070609170f0134a9087803025b34ba71030235c101045d31f102be0940050334b7202031040234af020f190719210f080901018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e6d0400,454)) else (if page<66 then (0x2f3583020234ab0102018934a902025b5b33cf030203ac31d90180030101b633cf067a040101e333e60701035e060101895a33de0303015a33d6030431e00820030230fc02ea07011051060131a202a5030418180849080101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090131a202ac1818080a3f07015c2d5a33ca0c040527070307380c0134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050101e333e618080a071f070201e333d610180811100f19090134ff0d124107030e1008013395201110120502349901910718181127070335aa010b31d1070810181108100f0a0f780c0001800101020602770400018001012f3583067508050104020603012d31f502f0040609151b0802040102023e3c02040204070108020275040035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040101f72f8501b301cf1118072608010801010401010273020001e134d50201358d01022d358b0180720400,465) else (0x2d34da120707090f0b080101c020100f040201c0201e0109050119072018040201c020100f040201c02018030301c030020401e01008070305010e012120071a07020186090001800181020031d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da20401705011b01b201bf110f0a100f0a0d7a0b000180010101e133ad0f04085c06011c03c9020232e1038b3e030232e1018a01c00f58081008080102020479040035b00102358701022d35850180780400,494))))) else (if page<74 then (if page<70 then (if page<68 then (0x121709060106060301d70a1a03041a0501040611030408030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f08070830080301910e011908070f0a1f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c00304060e01090712021d0705018d0401cb040d050531dc01af140c070a06055a01f13f090810060401c00f120f0f050302ca1f18080a0710010e0903019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e1221040402290705091308070302cb0f09180f09180f03060a020b0c2f0703041d040101870a0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e02203207012eef039d022604012eef02da4008040201020235040435b9020205300b0423080101c0300807040201c0010538060121040102cb26190908101a07013f05050711050328170a0710010613080101c020180711050102d811090f201806022ef002cb2619091806031c010702d81a0f110807090f0b01860a00,521) else (if page<69 then (0x202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e010060501895a319702bf17050631a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f01990711100f11300802010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020632fb0108018801b60207019f0a3003050289010730a901087901c0020701b12e020807050301f10703042105020804030d090204251c09020a350505070709011709022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c00137030401cf0108019f1802201805045b32af01b707231707070301c0380106110101870700,466) else (0x1b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f3005030702dc0205018d0401cb0424050331d0281703071e060301af121f0304180217030409100f08110504281703070717060302ac22370304080f041d040402d9082003050708090729050609100f110810060402e120070907050302ca20410304100f39030412200703040b1d100106050302ca49020501d70a1a04040302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a090633050330a202d91003150811070a090a03038902081a0403050a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af18191004042207081804050110290807090f070332fa29080a0e10080703200b0507030503070801019f1031030501c020020501af121f030501af18191004041c140c0309040f07030304081005011f0c10030c0b0302d90830070805030c140c100309030505090102b30806015e05023e0201870300,481))) else (if page<72 then (if page<71 then (0x2aa0e3a080403029e18290e011e06021b01a201af080a100f0704081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d9111819050436030c042d01f00e010907030203100e0607090f081105045b32f901c030040501b60a2e020805045b34a10f10200906065b01b3019d31d21e2007020107070b0301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d0604019d31df010907090f08070a100b036001900f09073106056001900f091820030d08030f05230305190f20030401913f0a03050707310307050504060e03042d34c0020807090f19040501e333c709360306010707090f0b0201c31a020502a407110818050501bd0a160a180503019f1038030401af1120030501102908040502ca1f200a07070a0703019f1e2a030501c02007170404251a05050710060401a8202307070709010e0902028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719080502ca1f090b0c0908100804018d01d6030709070307031902b120410404019d2eeb4a029c0f1008180919020c0c026004018c030c09073110040a032d02e3031804040390030e0a030b0a01870800,539) else (0x2fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301c033020401b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e05042101fd020903130220051701060c0201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a070703029d08081512020902010301210c0201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e010905051902b13f03040a07030601090b02060204110404050304030e1f060302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c020020505051008071118070401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a01870c00,477)) else (if page<73 then (0x32f002070509110703130a130b02019f1e23031b010216080101c020020501d7091e030401bd061a0a17010513080101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602029e1e0a0e121e06021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e050302d40e2a07050906032d32fb01c038040402c9070829040432a101df19030401c031020502d9210205073012030501cd01db02060e10019f3b070707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f02051008010612050402b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c9010602bd01061001b038030502cd010601e901061001c0020601a618022804051001db0d0709071201870800,444) else (0x2b8081021090e060201a80705020a020e28080302bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c02055b34af011007020f110804030c0c092004080703070402a5030701c107073b04042d32f901df03050a0e02080712060401f2010701c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070134aa0731030334aa071120040307020f19071906021001e807090f19070910210a0120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e230602080d100f2005030117020807081807035b32e001d03304020f07032d32f901df030501af30020501f0030c0907090f070502ab1802080a0e0208071907031f090101c0300807051d060131d10f0907090f0805020a0a0417072005040607073103020506055b01b3019d2fac02a50e01300703070709190e0102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f01041705032602a4071110170a0705019d2f872d5d01c03f090107100a03019d2f87018a01c0182706072d01b3019d2f8702ca0e29080a0906080602070b1607050507070901180e010c10030503042c1601870900,520)))) else (if page<77 then (if page<75 then (0x308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a010401ab020208291b0703019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060134a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b07012d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060231f3018801b61a0807060408070d0b04110603018801b629020f050336030c045d01c0030b010202050703020303021309140331e801e10f2116020f07024f01b0220e12050301b728080a040302b1070831090e2201870800,537) else (if page<76 then (0x1e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a080609060202b13f030e0703060702182703020c07050418090101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906045b02d02eac2302d005052f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050302c9010601bf1001b0102f050402b401071001b0102807090711080102c9102f030501a201b20e310e050502c42807030d050301c038020418070804290504029c3f030e100706031f1a0303091504030e0901380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a060301bb019609111f020f10010e0a02018d0401bc04120a04100b0901880b00,559) else (0x1c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c0303063807010402a606022e02052e0801030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b24040d0501019f1c41030401c020020501c11f1c0309050201c0201f030401db2103030608060101c020100f040301cf1810080302018c07000201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c03011030020220100202380810030140040c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050140010320040401890400328101d10f1004050403090403050741080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e0100807053c01880700,432))) else (if page<79 then (if page<78 then (0x1b001e0100f040401b001cf0e21040501b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e161e060402ca0711101a011d0704019f1e2a17040401b9019126190306081001090a022d02bf043a04052d02bc07033705051902f302072d02df041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004030c0440030120023e03012001031001030408020202063803012101ff0418051b02030e210a014001021001020420020101c00b10081c050108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e03010206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b2103018d0500,430) else (0x1c0201908040202d92117030302d908180810050301bf1001c0171805041001b01028070907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050102a70c103003020c030d090101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030120010310043c03014001021001020220020101c01f110f051d06010818020101fe01091b040240010320010302040c0301040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c018e0800,470)) else (if page<80 then (0x2dc070920040101f0030c091b050301f30c0907141d060234a6040711090f08111f090140010310021e030140010310041c030101ff090310251b0601319802c927030308040321031806022fd81b4f01fd020903090c20130b0201e130be02e80f020f06027901e702080e0502400103019d31f62a0303100103019d32970908040233c90718180404018901b532fa11090f19070331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100305029107090f04042f8502e3100305071907036c01c0030c042c06050191030b012107080a07100a0201c03f0505080f06020e2908030213090f080140010320020e0301050407200a1a0602030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f30030223060202d9170a1e04021018020230bc02be12030732fa0a0806020f2007032f8502f3270810050201fb04030d040240010320080801910400,453) else (0x2b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040202cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d12903032001031008020202060202040438030104080907140c3007015b34a40c0c041808030609020504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d329007092001910600,417)))))) else (if page<94 then (if page<87 then (if page<84 then (if page<82 then (0x20200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a38060201bd061d031b0503241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e030402d61d02010912010504090102b70318071105030f02ab041404060b032d090201b70c1d180403100f1907030607070202cb2817032104030196080060010108010204400201103002012801012401011e01011001013808020140010304020603013c0102380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc180403113001940700,415) else (if page<83 then (0x1f807051d200502021e020110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a2003022018020202a8021e1d0a0e0308080102bc1d020301e107070119050301e107111038050202bd10080729050201e1030c1504030d28080202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d9210e030302d928020402b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f03020401980700200102080102024002011030020103c010020133b51808030140010320010302040401970400,465) else (0x3c01031c0202030101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070102b20241050902120701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c0301338e180202338e0612030231f302b007071811060220010308010301b53393020402af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060120010201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e231e01990800,382))) else (if page<85 then (0x4200201100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c03211d041b070260019c0328280d0602018101c11d03160503070102b23c020104180602221d030303081107020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101b001bb20030201e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402019b0400,442) else (if page<86 then (0x29273a01c3040810200a090301c11e20030506181803060e0907120608050507100a0121171803024e01fd3f051305025b01f62eea370c641801a80f30090f0c021a02b118270404018b01c31c2011050302b10a3503070502070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02030102cf031d031b0502019d31d404080910080f111001019f0c0001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c06010303220311050202b41c0308092706014020019d0300,435) else (0x40010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090102b81138030301c0012f0107070602010e09181908060301c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f0302040830070133ca0418050103080708210a011c01e00309130603081409021c01e309130603080f051c0a01018b01c31c2003060602018b01c03f06031806014f3c01c30319051b07031d02cd0407010907081809031d02cd040809101711080204111017030e060201d6019107050c270507030703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff0603081001a00700,488)))) else (if page<90 then (if page<88 then (0x1c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e0202380103080802023801030806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e040434a30e01050616180807090201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202c03d020302cd010402c8010402bd010402b838040301a50500,353) else (if page<89 then (0x1ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090502437c01b7092702070f080102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e0201291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f041908020289180705140502328801cb0806012f060301e130be02e8030401cf29110303080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a070707090140010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c2001a80700,458) else (0x1f00c030938050101fc03090731050101ff090304022f060101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a17101010060102e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e06012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c2001a90400,392))) else (if page<92 then (if page<91 then (0x40809100b040811080132ef0f050718040c0d0801030c0903090c140702030c09030414110c080101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad0200,426) else (0x4001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202041c02020818200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb30070904010206080301020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a0b060206080a0f0820060101f00f0504191f060101f00f03061b050201f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c09070c0805030c091305030c1101b00800,447)) else (if page<93 then (0x2b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a050232ab01ff070a07050401ff11010609050301e404180504170a0701083802023e010302a607031502190208080101fe0105011b05030501050c070320070201fe01061c021d060201fe01051c071906022301fe010508110a0316090201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917060302b70711090f08090101b7090003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201b30200,511) else (0x30bf02b102031306071c0201bc0a00338301012f85010201f72eac0390030102024003010401030220020201fc03110b0620060102f520080e040101ff110b061a0606013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b0071103055a31d101f80308019907070a07070220080101f807050c111f01b80700,480))))) else (if page<101 then (if page<97 then (if page<95 then (0x101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c010701f808090e0217060101ff0301180c050201fc0311130414060101ff04081014050201ff0c1c080c050131d101f80708171108070101f50a161a0601c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc03180414050201fc0318090f1106011401eb0a0a0d03110c01bc0900,467) else (if page<96 then (0x2001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e0208030110100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208182001c10400,326) else (0x40818030101ff030910140501101002021c0410030101fc030309150f060120010304020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac0718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020601c90400,341))) else (if page<99 then (if page<98 then (0x60201d703002d33f3020101f806010e13050101f8060111100501040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b004031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c03011c02f10202200802020206020204040801d1040001f00f0302041806016b01e01f0302040801d008000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c0420030110081801cd0400,338) else (0x40c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080201d70400,369)) else (if page<100 then (0x2d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e10202338901022d358b020334b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e1001e10400,302) else (0x1f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d02000288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b33d401f30300,289)))) else (if page<104 then (if page<102 then (0x1c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa029f0200,280) else (if page<103 then (0x1a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca02cb0200,280) else (0x18f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019a01010195010101910101018e038f020001a40101019c01010197010101940101018f038d020001a8010101a4010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e602f10200,282))) else (if page<106 then (if page<105 then (0x6001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b020001980101019403990200,245) else (0x3f01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016403c50200,218)) else (if page<107 then (0x2b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004303ed0200,243) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c30200,131)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6877 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6877, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨3789,0x375424a080838417c0b8054828013e098048821c0f2059,24,0x23265070cf91a7628da6330c6810dc2b925768ae792e925da46348f2925f2e103e3c766915321105bccd699138⟩,
⟨6877,0x37540e106082c015209104381e40c2059,17,0x18ce2c8059048da1ac51ac46b04d5d9ab40c74363835594c5358c6b2cd698edc⟩,
⟨6878,0xd36099c2020e106082c015209e048821c0f206802c810406e030,39,0x9206f58fbf205e4108d6a9ad921442d4060991890f2a2eb83df87a502a66734cb5876f0d0e1a7c34e075a10626ad03181abb298a003c5dc90b62f7e340c6828edc35ba2d5892f9708⟩,
⟨2882,0x125038418209104381e40d0037,52,0x15ee0f1050409dd1ad637a48c48d8c105c35883e2119a35ae4108d64904e204e6b20d629ac135bc497cb840f8f35ba3b3476e0b4216a85314045000f14bc2ee4bdf96f31a0634186828cfc19186ae05ac97c1216c4220be11ac635966b4c5ab0b55⟩,
⟨2256,0x12503841820a804381e40d0037,29,0x7c41f1e6b5c3559ac90c746b1442e9ab4358224384680910298a32304b40a5e16b25f0485b10882f844ec49d8101816842d58bdf8b55⟩,
⟨261,0x3755b21d36e6902400e105f02dc1600a9050027c13008704001e40e206002c01440820370108078038018,20,0x341c6880923956d24de38986b10543020a120831c800f21106b18d659ad335ae6b24d629ac1⟩,
⟨2900,0x1b4ed9088242fc15e08c01fc0fa071030014409204101b8078032005,7,0x1d385930b241f7a35b411f8174⟩,
⟨3789,0xd916b1c33c10107083641920be050027c13a087,4,0x29fe48f4c069893⟩,
⟨261,0x375424a08083f81f80e105f02a4140098048021c0f2071034016006e030,62,0x7ac123c22524be47669a74341c6894d121a202c9249bc89f8d6216a80414b84074713d6397c3b08824104a2024cb519463340676c4ee90ab35ae1e44ce619cb3390671cce699003592305475e9ac516b42c18d608cad173c32e40078bb919185bccd5a9ab816b242d88441ac635966b4c9d893b0⟩,
⟨1937,0xdd566901c20b805802a413009004382000f20680308164082030,6,0xd5a1abb0c741f2c3558819⟩,
⟨492,0x69b04ce24a07f03f013009004001e40e206802c80dc060005,14,0xce4996703d81e5c348069f216418e80f7885d35686aec64613b1⟩,
⟨495,0x1baad90eb1c1fc0fc04001fc0f2071034016409204101b80c002200a,10,0x57b89dd078814e86c6108817724138d6b9ac9⟩,
⟨964,0xf006781e40e807083601a00c906082dc1600a9050027c10e060,3,0x48ec7ac126e⟩,
⟨1943,0x1b4ed90eb235360fe07e03c81c20d8064830416e0b0054828013e08704001e40e206803000e006e030,15,0x2810ce00e261bd22774c0017fe1cbe0f10d3a1a0e34486880b24926f⟩,
⟨495,0xdd4ec8758e10107083040f2071034016409204101b80c0022005,17,0xfbd16a0090082a99cd214427740f7853a01142ee485b17c22f826b5cd648b56⟩,
⟨495,0x1a6d08083841900c104801e40d005902080dc060005,23,0x18e425e86b103de3588a629ab535702d64be090b621105f08d631acb35a64ec49d8101816ac5efcd629ac1⟩,
⟨261,0x9281c20c104381e40d0037,41,0x797104a07bc3e21ad732006b24d629ac103d85c207c787911db80414468101827604ec45a11ab535966ae0d698b5916ac5f04be10cfc1a0c340cb7997bf216c2d54a62800f14bc42205dc8c8c⟩,
⟨492,0x6ea41fc08003c81a00c20580248104032005,7,0x1a64ce590b2195664b0c970178⟩,
⟨495,0x49410007083241820b7058027c122087,3,0x43a489c93e2⟩,
⟨1943,0xda76b234da24a08003841820b7058027c12208703c81a00b0019,33,0x17822f2437a4d4f8fc119620194d078fc5339665e08c80cab325864acc9701ec00f205e06b101ef1918003c7c7908615ca04149f11ad035906b14d609ac6⟩,
⟨2057,0x6b2334419007883841820bf05b82b8150091046821c10006102080e0060028,17,0x1936031c65986f4872613dc4d188c509092e1e30e4a62800f35822440d619ac6⟩,
⟨2256,0x1b7cd6466882000fd07903c41c20c906082dc1600a8048821c10006102080e0060028,21,0x11c4308268f0c68140c2b04503440490ea228c4f64bc913e22e16507489c981d35906b14d608910⟩,
⟨2539,0xdbe6b2334410007f03c81e20e106082dc1600a8048821c10007903401840b004101800a004001f,18,0x3d60caf0ef432b44680d6203d8003c5dc9ad035906b14d60891035ae6b1831d14c5⟩,
⟨2882,0x6df35919a208003fc1fa0f207883841820b705802a012208704001e40d006102c0104060028,27,0x5e086f48fc100ca3f14cbc0cab32566a7c03c817834703588abf08d02f24003c5dc93e235906b14d60891035ae6b1831d14c5⟩,
⟨2900,0x6c842320fc03c81a00b0041,4,0x339632c4c96192e⟩,
⟨2901,0x1bd6d9083f00f206803081600820360180090040014,9,0x57f0f58672082a8c13196242ac5dc9ad0⟩,
⟨2539,0x6ea82000f107083041600a8048821c10007903401840b004101b00c005001f,41,0x72611e0060c77c0e83182c2e305c08b9b339a64ec5aa8d62074005f85aa0b4213d602285dc9ac8359c64004291ad735926b14d608910024c18e8d5a0cdd2110531400788ce35866b18d659ad3⟩,
⟨2882,0x6d3b591a9b068032416e0b0050024410e08003f81e40e407103401840b0041018008003e019,26,0x7130e2c22ac0f1814605ee0eb64a68931855532d43f5065599cc18441e08657877a002402285dc9ac8358a04980079139⟩,
⟨4667,0x1b4ed646a6f34410007f03841920c104882000fc07903881a00c205802080c003e005,27,0x4d106e987261bd23f040c18a0a1f9a30585c60cac17365e481d299cd338064ec65690b201142ee4d681ac8358a18e8a629411⟩,
⟨6291,0xda76b2353610007f83f41c20c906082dc16009104382000f2071034016006c030,26,0xcde8a04339437a475e978220b62ac055491571c4c45388d419f6353e68b0d1e1a3b347068dcabf179227c46b20d629718⟩,
⟨1943,0xdd509282000e106082c015009104381e40d0058,59,0x46183930de9030628287418c16171832b05c08b9b339a6700c9d8b5507402d50c49923b168450446b10177204e27ac3ad0797011429785dc908627c46b208271ace10a46b5cd649ac535822440093063a3568337464610881f1e2b94a62800f2e162338d619ac635966b4c0828968⟩,
⟨2539,0xda76b2353610007e83841a00be05b828013e098048821c10007f03c81c80e2068030816008203a01b00c0040019,27,0x69c0aca9a0e1d60463c13e983c2ada15546f48e26325864886f98e2c3396671c1e30caf002402285dc9ac8358a04980078785⟩,
⟨2539,0x369dac8d4d84001fc0fd070834017c0b805b82c814009f04c024410e08003c81c80e2068030816008203a01b00c0040019,16,0x1c4c55b47160aa813ec416c6560ebd339a670085909eb22a66b40d641ac5⟩,
⟨2882,0x6d3b591a9bcd104001fc0e1064830417c0b7059024410e08003c81c80e2068030816008203a01b00c004001f,26,0xd180acd053017b893185551c4c3f506558e2c18440f183c10caf0ef448ec009008a17726b20d6281260c745314007970b⟩,
⟨2539,0x1b4ed646a6f3a010007f03841920c105f02dc16409104382000f207203881a00c205802080e806c030,22,0x5aa99cd074032bc5aa0cad13d61d685a1008a27c46b40d641ac510a4049831d1ab4298a003cb859411⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨2882,0xd916b1c2000ff07e838417c0bc05d82e016e0a004f824410e036,12,0x2f0a61a0d4f9728341e2aa092311902aea454cb7d977b⟩,
⟨4667,0x369db22d4d85c02c014c0a5033010007103401840b005602200c004000c,11,0x36f46dd07ef082c37e05020df31bd26b20d629acb⟩,
⟨6291,0xd646a6f34411c08003fc1fa0e106683241820bc05b825812208703881840a204c02080d804000c,21,0x1a2c156067dccf90dd325624d10393115607de38987260e2c27c4049831d14c5001e504489c983c⟩,
⟨1736,0xda76c8b5379a212505e42000ff07e83e81c20c906082f81780b705902b815809e048821c0f2071034016004001f,51,0x4ac0364115a2a2e1c2c56694ea340e68c4cfb9aa3315440048030a1413ec624cc1e0e0f247617b803f80720326155402c192c334e66f4cc1993632f8672cce519c8338e29785dc8c8c1f1e4218572810527c46b2c093063a298a003cb859139⟩,
⟨1736,0x6d3b645a9bce809282000ff07e83841920c105f02f01760b705702b012208703c81c40d0058,34,0xa2614542f185e14a1d14ed353e68c0d168abf1f82416c7e690591d7a2e6c364075a16845dec5dc8c8c210c4f88d641ac535682148a628f8f15ca0414b8596fb⟩,
⟨1736,0x6ea8494100070830415009104381e40d0058,76,0x1bae6944d26154626885f4cd168726200237a455f8fc1012e3be05100a0a20b63f345c60cac1d7a2e6cce699c032762d5403903a000b02d5036409eb1ac405dcb7d9027093c24009fd13f8280c33fc68007972e162338d600126358618e8d631ad710a46ad0d659ac9209c3374d6994c50114003c52f1088177232307c7908615ca04142a99ac8358a6b044880968⟩,
⟨1943,0x7c02d8150098048810406c028,5,0x63a35681a3c46688ce⟩,
⟨2539,0x37560fe054026010007903401840b004101b00c0050006,23,0x155431d027d10a46ad0c91890e1f5c3eec7f00ea221661da8c970bae1d7a169060b0fcd17366734d6e0bb9⟩,
⟨2882,0x24a08003fc1fa0f607a03841820b7058024410e036,33,0x142d2a0e4ab4c5217bc2f363e7c7d016fb28ae4adc5538abf15524640cfb1a9f341267a4d521a0234586838d1d9a38346e55f87c78ae527c45e48b859718⟩,
⟨6291,0x23810007f83f41ec0f4070830416e0b1054024410e06102080d8050018,19,0x6a7cbc61a2d02802afcd61977b2df6243847f9ab40c7453140079ab512185e48b859718⟩,
⟨1736,0x494100070830415009104381e40d0058,43,0x6a7cd16978c157e0e94bbd96fb35682424487068d31264fe89fc0b422e3027acb8587972f2442b082d905520b23af45cd99cd32766b7036414c500240228007896814bc42205dc8c8c1f1e42185728105⟩,
⟨938,0x3755a6dce809982000e106082a412208704001e40d006102c0120082030,66,0x1d507dd247630e4716196a334e66f4cc1993632f84f5c8138d263398672cce519c8338e43b48da92fe170267a4d459a4a087a3a0c7d18fa21d626890d109a201c4c57808a312752c92466893b941122ac45748ad0d621aaa02280078bb927c458c489c13ef359c6b18d658852298a6b20c801ad335ae6b24d629ac1⟩,
⟨2013,0xdd504001c20c105b02a412208704001e40d006102c010406c030,31,0x38988ab0066229865e0813992b00f205dc0bc03aa35ae6400d649ac80c746b14d5a1ac115c02b90a62800f15ca4f88b1893ef35866b18d659ad3⟩,
⟨4667,0x1ba90bc83f80e2068030813c082030,7,0x27d871b99bd21646728ce68e2c⟩,
⟨6291,0x1baace884001fc0e106082dc15209104382000f20680308160082030,26,0xce009f6216432b0657923b35ae38b08211ac9202c6b207131ac535822ebcd5d908817726b2cd6990f0233a4f8889c13ef⟩,
⟨5100,0x6eab58fa6ccd104001c20c906082dc15209104382000f20680308160088038,24,0xe4c4d0c2b7167434423a0c9eb914624de4fb09f79ace233646749f101260c7453140079ac832006b4cd6b9ac9⟩,
⟨938,0x3755ac713304001fc0e106082dc15209104382000f20680308160082030,34,0xce009f6216432b0657923b1c58389810f13ec00fe01581d51ad702ee4108d64904e202c6b200078bb935966b4c878119d27c444e09f788520c746ad0c4994c5⟩,
⟨403,0x6ea84cc10007f03841820b7054827812208704001e40d006102c0104060028,37,0x56e07d41ce039309ee0ec64d0c4db166d11f843a80c9807f00f601c88a3114e28221a4002b021e35826b141d501260c741d684291ab4312653140078bb922704fbc8ce93e2⟩,
⟨403,0x375424a080038418209104381e40d0058,35,0x2afc8cc15cf358a4ba410f1a2234584538d1c9a3722ae55f8b8c0aa20326467492f919123361f74a628c8c001e25a052f0f8f210c2b9408293e22c6244e09f786c8⟩,
⟨938,0x69b73a024a080038418209104381e40d0058,43,0x5e30d4f98fe34704f5cac10d62187219580bc07a5074a18e84291ab4298a6ab8045000f14bc3e3c9f1163127de1b20c97196b182c4164bc910ac20aa2e6cce69adc177232308430ae5020a064cd629ac1⟩,
⟨938,0x494100070830416c09104381e40d0058,54,0x6e78dea1ac628284fa0a2320546b4430a0fc235963f707f10ef835b00500d630fbb174e1a3cd621ac315c00ea8d629ab535822b7c57214c5001e29788440f8f2c624fbc364193b33803af482c8fcd2f2442b082a8b9b339a6b705dc8c8c210c2b940828193⟩,
⟨403,0x24a080038418209104381e40d0058,42,0x2aa865c0c7409f43ac192335703eb87dd8fe01d4442cc3b50b4223220ea8856105b1f9a415482c8c160b483af45cd8bae339a64b8d6e019327de1b20a628012001e29785dc8c8c1f1e42185728105⟩,
⟨938,0x3757b2308003c81b00d0064830416e0b0050024410007903901c00b8041,3,0x3324806102a⟩,
⟨938,0x49410007083041600a8048821c0f2068,52,0x116e27640f5026113ec0ea86f511860bec06103ad875803de003c52f13e21db83b2441e8e49175e6ad4486170b0f2e2e9c5dc90862822358c6c7193b32d66700d6e0cdd19184220d659902358c6b0c4871ab40c741aac0c98f8f15ca0414a628968⟩,
⟨1622,0xce885c015007f03c81c40de06d02800e8060028,6,0x4d808b71f76276c509090e⟩,
⟨1736,0x34de1fd07f83841b00c906302f81700b7059024410e036,12,0x319a5f8cb9812fd258c2afcd239a3135406a8ca089139⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨2013,0x6a773481fc08e04001fe0fd07603841760980308104030005,3,0x62a8bbd8140⟩,
⟨938,0x24a08003841820a8048821c0f2068,55,0x3eec7ee0a1017621f7436410b30cac40048018a1413ec5bec46a902c11fe4fe89fc14061a000ea8d689acb338064ecd6c1ac635b8358cd621ac32e166ad466e890e0f2e2430007896814bc42205dc8c8c210c3b707248d8e356818e835581931f1e2b9408294c5⟩,
⟨1736,0x1a6f07083601600a9050024410e048,5,0x11992c906b186b19ac3⟩,
⟨2013,0x37afa9d08003841980c105b82a412208703c81a00cc036,7,0x40a85561acb04c26b1800793ef⟩,
⟨2013,0x1bab08003f81c20d806082a412208704001e40d0061028012008203a01b00c003e018,33,0x9db13ec35283ee91891fc017d84c60bb00e7026a460b076a21666aec5d78bb9211058c4ce019cd35b86ad4d5c119b24be2b8036413ef27c46ad031d14c5⟩,
⟨403,0x12504001c20c1048821c0f2068,47,0x280c6f50e27358c358895a914e1a96455c9288aa20fba1d6c8780758233a46448cd8ae035701b20cb59adc35ba4fbc89c03aa175e6aecd5a063a1b1c3924355883d1db8064c9f114c514bc42205dc8c8c1f1e42185728105⟩,
⟨938,0x6df364210007e83c41ca0dc06803241780b0,2,0xc0e96bd⟩,
⟨268,0xd36e6882000e106082c012008003c81a00c205802080c0040005,40,0xa8e27d881383aa00aa3588d6300e91fb86b2c60b18d01d7a6b24d699792172a3f88ce5991e337a64d8d6e007316a80430655992c325664a4c9704bd197018e8d5994c517724ec0d629ac1⟩,
⟨1282,0x19d108003fc1fa0e106082dc1600a8048021c0f206e034019c0c205802080c0050018,25,0x54713ec3f78281157e2a7212f40a0013f0c7253140079ab512186b18d61890e32766550ce01adc19ba4220b8c1792⟩,
⟨1282,0x8003841820b0054024010e08003c81a00c205802080d8060028,49,0x16bd300a0fd8039100c2054358c25e80450d1405e005e85022f243f087dd90ac1f9a41542d20b9717366408d6599cd327664b8d6c1ac613d66b705d39ac4358633744870baf35680430009000f21102ee448808ca10326ad448614c5⟩,
⟨2013,0x19ffcdd668c1820bf05b80e802200f,4,0x8be1d604df1565⟩,
⟨4504,0x8003d81e40e806d03601a00c906082f81780b7058028010e036,7,0x2a9c8949a2c347868dcac1170b⟩,
⟨3033,0xdd5ed4353b9ffcdd04001c20d806483041780b7058028010e08003f81e40e006803081780b604101b006002200f,31,0x2f643ee8c392330416c5d80fcd1f845af40a010ac1982003cd5a8ef832766734cf09adc201864085d79ab40c7453145dc9088300a40a8d659ac6⟩,
⟨3033,0x3757b50d4ee7ff37410007083601920c105b82c014009004382000f207003401840bc05b02080d803000f,34,0x8a88468341c62d07139a3723305604abe157e2e3042cc5ec9805201840a8b8584bd0c722ebcd5a063a1772422077c1acb320454fc09f9ac6001e6ad4a62847e⟩,
⟨4504,0x67442e014005402000fe07903881bc0da05002080c0050020,5,0x7a517c42f6032b0bb9⟩,
⟨4667,0xdb05e01ea0be05c02dc10e08003c81a0070036,5,0x105b17602afc82c9700⟩,
⟨5100,0x6a773481fc08e04001fa0f407603841780980308104030005,2,0xbc58140⟩,
⟨1282,0x4001c20c105802a012008704001e40d006102080d8060028,56,0x1f763f705080bb127d848ecd4f9a2c347068dcabf1718216646608008a1413ec2f64a9f80ac027e04f8ce699c032d664ecc909ad8358c6b706b18ba735886b0c66e890d121c12f4d5a06390c7436387248ecb0d563b70281000f21102ee4b8588ca10326ad448614c5⟩,
⟨2282,0x19d108003fc1fa0f607283841b80c105e02dc1620a80500274120087038019c06c028,15,0x53a855d9a2e354624209d197892d4c23a8815170b35966b18d61890e⟩,
⟨2282,0x8003841820a8048021c10007903401840b004101b00c0050018,41,0x54713ec23a80a00fc21f7642b082d8fcd20aa2e5c75e8b9b027e6b2cce699c032766b60d6309eb35b86b10d618cdd121c12f4d5a06390c740048007908817722328a629ab5121833e067f8502⟩,
⟨3033,0xd3704001fa0f607883941b80c105f02f016e0b1054021c06c028,9,0xabf34625becd5189092f125a14b53170b⟩,
⟨3033,0xcd104001c20c1054024010e08003c81a00c205802080d8060028,44,0xa8e27d88138bd935866b180748fdc20b66b2c60b18d01d7a6b24d698b951fc4672ccde993635b82d50655992c325664a4c9704bd19706acc0078bb92760232840c9ab512185314d629ac11220340067f8502⟩,
⟨2282,0x24a08003841820a804381e40d0058,49,0x1a312252606cc02980e157e416c1c58d632df63af4022817812106408ce6992e2d0a5a9877c1ac635b81ad85d39ac319ba2438d5a0bd911d4003c8440bb92e16232840c9ab5121853146800502032642187c78ae5020a29784b40c8c⟩,
⟨3033,0x1a6f11283a01b40d8068032417c0b805b82c810e036,6,0x566913e227444a8d239a2e⟩,
⟨5500,0x19d107083601920c105882a013a09004382000f207003401840a004101b00c0050011,44,0x7160b44894809c346222dc55f847020b61eb45d893a317b25bec48408d5300a5a14b53100c20545c2c4650cf81a002ebc77c0ba717726b2cc811ac635862438056192135b83374844000f10326ad448614c5⟩,
⟨6291,0x1bd7ce882a010007e03b81c40de06d02f01700b605602080e006c03001700a004000f,16,0xd8e2f8c37984770f4a27005ec19b9116e67104d80a9b1f763f70487196b⟩,
⟨1282,0x12504001c20c1054021c0f2068,69,0x1a9f34ae4fb05d88e1e300061307138e351f763f3482c8cd4312642cc8cc1001200640180720a1413ec55f023f00ac027e6734ce0196b32766484d6c1ac635b8358c5d39ac43586337448704bd356818e431d0d8e1c923b2c3558ea41d923b704750cff0a042064d5a890c298a003c4b40a5e21102ee46460f8f210c2b940828193⟩,
⟨2282,0x33a0100070830416009004001e40d006102c0104060005,5,0x10c10ba6ad065c94c5⟩,
⟨4504,0x65d842209003401600a00490180080010005,4,0x5aa02a4c8f1978⟩,
⟨5500,0x37adb4ed90e69042010007883841820a904382000f206802c0104030011,9,0x4c81f8232c47e68b9b339464e05dc9631⟩,
⟨263,0xcd265d849421107c026012008003901a00c205802480e0060005,11,0x46601ba0212020e0228d6a1acf2760206464604bd⟩,
⟨6291,0x3645a9b11804001e20e805801840a2011,8,0x2d9437a471305400a846b2cc801ac5⟩,
⟨6585,0x334821d08e04001fa0f207883a01c20c906082c01520a60438104030011,12,0x22466024b6684c824ac58c489f980534846928d4595e0⟩,
⟨6585,0x6f5b753b21cd208742f210007903c41d00e106483041780b0054829810e07903401840b00410180080030011,14,0xa9c95820bec30e406987ac337264d8ce414c5001e2ee4b071631⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨5500,0x1bd6dd509282000e106082c010e07903801a00b0018,49,0x12561d0632c45c099b935166880af0126f1ac4041cabe00b627624ec05d78bb921106b38c801ad73592497c57008ea210c297800788191f1e2b9408284bd0c726ad4d5c1ac3358c6b2cd699018202e6b14d608cb9191853140c98502⟩,
⟨268,0xdd509282000e106082c010e07903801a00b0018,52,0x24a254e4a9f85f60ed2061026407581f82180c7e69055182c2e306578b9b339a64ecabe101720302ee49d893b02c621408d6b9ac9358a6b0457008ea0218206465c90861f1e2b940828a5e001e323025e8639356a6ae0d619ac635966b4ca628193⟩,
⟨263,0x37559d1cbb092813009003c81c40d005802480d8060005,35,0x8b8cbb8d3a33782a6c4fb19c4195832bc75e81071922040c9d80baf177242188441ad735926b14d608cb919186ad4d5c1ac3358c6b2cd69903a0a8e3e3c57284bd⟩,
⟨1539,0x6df3591a9b0fe073833c11c08003f41dc0ec07083241820bc05b82a4120087030810403000f,24,0x1c3e11a094d115131a03e8c7cf18de24b65e2c05b800f24be12f431c9ab535706b0cd6314c52c926b5c9d8047e⟩,
⟨211,0x6f5b6f9ac80e005e42000e1064830416e0b0054824010e08003c81c40d006102c0104060018,43,0x54e4ac105f61872034c3d60603200c400405609f614286478cde9936339467205dc93b12c626b0465c88190a8e696cd5195e024be5924d071a2024de6b5c9d800b6097a18e4d5a9ab835866b1800794c5⟩,
⟨182,0x6f5b6f9af6d6404001e40e1064830416e0b0054824010e08003c81c40d006102c0104060018,29,0xf9b2afc49b877c10b21d062e306578b8101a602d80078bb927626b14d608cb9097a18e4d5a9ab835866b18a62960e2c625924d6b93b0⟩,
⟨182,0x6ea8494100070830416008703c81a00b0018,37,0xcac13ec6734ce000b61ac4041c2a3810c097a18e49d80502359c6400d6b9ac9358a6b0465c94c515c023a80c990861f1e2b940828a5e001e3230d5a9ab835866b18d659ad3⟩,
⟨211,0x6b202000f107403841820b705802a412008704001e40d006102c0124082019,22,0x6f480652d9a65e0936971816a864ac0f6037402f0022800793b127606b0465c94c5356a6ae0d619ac6⟩,
⟨268,0x10e84001fa0f207883a01c20c905802a414c087,12,0x22466024c6d16cd24ac44fcd211a4a2db06a2caf01805⟩,
⟨211,0x375410007083041600a9048021c10007903801a00c205802080d8060019,40,0x24b43be07418b8c170267345aa83a016a80430d10180524de35880699017203002285dc93b0359c6400d6b9ac9358a6b0465c925f15c023a840c9ab535706b0cd631acb35a65314093000f⟩,
⟨492,0xda76c875edac8d4d88243f81c808003f41d00e106482f013008804381e40e206102c0144088014,12,0xb1a3f347418fc1224a5e086f48e261c9837cc7161ac5⟩,
⟨1539,0x37adb4ed7b6b204942300db05e42000e106082dc10e07903881a00b0019,70,0x3c10c2a216409f482d8c3915603ac45670acd213a637892d970031545e2c8008a1403d80fd8bc9007f00e42d542f704bd008a0e802aa80bd325866f4c9b192233b6672cce519c8338e00480450a5e17724ec4b189ac124be2064d5a9ab83586049889f96491ac405dc7c7908615ca04140079ac619723230a6285022760064cd251aa3⟩,
⟨1539,0x6f5b75424a08003841820b004381e40d0058,49,0xf9b24a855f8bc90ef821643a0c6588b8c195e2e043018bb927626b38b0716312bc0497cb249ad735924ec0979113f15c06b0c4750d6202ee034c52f00b61f1e42185728105001e6b18d65850232006b4cd629ac119723230a628193⟩,
⟨182,0x375424a08003841820b004381e40d0058,45,0xde91ce228287418ca519582e04ce699c00c066928af01649227e35880bb903a01a602d892f8ae035866b18d6b990035966b38d649ad317724ec02811ac5358232e4a6288ea032642187c78ae5020a29780078c8c⟩,
⟨211,0x33a211c08003f41c20bc05c02d81600a904c021c0e0064030810406c018,7,0x18507ef0fe2358c3eecd618ae0⟩,
⟨1539,0xdebe6932ec09804801a00c20580248104060005,9,0x2d501520dd0109008a324264b8cbd8819⟩,
⟨1248,0xdebea702000fd07b03841820b705802a412008704001c80e0068030816008203c01c00d8060018,36,0xbec1380a9c96b625cc68e808615cf2dfe688cd100aa425da578089f8d4b1ac4180c61c84bd0f4a18e440c9ab535706b0c0078ae5276058c4d608cb9298a65acbc9125f⟩,
⟨211,0x6f5c2000fd07083041600a9048021c10007903801a00c205802080d8060018,30,0x9390f9d31a22e40d6c0fe2203641048150fbc32046b2cd6304e001a65314b188baf11d4003c844193b182c3f345cd8bb920b63af4ce69792⟩,
⟨1248,0xce882d813009004001dc0e206403080d8060018,12,0xa8e2870d6584bd1fb86b1831c8fbb35866ad45700adf⟩,
⟨1556,0x1bd7d4e04001fa0e105e02c01520a604c024010007903881a00c205802080c0030005,28,0x2c865780d4f1aa32f1664008008cb2142827d86b100b70a8e180c25e8639356a6ae0d619ac5358232e4c9d99c020b22e6cce68bb9⟩,
⟨211,0x1bab08003841820b0054824010e08003c81a00c205802080d8060018,42,0x9748aa7344a68c4d5197822b9237a8b8c18d135b028288598fe220822e5c5c78fbc32046b2cd63061424be138006994c52c622ebc475000f211067007e6905b1d7a5e48856105517366734d6e0bb9⟩,
⟨1556,0x34de0e105c02c015208704001e40e00680320184090038,5,0xfde358c2de47dd9ac3⟩,
⟨1556,0xd36e7441ec0e105f02e01600a904b022010e08003c81c00d00640308120070036,10,0xd119a2f25da2b4092f8ae00c28352c5d79088⟩,
⟨2960,0xd3782000f20710340184082019,4,0xd142e9c8440bb9⟩,
⟨182,0x24a08003841820b004381e40d0058,64,0x358c0e7c1c198fe092e688cbc61582346268bcd501a3915a00fd8561925f356a2b80d5c0b900c2830e4039038b0bdc12f43d2804502f0155405e865c01a65e48856105b1f9a415482c8c160b483af45cd99cd32d664ecc971adc016c23a8045000f14bc2ee47c7908615ca0414b18850219723230a628193⟩,
⟨211,0xdeb6d3b5edac8d63e7472ec17907083241820b8058824010e08003c81c40d006102080d8060028,28,0x1352069803d88bc1d0600c806e04e6323c29fc06b19cc3394671c0078bb927606b005fb891210326ad4d5c1ac3358c53142a384bd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨214,0x1b4ed9085e01d00be05c02dc1640a9044021c1000790340160070036,9,0x1a23345e446c55f8fc120b63f3475e8b9b⟩,
⟨263,0x375424a080038418208703c81a00b0018,43,0x34cce680d62c9244fc6b101070c725becd5a891215c06ae0d619ac635ae6b2cd67102735926b4c007896814bc2ee47c7908615ca04149d81631358a6b0465c81931a003230b0f80b60a046ad031d14c5⟩,
⟨1556,0x37ae0c105882a413009004382000f207003401840b004101b00c0050018,30,0x6b16fb227e24485700d4b1ac46b0c3019ac60c726b2cd5a9026205423b000793b02c626b14d608cb91a00587c5d79ab40c742ee484419cd⟩,
⟨2282,0x69b82e011c08003f41ec0f407083041700b7058824010e08003881a00c204101b00c0050018,20,0x20025e2c50a1a9f016e151cd1684bd157e18e4b7d9ab512246ae00078d0019fe6ad031d14c5⟩,
⟨263,0x24a080038418208703c81a00b0018,49,0x1a4a1ca658a84fb0fc235965920c07113f1fb83be0d6c1ac61ac627d07dd8ba735886b0c47504e00c2842b082d8fcd20aa416475e8b9b339a6700c9d9adc020e6ad031d14c512d029785dc8c8c1f1e42185728105032658c428100b6⟩,
⟨1248,0xda7668813009004001e40e20680308160082030,11,0x32b04fb19cb337a151cc96192b097a32e0d5993b0⟩,
⟨211,0x6eab4dc10007083041620a9048021c10007903401840b004101b00c0050019,62,0xbc590012bb2285097501ec3490688cd4f9a2f345a0fd8566807f00e42d542f7004507401554c9619bd326c034cce599ca3390673406b16fb24be24485701ab409c0592489f8d62358c05dcd6b9acb359c409cd649ad301142ee49d81631358a6b0465c94c51a0033fcb0f8126001e1970d5a9ab8⟩,
⟨182,0x12504001c20c104381e40d0058,64,0x13a422f085984082ef64004bc6178b353e68b456796fb24be1e941fb091215c042b082d9059182c01c82f704bd35681ad475e8b9b008a0e802aa80bd19706734cb5993b325c6b700699ab535706b0035b065c024c041cb0f8cff016c5314045000f12d029788440bb919183e3c8430ae5020a064cb188502⟩,
⟨211,0x1a6f07082e01600a904382000f20700340184090038,5,0x1acb20546b185bc9ac3⟩,
⟨214,0xdd584001e20e807083241600a9053021c10007903401700b2041,15,0x40046030c131dae5b608560bb1300a49585dc8edc33b46b70d4595e0⟩,
⟨263,0x1babd6469b72ec10007403841600a9053024010e08003c81c00d006102e0164082030,32,0xfe107802a9800013a44a46f48ef81ce23b08d671901205440b806b1a4a2bc044fc6b11ac6001e3b7041e8ea41d163638d629ac132426620d6e04bd⟩,
⟨492,0x6a7737410007b03c41d00e706082f016e0b00548280130090044021c03000f,7,0x389c92e8468344a4420976925f⟩,
⟨211,0x10007083041600a9048021c10007903801a00c205c02c810406c030,58,0xb668dea3516027456602d522740e2c0f6105b17603f34c658fc2099042b066090b31ac44944d6c00d62a7e4104815013f027c32f8c811acb020e02b025e863924be6ad45701ab801a6352c0078e491b1c2ebc5dc9088324264ecce69adc0f9658c441e9abb356818e835594c5⟩,
⟨214,0x1a6f07083601700b0054821c10007903881bc0d00610280120070030,18,0x5018e271bd4600089091292006583cc811648227e3be0d6c1ac61ac62e9cd621ac3⟩,
⟨263,0x33481fc08e04001fa0f407603841780980208060022005,2,0xbc580b7⟩,
⟨492,0xdd5ec8b34810007483841920b805802a414c09804001e40e206f03401400900410180060022005,28,0x1f583f705080bb1020e5748aec95a9353c6894b218d6032002ebc5dc9088358a6b04d5d9ab40c7464ec8008a1433806b70b201641⟩,
⟨1248,0x1fd079830416e0b0054822010e036,12,0x2ccc5c3cb54110a157e6894d189a9e354658c4c7e96ff⟩,
⟨1556,0x19a40fe04702000fd07d03b01c20980208060022005,2,0xc5500b7⟩,
⟨492,0x6eaf34810007483841920c105b82c015208704001e40e206f034014009004101b00c0030011,24,0x1f663f705080bb10c281380c7f164603d8003cb188baf356818e8a628bb9211064ec8008a1433806b7092f913f⟩,
⟨1248,0x19a40fe04702000fd07603a01c20d806483041520a60438104030011,5,0x10724b65e48a62800f⟩,
⟨1556,0xdd5e9bb3a20fc04001e40e206d03401840b805902080c005c020,11,0x2f8c4c60cc813663b5c3d690ac17622ee4ced1adc⟩,
⟨1718,0x6eaf6a1a9dd3767442000fd070830416e0b005002000e206d0308104070030017008003e005,17,0x1a9f34705e08abf0fc21bd41da84d801ea135226303ad996b35b85e48d659ac6⟩,
⟨2937,0x3757a9d070837c13e07903881a00a0030,4,0x1c4e282cab69575⟩,
⟨318,0x1babd4ee9b82000fd07083041700b7058023810e08003c81c40d006102c810406002e,31,0x68389b78b79346e56088f295650eb01ad8d6c1041027c6408d63000f107a2ebcd5a063a0d5653145dc908832762850ce01adc1c926ad4d5c1792⟩,
⟨211,0x8003841820b0054824010e08003c81a00c205c02c810406c030,38,0xd5184e02bc007b06b1013e0c2811f807200ac097a18e492f9ab515c06ae006b100113ec285006999c032766484d6e07cb001e2ee4b188edc107a39246c71abb356818e835594c5⟩,
⟨214,0x6f5c0d804101800b4022005,4,0x81002704d481ab⟩,
⟨318,0xd6466eb3460f207403841b40d806482dc14c08804380bc02200f,15,0xa48894929830004794713075808c4117c009000f35826aecd5a047e⟩,
⟨492,0x1b4ed90ebdb591a9b0fe83a01c20d806482dc15208703681580a802d,10,0x6f489ad1ce23f04d23962a35406a8cd62913f⟩,
⟨492,0x8003841820b1054824010e07903901c00c205902080d8060028,55,0x44a047217fe1f8237a44d881e9215813800f6100101ac22f009f125f227e2b80d6000ac1ac46b0c25e8ef8358c18e4c9d99211d846b2cd671901356a6b70813102a205c352c4761018001e4ec076e083d1d483a2c7248d8e358a6b04d5d9ab40c741aaca62961f⟩,
⟨1718,0x3591a42cdd668c1e40e807083681b00c906082dc1620a6044021c10007103601a00a004101800a0040011,13,0x404013826a40d588bc027c02b0c8f99be337628500079ab4⟩,
⟨1995,0xda76c875edac8d4d87f41c20d806482dc15208703881b40ac054,11,0x37a47018e711f82691cb151aa035466b1489f9649⟩,
⟨2937,0xda76c875919d107403841b40d805b822010e07d03881b4090028,11,0x44a0bff08e41bd23f047028fca35823588d631abb⟩,
⟨1254,0x37adb4ed6466903f810007603841b00c906082c41520a6048021c10007c03881a00a004101800a0040018,13,0x4e0327042ac27313b12c626ad031d04bd0c725314b2493b0⟩,
⟨1254,0xdd5690b374100070830416e0b1054824010e08003c81c40d006102c8104060028,47,0x44a4b1517fe1f8237a44d801ea11780390ce0192109cc2de43e590010d6c592489f8d621df06b18d6b99001d846b2cd671ac935a6003c9d80edc107a3a907458e491b1c6b14d609abb356818e892f84bd0c726ad435594c5⟩,
⟨1718,0x5e02000fd07903b01d20dc06482f81780b805b82a410e08003c81a0070036,6,0x91d978b34626a78b229643⟩,
⟨3217,0x1a6e0b804702000fd07983841820b8058824010e08003881a00c204101b00c0050018,7,0x23a8c7e98fc15c06ad031d14c5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨1718,0x3757a6e08003f41c20d806483041620a9048022010e08003c81c40d0064030814009804101b00c0050018,46,0x6e19acb2606282c7e117f72e60691cc621a8c2c5423a8d501a9e3546496c27006b635826aec6800cff24be2b80ce69001142802dc00784bd0c726ad4d5c1ad820823244ce0193b35b858c45d79ab40c7453145dc9088⟩,
⟨1254,0x1a6e08003841820a9048021c10007903401840b805902080d8060028,61,0x179a35486130bbd9a9e1c4e42ccbc10e3514243f087de1acb1bd46b186b106b635b04104648838b05a226c004e01ea0c2822f080300e413ec2850ce0193b32426b7027304bd0c726ad44890ae035706b0000796311db820f47248d8e3576340067f81ec01a62ebcd5a063a0d5653145dc9088⟩,
⟨1556,0x6d4353a0d806482e0152071036810405a005,14,0xc6f162f21583f086f509b3136007a8b241adc35a66b2cd631001⟩,
⟨1718,0xcff85c02200b6057026012008003881a00a00360180080030005,6,0x25e863901c86ad44dc8adf⟩,
⟨2282,0x69bc3fa0e106c032416e0a904381e40e2068,18,0x13091271fc4691cc62162a35406a78d51800f227e6408b241adc35a66b2cd631ac3⟩,
⟨2489,0x1a6f07e02000f20710340140070030,10,0x7dd8fdc14202ec4d698a1d35966b18d619ac4⟩,
⟨182,0x9282000e1060821c0f2068,59,0x37a85e688d630786ad4bc593ec24b626e4475125f0d6c268030a100114286700c9d992135b82874d69964835966b60d630d6335886b0c27301ec2c0c582067f80d3175e6ad031d0d8e1c921aac41e8ec91db802d8b18850203265314007896814bc42205dc8c8c1f1e42185728105⟩,
⟨211,0x34dc0fe07e02a013008003c81a00c204101b00c0050005,22,0x65799cd35ae2d54d6483a013d632b45aa1ad00d560498d64063a358a2148d5a1ac1121c2440009008a⟩,
⟨403,0x1ba907f03f010007903401840b0041018008003e019,8,0xed2305835a8b9b0f581de86568bb9⟩,
⟨403,0x674023010107f03f01c20be05802a414009804382000f20680308160082030,20,0x2332592810f1ac535906b54d6801930eb43e682f70555024c32e031d08523568003c5dc8fa4⟩,
⟨1254,0xd6383c00fe07903801a00b0041,6,0xce68caf35b840988139ac8⟩,
⟨1282,0xdd4ed3b539a6d07e03841b00b0054828012208703f81e40e20680308160082030,12,0x143035c8cde90ab1ac46728ce6919a195e6b20d629ac1⟩,
⟨1718,0x6eac1f808003c81a00b0038,5,0xb9b20aa67348561adc⟩,
⟨403,0x24a08083f81f80f007082f81520a004c021c10007903401840b0030,43,0x26cc603098c1c982f884e90a1820aa304c3d619bd33aa42ac40c99ca339067342810caf35ae6b2435b04e6195a4108d641ac535822ebcd5d8193358c6b2c4fb8b9e21105bcc7d21ab535702eac5dc8c8c⟩,
⟨1282,0x6eab3480e106082e01600a904382000f20680308164082030,3,0x1e44d6e94c5⟩,
⟨182,0x4940e1060821c0f2068,35,0x332061b0ed733b41eb48560bb121666b70281083d1d92064c0699ab535702eacbe097c219f8341868196f32f7e02d88430f8f15ca04145dc94c51918003c4b40a5e⟩,
⟨211,0xdd56b234da0fd070830416009103c01c00d006102c0104032005,17,0x197800ca64ac03c81781bd23588a07106127c46b18813902220fa6b20d629ac1⟩,
⟨261,0x65d842209003401840b00490180080010005,3,0x466029c84bd⟩,
⟨403,0x1baad6469b73440fd070830416007803801a00c205802080c0040005,24,0x5aa02742a00de92d7e60486b10105323c01ccc9584bd1970034c8111027358c6acc31d14c520fa6b20d629ac1⟩,
⟨518,0x1baa08003f41c20c105802a010e08003c01a00c205802080dc060028,41,0x9c11701e4016a80e432d26478cde854700e664b0c9584bd19704f70ba89078302423c8103103a0326003c4291ab30c746ad04871ac3358c23b4a62990035a65d7cc85107d35906b14d608910⟩,
⟨1282,0x375424a08003f41e20e106082a010e08003401840b0037,44,0x27461c9883a00af1ac41e140829936325e2fdc05d0073325664a4c940909097a32e0b4296a6280c2bc04291ab3024c18e8d5a090e35866b1847694c5001e41f4d641ac53582244067c0206016c29784b40c8c⟩,
⟨1937,0x36f9b2111087f03c01c808003f41e80f207403841b00c905e0280122087,10,0xbeb18d030c64a6894c92c6252c564c89c9411⟩,
⟨518,0x1baa12504001fa0e106082a010e08003401840b0037,54,0x4e08b80f200b540721969323c66f42a38073325864ac25e8cb80f226920d4a9a93354069c8ba8907420f0604881388f20a0433e0103190a2ebe6400d64907d35a632300078a5e35906b14d60891010a46acc31d1ab4121c6b0cd6308ed016c25a0a629792⟩,
⟨1282,0x92823810007e83c41c20c105802a014009f04b024410e078030812005000c,33,0x7912ec8100883b88f135906ad0429090e35865314bc91a0e33e46a7ccf99a22348e69cccfa907c320041f883a19f4229c454c6b11ac611da6b14d608910⟩,
⟨1282,0x6eac49410007e83841b80c105802a013e096048821c100068030812006e00c,52,0x301a3874aca8de9253055b45050e2613b6283880a0502117026a43d28b06216641f89b81a7320e86958d0719f533e867c88a71ac8358a6b04c9d99c004042bc0007879032d66b706460a5e10a42438d6194c522a650446b10910358c23b405b0968⟩,
⟨2282,0x6b1c2000fd07c83841b80c906082f81760a004f825811c078,6,0xa8913643540684083a190a⟩,
⟨2539,0xd916b1c2000fd07803841b80d9064830417c0bb056028013e096048822010e061,18,0xb3c935b254662a8bdd94f4353c69f0cf91a0f2ef24934a85936f301a3e8c8a99411⟩,
⟨2901,0x4001c20de06e03601a00be050027c12c08e,4,0x34e06838aca936f⟩,
⟨518,0x12504001fa0e106082a010e08003401840b0037,50,0x7130a0e2ada55d45aa89eb202841f847513f8280c24006800502282217b803911531ac4155402c07d70408055446883a5040464b8d6e0206011429785780c8c35906b14d60891010a4049831d1ab4121c6b0cd6308ed016c25a0a62800f⟩,
⟨1282,0x1baad6469b73a010007e03e41c20c806082c015009104382000d006102c010406e030,41,0x1a13227a43b8b65156d0eb430e46f48e260ed01ea40328066182665a4cbc10ab325864acc9718ec00f205e09330d62001e2bc0d631ad03590214831d1ab4298a6400d699ad735926b14d6093e2⟩,
⟨2987,0x6ea73a00fc04f02600c205802080dc060005,10,0x3d4996921561dbcc96192e0eb408105780852⟩,
⟨1282,0xdd56b234db9d008003f01c20c105802a012208704001e00d006102c010406e030,14,0x8a7105e22a61408aaf8bab35a0003ca62975f20fa6b20d629ac1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1282,0x6eab591a6dce804001f80e106082c015008704001e00d006102c010406e030,43,0x53fcba494e90e1e55d4c091078187242c86b107a90f32035412e810532d264d88558073325864acc94992e097a32e02810af0358c2148d59863a35681e14aaf8bab35a0003ca62975f20fa6b20d629ac1⟩,
⟨3217,0x3a01c20d8067832417c0a004f8258122087,6,0xd099a4a26de4714ab69153⟩,
⟨3613,0x1b4ed9083f010007f03e81c40d005002080dc060020,5,0x7af14302c185781ad0⟩,
⟨3217,0x6f5b69dac8d4d84001f80f907903a01c20c906082f81780bb04f825812208704001c40d006102080dc060020,19,0x5c00a3397352e86684c9b810b21c3a38b07130c912abe5d7c8a9981221566b40d641ac5⟩,
⟨3217,0x1bd6da76b235379a20c804001f80f907903a01c20c906082f81780bb04f824410e08003881a00c205802080dc060020,26,0x3930a2107e266f4c9b192b325215542f70c9121562bc0d681ac8358a049831d14c5001e5d7c21e92a322725044aaf9153⟩,
⟨1282,0x1baa12504001c20c1054024410e08003401840b0037,57,0x3e6028a1ce03930a2102b46700c9d992e192210f4951913920bc504483c102711e41278a03090022a6154cd600852024c18e8d5a07852abe2eacd68000f298a4138c801ad32ebe41f4d641ad735926b14d608d0019fe1408103090e35866b18476891012d002d852f0c8c⟩,
⟨2593,0x1a6e07e02a013009004001840b004101b80c0050005,31,0x27013408b8139c1e403d49969323c64548558073325864acc94192e097a32e00090af010a46acc31d1ab40f0a2eacd681ac8358a6b04488090e⟩,
⟨518,0x9282000e106082a010e08003401840b0037,48,0x33ea4ac0d088de926e007a42f70d62117015543eb8155139c2bd0393192e0f3e1eb41cf10ac35b814088a98a212abe2eac10301260c742148d5a1ad0121c6b20d619ac5358c6b044768910298a0228007896814bc02d85780c8c⟩,
⟨1282,0xd9003841700b005482601220870308160082037,10,0x8c9941124ea081410f1ac1358a6410d64000f⟩,
⟨2987,0x3757b4ed90eb2353610007e83a41c20dc06c830415209f04b024410e08003881a00c2030,19,0x3878bfa18df1c4c633c507178726e06a7cd2b1a0e33e667c88c98fa31f3c5e489f79153⟩,
⟨3217,0x6eaf537a6ccd109282000e106c030417e0a904f824410e08003881a0074038,25,0xa0a13b637a44e2918617a842cc4f715622ace55a061c94c519182978b189acb20fc58dc05b13e227de65acce01adc⟩,
⟨3613,0x100070830417c0bc05c02c013e0960488238110061,9,0xfa0256e4dbccfb1a0e347668dcac113e2⟩,
⟨2987,0x674049410007e83841900c1048821c100068030816006e020,46,0x887919317563e786488e1d0bdc3588815855502aa04988a99192074a18e81021ab401142bc0d631acb2f2444e0d67992e32006b5c83e1ac5043c003c83f079014bc65acd6e107d0a044fbcb188c8c298a02d8b1b8206⟩,
⟨1537,0x1a9b08003e01e20e105c02c01520a004c024410e08003c01a00c2058024810406e020,18,0x3b787580c024648d5c1ac3358c6b2cc801ac520fc18e80bc192e35b841f4281000f⟩,
⟨1537,0x49410007e83841900c1048821c100068030816006e020,52,0xe7017d83d29189132e49802088fd41f6837a469c89f6015207c81170d72205618040bc0d6235762eac52f0af0356a6ae0d619ac635965e489f11acf325c65accbd99c035b841f428113ef2c626b5c83e1ac5043c5314646000f20fc02d8b1b8206⟩,
⟨1537,0x24a08003f41c20c8060824410e08003401840b0037,47,0x49807ea11891a7237a44fb01f22056464811687581ac418e8d5d883b0cb81d8040e08520c026b5cc80107c358a08780078a5e356a6ae0d619ac6359641f8bc91acf32f66700d6e107d0a044fbcb188c8c298a02d8b1b8206⟩,
⟨2107,0x1bd7ce804001fa0e106483041520910438160082037,20,0x2f186a7cc7f18fc33e645348c99153074a18e81021ab4298a0228007979227c44fbcc971411⟩,
⟨1537,0x12504001fa0e1060824410e08003401840b0037,50,0xbba0a0e164240acd24810c1c4c6024d121a21344045189eb915622a645688da11b3221e641c6aa9ac120cc41ecd5d883b282236d4300992e35b841f4d67850227de44e09f114c5191829787d4163135866b18d65907e2c6e081805b1792⟩,
⟨1539,0x6f5f34809804801a00c20580248104060005,4,0xc72180c0bc192e⟩,
⟨2987,0x1a9bce8889044210007e83841920c105802a412008003c01a00c204101b80c0030005,52,0x2d325b60c02901401c815006f4953a2b8e59a0a9c09dc0bec263039c09a90f4a02dc61c84bd2b0418e43038af02f246484c9d99c00f2065acd6e107d10326ad4d5c1ac3358c6b2ca62964935ae41f09d8160e32006b1483f16372c626824d4f9a88⟩,
⟨1649,0x8003f41c20c105802a412008704001e00d006102c010406e030,68,0x2a3e608c9b2953a1c34456494c156d30001c9471307382b8e28383d295602ad030e481595820ce2557c3ac04bd0b9c17b805e8555024c2eacd2b1a4b341c6888d109a2024ee583857816312f242064d67993b32d66400d6b907c358a6b04d5a0cb8325c35883019adc20fa4ec0d5a9ab83586003c65c94c5358c6b2c83f1637⟩,
⟨310,0x668c2000f807803841820b104802000f0071034018408203701800a0030005,29,0x1362aea1e484d49006200222f04fb0a1401c804dc2a384bd0c726b0040c9ab535706b0cd631acb20fc5314c9099c035b841f49d81ab4⟩,
⟨2987,0x1b22d6384001fa0e106e03641920be05e02ec14009f04b023810e061,11,0x5c00bc614ed353c683cbbc924d2a164dbcc068fa3⟩,
⟨3217,0x6eaf591a9b070837c13e08003881a00c2030,4,0x1c4c2838ab69575⟩,
⟨4099,0xda76c87591a9b0b803841a20c904001c40d0030,5,0xa041c4c37a4c0017fe⟩,
⟨2987,0x3645ac708003f41c20de06e03401920be05e02ec14009f04b023810e061,2,0x5aa8bab⟩,
⟨1537,0x9282000fd070830410e08003401840b0037,64,0x82638d44eb89f61c5838988ac8bab200632441fb0758097a01c82e705ee017a01142aa8126026c40ac48916062c10587c6800cf80ce235883019ab435ae32e0826907c338064ecc971ac535b86b0483e9acf197220649d806012f245314007896814bc2bc06461ab535706b0cd631acb20fc58dc10300b6⟩,
⟨501,0x36f9b4dcd185c02900f807903841900b805802a412208703e81e00d006102c010406001e,18,0x69c89f61f6808b86b901f5205635888c91abb0eb06ad00079ab835866b18d65907e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨501,0x8003f01c20c806082a412208703c01a00c205802080dc06001e,38,0x70e915307f2081461c80720bdc35883d680450aaa055432e01260c7407d4c80107c358a08780078af0358c6b2c83f1138359e42b0c97197b33806b7083e850227de58c4a629637⟩,
⟨558,0x6c8b3460e105c02c01520a0048821c09001e,9,0xd5522a66aec3ac1ab435706b0cd631acb⟩,
⟨501,0x4001f80e106082a412208704001e00d006102c010406e030,48,0x1f465e6c8c399f6348e68fcd5218fe31fa6370c3b9a3b347268dc9eb958207f230e439300720f3e1eb41cf00450cb8049831d022e282236d40fa8768182665acc9710ac35b841f428113ef27c45314045000f15e058c483f1637⟩,
⟨1649,0x6df3643a6ece889282000ff07c03c81bc0c906082f816c0b0054828013e087,18,0xb8111e62a2c5460a8a91d7247a6a90d461a02341c5a78d10158224ee5838b189ad7⟩,
⟨310,0x494100070830410e08003401840b0037,51,0x1c8022840c026c40acb0f8671035655d4aaf89970eb06ad06b10cb8320041f0301992e358a1dbc61c90ac35b86b043cf87ad20fa6b3c65c8819276007d43009ab535706b0cd631acb20fc58dc1030b721f505314007896814bc02d85780c8c⟩,
⟨501,0x6b1f3a026708c04001fa0e106082c012208702c0124082037,29,0x176c2f0a53f8853936423204654d4f9a98341c68e0d1c9a3710c620c08c7115323ca55940aa8204001e5c209f1063a356853148589792⟩,
⟨501,0x1a9cd36e74049410007e83841900c105802a012208703c01800b0037,18,0xac70b4d31d84998c80107d35a66b70c9701f51ac43230b840f8f27c46b20d629ac1⟩,
⟨501,0xd4e69b73a024a08003f41c20c105802a012208703c01800b0037,13,0x192e04086b700f7906203ea5314646000f2e103e3cd629ac1⟩,
⟨518,0x1baad6383c01c20c806082a010e078,5,0x1266320041f4d699ac8⟩,
⟨1537,0xd6469b73a010007e83c01c20c806082f81760b805b82b81580a8048821c10007802c010406e030,39,0x4d106f4932703e46b5cd04901420f841f8d07926526c869eca7f085810b220c08a991e502aa08101d299c032f664b8d6e02061ac4022800793e2358c6b20d629ac10c746ad0a629792⟩,
⟨1649,0x6eab58e10007e83841920c105b824410e078,18,0xd240791352a6a4cd501a722f7241b0c09190a320041e0d64907d35a64f88d641792⟩,
⟨1537,0x9282000fd070830415009104382000f006002c00dc060028,52,0x213a3c3c7b718681c6e3e00ab80f14202841f87a308ea1c4c454c8f290b31e6a3cfc1020b13074a6784c971adc0ce2504430093fa27f050184800d0003ea5e48646008a001e3df8b840f8f27c46b20d629ac1122018e8d5a090e35866b1847694c5⟩,
⟨4190,0xce804602000f907903841b20c105b82c012208702c0124082037,7,0x21500aa8204001e18e8d5a14c5⟩,
⟨2132,0x19a208e04001f20f2070836c1b20d006082dc16009f048821c0c003c,14,0x393056d34e067c8a9f9572232c21508c713e2024c18e8a62800f⟩,
⟨2132,0x19d00a004702000f907903841b60d9068030416e0b0048821c10006002080f006e030,8,0xf4a1dbc418875a10a853145781ab4⟩,
⟨2132,0x1baad63e7402000fc07083201820b705802a012208704001e00c0058024810406e030,21,0x10ab182664b842a1969326c64b0c94905e20f262005a6941d31d86400103107d35a64f88d681ac8⟩,
⟨2132,0x6b234db9d012504001f80e106403041600a8048821c100078030016006e030,50,0x7d98ee51c6c3bc08228c271c4c30a8859956d1e283a788c81151232a68380911a37231c178c2f6886310c4203c8a99565025c19f40aa820418266784c9710ac35b821506b10af019185c207c793e2358c6b14d6081260c746ad0a62800f⟩,
⟨2132,0x3591a6dce809282000fc07083041600a8048821c100078030016006e030,13,0x192e04086b700f7906210a85314646000f2e103e3cd629ac1⟩,
⟨4190,0x1baad6384001e00e106082e016e0a8048821c0f0060,19,0x69209631a9525323dd0c340f751e8069c889c941120d8604883c020620fa6b4c9f11ac8⟩,
⟨4392,0x1ac8d36e6882000f007083201820be05c02dc15c0ac054027c12208704001f40f006002c010406e030,34,0x1a98fbd1ae06b5c80a107c20fc49940911a7b0bc6216442c0830025c055403c8d6215e04f88d631ac8024c18e8a62800f325c6b7082f1ac53582304c8f29153⟩,
⟨4667,0x133850023008002c01040780380180080032014,3,0x17a02aa87a5⟩,
⟨4709,0x6b1c2e00f807802000f0068032013406002f,8,0x13b23ef45051ad7202841f083f1ac8⟩,
⟨1537,0x9282000e106082a012208704001a00b0037,56,0x20d8499445c824a03d237a495819f5342268409b214fe106048ec89c912822a647941020c13338065acc9710ac35b841789fd13f8280c240068008540c02049831d1ab4121c6b00d619ac5358c6b044768910298a003c4b40a5e016c2bc06460f7e2e103e3c09b13e2⟩,
⟨1537,0x494100070830412208704001a00b0037,55,0x5c3c9eb966c1ac44d180ce882e229043a88c494171bd2281010219c032d62c78d6e102b35ae41f48d89acf209a640083e1ac835703898d629ac335826b181029acb232243c083f119b27de44e08ce925f2c6e18049f114c51918003c52f00b61efc5c207c78136⟩,
⟨2132,0xdd56b234db9d008804001fa0e106403041600a8048021c0f0030,15,0x6a24d5096cd2f6237a4c7609fc040c3588a629ac535826b1883e93b0⟩,
⟨4392,0x33a01400708304142090040010406e030,6,0x39c072613be54e4aaf9ab4⟩,
⟨4955,0x1baad6469b73a011c08804001fa0e106082dc1600a8050024010e0780300104070030,20,0x2aa2066c7bb9a7200aa41b0c090854358a6b0483e93b010ba01cc25e9ab3001e18e8d5a14c5⟩,
⟨5100,0x34dc11008702a008203f01d00dc0600280100044010005,6,0x4e0268117027383b78012⟩,
⟨1336,0x9282000e1064030415008704001a00b0037,50,0x29c00ba233008186b11ac535824d6c894193632526b7065c97081f1e04d8aa890ab18261e949d8992e13dc4fb0039863a097a6acc3c8085d323c64acc8a9928001e2978d5a090e35866b1847680b632d264b0468860112d053145780c8c⟩,
⟨1336,0x494100070830415008704001a00b0037,48,0x2e343ddc02a98120a7055448558c130f4a27b89f6112800e612f43c8063a35662174d5a107d121c65a4c8f191535b86b0cc96192b325064b8d6308d111da003c4b40a5e016c2bc0b840f8f026c4ec49d81ac11972180464614c5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨2257,0x4001fa0e106082e016e0b0054828012008703c01a00b004902080dc060020,42,0xb879582249e68f0d441a8b2db05980c1a1841202837a407587c9097a18e415d907c32006b14d608cb9324265ecd5a0cb8325c6b7083e93b006e85314045000f356a6ae0d619ac6359641f8b1b9792⟩,
⟨743,0xd90ea6c2000f807083701820b704f821c10007803401800b004902080e0022008,15,0x60d080a0de905ce0418089000f35966b5c83e107e358a65ecd6e107d⟩,
⟨4687,0x6df36421c107903c417c0b805802a414c0a004f827412c087,11,0x4d9089b14fe22204964b301a3c341c68dcd111a39⟩,
⟨4955,0x8003f41c20c105c02dc1600a9050024010e08003c01a00c0058024810406e030,36,0x6d2285450a0d702028493cac111e52aca209041288d124be6400d6b907c358a6b0465c997b33806b7083e93b006e85314045000f356a6ae0d619ac6359641f8b1b9792⟩,
⟨5500,0x19ba0a004601c20c105082000b004101b80c0014008,3,0xaec3038860⟩,
⟨743,0x2000f8070830416e09004382000f0068030016009204101e00dc060020,34,0x2fb00cd2a8c3c2c6f482e70eb01f2425e876f0c721e9415d8af0358232e4c90993b32d632e0c971adc20fa4ec01ba14c50114003cd5a9ab835866b18d65907e⟩,
⟨743,0x9282000e106082c010e0800340160092037,50,0x1a98fb41ae0090080a124f2b044794ab28862104820941738c1321584d6c7bf125f2e103e3c09b107c32006b14d608cb9356832e0abe0374298a6ad4d5c1ac3358c6b2c83f196b325c6b7083e96370a7002d89d8060114bc02280078c8c⟩,
⟨262,0x494100070830410e0800340160092037,44,0x6d2285450a0d70104820940aa8639097a041880a161f05ce0dd0045000f14bc2bc0b840f8f026c6b5c83e1ac5358232e464614c5325c65ecce01adc20fa4ec03009ab535706b0cd631acb20fc58dc29c00b6⟩,
⟨743,0x24a08003f41c20c1058028010e080034016006e020,61,0xe260a86612850a8f7a097a276cc3d180b301a06803c610b31e5c4908928800f15e065acd5c1ac3356832e0c97113f2f2469d4af0100320280430d1012771efc6400b24925f2e103e3c09b0d62020c6b18d6b907c358a6700d6e107d358232e464614c527601804d65907e2c6e14e005b0a5e⟩,
⟨402,0x19bacd185002300e1060828412008002080dc060005,3,0x1d600c9155f⟩,
⟨743,0x9282000fd070830416008704001a00b0037,35,0x209417392422e103e3c09b190035ae41f0d629ac1356835880830cb903246ae0d619ac6359641f865c14c532d664b8d6e107d2c6e14e005b13b00c0229780078c8c⟩,
⟨4955,0x3757ac8d4d84001fa0e1068030417c0b7050027c12008704001c40d006002080c0040018,21,0xf462aea11f850600ac0a86389879f80b7097a18e4a62800f324264ecd6e1ab535706b0cd6311e5⟩,
⟨1144,0x6eaf59026708003f41c20d006082c414009f048021c10007103401800b004101c00c0050020,45,0x10b32aea30747a3047808fc114450a89d71c4c3cfc45e03f6135217a02f685e000e412f491d8555008a02f4093135b23ca003cb841ac1197264eccb599c033c26b00d5a0cb8325c6b70a629ab535706b0cd630d00⟩,
⟨4955,0x6c8b58e1e008003841b80d00678324140060,4,0x309460347bd0f77⟩,
⟨1144,0xdd5ed3b64426708003f41c20c906082e01620a9048021c10007103401800b004101b80c0050020,59,0x61a09479536253c633c9751a472c546894d069a3134e469c0d3a935b1c4c37a42a185410bec039005b80bd09be12f43b781a00f181d6023c0af0358a497cc90993b356a44fcb248192357065ac0078d002df62448d619ac6356832e0c97170820066700d6e1ac1197253149d81acb⟩,
⟨743,0x49410007e838418208704001a00b0037,55,0x5158975142d344a6834aa894fe102c2090412847820064050489161f05ce5e484b40f7e24be5c207c7813633806ad0d5a913f2c9235880831ad720f86b14d608cb903246ae0d619ac6359641f865c14c532d664b8d6e107d2c6e14e005b13b00c0229780078c8c⟩,
⟨1144,0x66eb34614004f026012008002080f006e030,5,0x76f0f4a1d604128af0⟩,
⟨4955,0xdd5ec8b5379d108003f01c20d006483041780bb05b828013e08704001c40d006002080dc060020,21,0xe2d1c4c288050a0f3e13663e004cb92460f4a1e7c5781ac532d66700d6e1ac3358c6b2c60990ac⟩,
⟨262,0x24a080038418208704001a00b0037,66,0x594105b1e2842cc84e924b247a48f8a789a31342653f840b082426b6400cb7d90141224587c67f92422aca11e060990ac05ce0648b24913f1ac40418d5a9ab4357032e0d6199e1338065acc971ac635ae6b70c801acb20f841f483f125f2c6e14e0d629ac119724ec030097081f1e04d8a628c8c001e25a052f00b6⟩,
⟨211,0x6b234da0fd07083201820a8048821c0f00680308160082019,12,0x1a6501881d020635b864b80bc0d62001e6b18d629ac1⟩,
⟨310,0x6f5f34409c04c02000b0041018008003e005,10,0x2ea014113dc1c98cb58555325c19f8093063a⟩,
⟨743,0x1babd6403f41a00c105f82dc1600a8050027412208804382000e206803080e8060028,24,0x255e37a48ab0a0a1c4c276c4e10a0e21662f5448497182e1e5aa04879ac112206accd5a090e35866b18ce01adc⟩,
⟨743,0x8003f41f00e1064830416e0b0054027412208704001e00d006102080e8060028,36,0x1bd228109a20e26228c43c0cfb1a3b2b040b9c80a08d035ae640083e107e27c46b20b85867e0c746ad04871ac3358c23b4a629792282244e4ce01adc0ce26b14d608910⟩,
⟨1336,0x12504001fa0e106082c015009104382000d0058,49,0x108d213a5c3cbdf158235406a68d1c95942afa41b0c0902e7026c1d6c3ad10e914bc4f88b8588520cfc5e48a08913932d60e94d6e067101a63e3c5729ac53582244046701060c746ad04871ac3358c23b405b0968298a3230045000f⟩,
⟨1537,0x1babd646a6c2000fd07803841b80c906082f817609f04b024410e08003c01a00c2030,11,0x32445d5901420fc23a88a993e235906b14bc91411⟩,
⟨2070,0x6eaf59024a08003f81fa0dc06482a014009e04e826012208e04402000e206803080e8060028,26,0xd4f99f331544ac08008de9213a288050509d413b622e04d4878213e442cc6461ac112206700cf09adc0eb42438d619ac6⟩,
⟨4955,0x1bd7da76b2353610007e83701a00c905e027412207102080b4018005,8,0x1ba64d107e08de9082207a8d641ac5⟩,
⟨5500,0xdebeb1c1f00f004001e00e806802680c005e005,5,0x1265048e670080a1ac8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨2070,0x3757ac812504001fa0e406e03341920c1054028013c09d04c025812208e04382000e206801d00d8060028,12,0x156068b0cfb99f2256020587c78ae5119c6b0cd631139⟩,
⟨2070,0x375624a08003f41f00f006e03401920c1054028013c09d04c025812208704001e00d003a01b00c005000c,40,0x13ec275c7160e2622ac20586e993441bd255f060b07a50eca22e09ad9ad7202841f083f000f35906b14d60891010a43e3c572867e0c746ad0646179232d66700d6e075a121c6b0cd6308ed⟩,
⟨1336,0x9282000fd070830415009104382000d0058,66,0x82d8c2a0ef42afc8599a312ef64274b848f142f7c42a0aca9aa02e3441b0c090816026c1d6830096fb093c50184800d000a7017b8039055500b00e94cf0992e35b819c4a0880d32162022852f055327c46b14d60891035805c2c46708521f1e2b940830126001e19f831d1ab4121c6b0cd6308ed016c25a0a628c8c⟩,
⟨102,0xd6469b42000fc07083201820b7054024410e07803401840b004101b00c0040019,40,0x159068f0d18913e22745b288770e2600cc37a461c98ec280c6b5cc8000650f520818d64907d35a665a4cbc10ab35b864b0c95992e00f205e06b1000f27c46b18d681ac8358a6b04b85867e⟩,
⟨1537,0x24a08003f01c20c906082dc1600a8048821c1000780308160060028,47,0x462080a0de933ec10300f49a3b2afa22e0abf00722a7e0e803b2876a0eb60bf4609872632d664b83ad07ad21580e78d6e10e920c402289f11ac8358a6b044880852024c003c33f063a35682438d619ac611da53146461139⟩,
⟨1649,0x1baad6384001c20c906082f816e0b2048821c0f0036,21,0xacd24c847a49631a48352a5ce0c68172f157e68c4b851812320041e0d64907d35a66b20b859139⟩,
⟨2070,0x1babd6404001f00f0070832417c0bc05d82dc1500a004e825812208704001f40f0068022010407e03a01800a004800c,27,0x60345aa9546248c454caba8de90eb442cc932876513a422e043d040c202841f8d641ac5358224404871ac3358c5044ce01adc⟩,
⟨4334,0x19e05f02ec14009f04e8258122087,3,0x4d90a7f1153⟩,
⟨102,0x494100070830415009104382000d0058,66,0xc831709204c68c42060abf11705cc83b289f20eb443b8d08106c302420582f7007f00e415541d0005818261c98c9707ad21580e78d6e06712df61278a03090019fe340030080660a7019f8093063a10a46ad0b85890e119c6b00d619ac5358c6b044768910298a3230045000f12d0297805b0f8f15ca04182a993e2⟩,
⟨1336,0x4001c20c806082f015209104382000f0068030810406c030,31,0x4ad48ab8de9154428105070e26202843c0556919d04006700c971adc35ae41f483e1ac8358a0878a62800f27c444e09f79ac3358c6b2c83f1637⟩,
⟨1537,0xdd504001fa0e1064830415209104381e00c2036,37,0x17e52f16448c97f135527d26924b3a1a9f347c2b90d121a2134404574d60914630123e8892993d7229a6b1488791b42bb46410d64106720fa4f88b18963722704fbcbc91411⟩,
⟨1649,0x1bd7d9104001c20c906082f016c0a9048821c10006102c010406c030,39,0x30581228de90f4a10508c48c3900fe01c80a3813627ae011433f075a320018e88a9915a358a2148d5a0d5535822b8057214c5001e4f88b1893ef35866b18d658db5325c64eccb59988⟩,
⟨2070,0xd6384001fa0e1064830416e0a9048821c0f0061,37,0x17e52f16448c97f135527d26924d4f9a3e2ccc60247d11a2434426880b879649233449dc9eb9ad7320041f0d64163120fc58dcbc9114621d4504489c115d229c46749f793e2⟩,
⟨2733,0x49410007e838418209104382000d0058,37,0x13626861d684291ab42cda23f0d5d9ac1358a20588751146229c46448ce867135b81804a0885382f245314646000f12d029787c78ae5020c4f8889c13ef20fc58dc03300b6⟩,
⟨1336,0x2000e1064030415209104382000f0068030810406c030,17,0x1adc325c41f41001ac823366b1429c021e298a003c9f11ac3358c6b2c83f1637⟩,
⟨4955,0x1baa12504001f80e1064830415209104381e006c028,45,0x14f529f45dc09a1982215445a7c876166d11f82b90d4c1a4b340461888ab9ac1344668808751146232643c0c0598091f463e888a69ac524a6443c8da15da32086b20833907d1f1e2b949f116312c6e44e09f79411⟩,
⟨1649,0xdebec882000e1064830416c0a9048821c10006102c010406c030,14,0x56e11542ee65a306aa867115c84f88b1893ef35866b18d658db5⟩,
⟨102,0x24a080038418209104382000d0058,52,0x201446d45071a2434426880d458fa31f4441487131ac525da57808da190735ae6b04833107b357627c85511157229c43c08c8919b233a497c3388c1321586b709ad8538155a6b2c83f13ef227058dc03313e2298a32304b40a5e016c3e3c5728106⟩,
⟨1649,0xcd107f02e011007e83e41c20c104802000e206803080c004000a,8,0x2f7a4004aa88a140756151c25e9ab3⟩,
⟨1649,0xd6466884480fd070830412008003c01a00c205802080c0040005,29,0x5400f6037a49d18cf82f625a14b530193204e19c40451ac5358232e425e9ab30cfc18e8cde991e325641f4d6e192e197053149d81aa0⟩,
⟨2733,0x37adba9d3706d833c11008703e41c20b7054028013e08702080fc06c0300140080022008,11,0x27013408b813a42f888590abc0f0a00480078c39⟩,
⟨1649,0x1c20c1054024010e08003c01a00c205802080d8060028,66,0x68705401d2c00741688577013806ac09088b814fe1d943ad875a155a54e43d4825d182642ac3389a3134205c2483618123200358883e9ad3020a65a4c8f196d326c6454d6e0073325864acc949928325c19f809304bd197018e8d599ab4121c6b0c40c970b358c6ad446508ed1218003c9d893b0358a6b0465c94c5⟩,
⟨2250,0x19d107f03e01e009c04802000f006102080f8070030016008003e005,19,0x12f406e072513181ce03ad87a4324265acd6e107d356a6ae0d619ac6359641f880a13b0⟩,
⟨2250,0xce883f81f00f004e026012008003c018408203e01800b003e005,21,0x98c01b8032c25e85f60c7219f8465192132766b7083e8819356a6ae0d619ac6359641f880a13b0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨2250,0x1a9bcd189282000fd07083241820b705802a414009004382000d0061,47,0x3ed07ed8a07141437cc6f4953a11944050ae389b6021859d061c875821666884d101582248655f893b960e298a32300078a5e2c626400ce01adc20fa6ae0d619ac635966ad092f964935ae41f083f1637016c6b149d81792⟩,
⟨2733,0x3757b22d4d83a01c20d006482f81760b805b829814009f044021c100071034018406c030,12,0x22526034aae9a3134602b3464891e535966400d6296fb⟩,
⟨2748,0xcd2050023811004e02601200800388184082038018007c030005,9,0x46a0158151c26f80c8097a17d831c8819⟩,
⟨2748,0x37afb2204e026012008003881840b004101c00c003e005,24,0x1cd80fc00a2872500e412f40a48045017a2af0d629ac119726484c97193b32d620640959ab535706b0cd631acb⟩,
⟨1832,0xf8078030415c0ac04e026012008003c01a00c205802080c003e005,43,0x172c69c8fdc08cc104c4fb0e6c08d602b006e0547031e032004d84bd0e5017d831c8bb80cfc2f0455e104d358a6b0465c992132766700d5a0cb8325c6b7083e8819356a6ae0d619ac6359641f880a13b0⟩,
⟨5365,0x6f5f69dac8d4de7472ec0fd064830416e0b105482401000710340184082030014008003e005,23,0x58a0c6f0fc11bd2104403909ae200222f00190a1401b8151c25e992133806b00b2493b017ee2448d619ac6⟩,
⟨5518,0x1b22d6386dc1d00e106803241760b8054829813a087,13,0x180d2a784c0c97512853490688cd049a31345e68b4c80113f⟩,
⟨2250,0x49410007e83841820a004382000d0058,58,0x2f70acd0aaa19f8ac701260c7253d43940758155a400cb7d901412245818b04161f1a002328b1899c01032497c5701ab4197064b889f96491ac4180cd5a9ab835866b7083e800f358c6b2cd6b907c20fc58dc3388f8f15ca041852f0968016c6b14d608cb9191853149d80066⟩,
⟨2250,0x24a08003f41c20c104382000d0058,51,0x5f9094b128b2f786a8cd25128824b6578093b8f9b1f3a569467c08ca2c62640092f8ae0356832e0c9716491ac4180cd5a9ab835866b7083e800f358c6b2cd6b907c20fc58dc3388f8f15ca041852f0968016c6b14d608cb9191853149d80066⟩,
⟨5524,0x44221d08003c81e20e807083241820bf05b82c0152087,18,0x89198092d045ae093516742e305c3cb54113f34846928d4296d93516578092f9805⟩,
⟨6266,0xd37674444221d08003c81e20e807083241820b0054828010e036,23,0x61f0b5915ad154847a0b4f15d22dfa2b20ac115942db26014b1b960e2c624bc889f9a8b3522578092f8ae0⟩,
⟨2748,0x37afb2204e026012008003e81c40c205802080c003e005,12,0x1aa12f42fb06390cfc2af0c9d9ab535706b0cd631acb⟩,
⟨6585,0x49410007083041600a004382000d0058,57,0x4bd0c72151c33f0a180ed442ccabf153f15784050c3d0758248667005701ab4197064b8b248c1321582328b0719003440688493b8d620c066ad4d5c1ac335b841f40079ac6359658c4d6b907c20fc58dc3388f8f15ca041852f0968016c6b14d608cb9191853149d80066⟩,
⟨2748,0x24a08003841820b004382000d0058,56,0x2fc85b60945900a252c4a2055e07581f365694a9c955f33726a2cd2515e024ee58c4c80104d24be2b80d5a0cb8325c59246b10603356a6ae0d619adc001e6b18d659ad720f841f8d629ac11972531485608ca20fa58dc3388f8f15ca041852f0968191802d89d80066⟩,
⟨6585,0xdd5edf3643ac8d4de7441f80f7068032418c0c105b82c41520880308104070030014008003e005,20,0x25fc5f4cd250de92c5407a4c6808bc2e601d943b507ad35b86b00d619ac62c926b5c60990ac⟩,
⟨102,0x12504001c20c104382000d0058,68,0x136622f050a00dc0a8e12f431c867e337247a45668adb2b1c1ca03ac0aad20065bec80a09122c0c5820b0f8d0019f02af085608ca2c9244fc6b1125f0c0620645701ab535686ae0d600cb835866700c971921358c6b5cd6e1acb20f841f483f16372c6219c4d629ac119724ec00330f8f15ca0418a628c8c001e25a052f00b6⟩,
⟨211,0x37adac8d36e5d84220e1064030415008704081e00d006102c0104060019,13,0xd32156041466c882035a06b20d629ac100f23588d63000f⟩,
⟨261,0x8b423810007083781a00b0050024410e06001e008003a014,3,0x15b4d3a19f6⟩,
⟨262,0x45810007f83e41d00e106082dc1600a0,7,0x5e50abf175c34766a58baf9732⟩,
⟨261,0x1bd6d4e69b73a024a08e04001e20e106082a012208704081e00c0058,38,0xaa687261ef40414d3a0106314042c8675186821566200c3901f5169a5074a0313e2104030506461ad0024c18e8d5a14c5001e6400d6998ec20fa6b70d641ac535822b94b840f8f⟩,
⟨262,0x6f5b591a6dce804402000e106783201820b705802a012008704081e0082030,25,0x1aa4350c5e64b67184c309e5cc8b8c10b219d442ac42a1ad031d8081883e9adc35906b146f489fc298a3588d631ac1⟩,
⟨501,0x1baad63899c1fa0f107083581a00cf066830414009003c0180098041,8,0x3048326883c8f6d31d841f4d641708⟩,
⟨211,0x24a08003841900c1054021c0d0058,60,0x34e86aa07bd17993098613cb9910b219d442ac0fa8d0019f004189490e26021a14d872f8de9233027f025e81052e103e3c06998ec040c41f4c8f193635b864acc94992e00b001e46b1000f14bc20805dd006619186b40d641ac535822440d59863a35682438d619ac611da02d84b414c5⟩,
⟨261,0x1bd6d6469b73440e106082c00f807803801a00c205802080c0040005,7,0x64c8559adc35a06b20d629ac1⟩,
⟨262,0x3591a6dcd103f81c20c105801f80f807803801a00c205802080c0040005,7,0x64c85210b335a06b20d629ac1⟩,
⟨403,0x1baad6383841920c105802440f0070,3,0x418481393e2⟩,
⟨501,0x674023c11807f83841920c1058025812208702f0160082037,11,0x6838cf91370229c19e0102000f0c746ad0a6293e2⟩,
⟨262,0x4001c20c906082c015009104381f80f807803801a00c205e02e016008203e01c00c0050020,40,0x7542ac0d16101420f841f8d1e1a372afa55f846701f5074a1eb40c981062a7e17b83930555073a6504c97010501146b20d629ac11220049831d1ab4121c6b0cd6308ed298a003c9f11411⟩,
⟨262,0x4001c20c906082a012208704081e00d006102c0104060028,36,0x2f186a80bbd83a521666b70c85107413d8409c80a1406120033fc083008a001e20805dd0c3135906b14d6089100c746ad04871ac3358c23b4a628cd519b233687818f10⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨73,0x2000e1064830415008704081e00d006102c0104060028,36,0x92409c83e991e020a42acd6e153909b401ccc95992e0f6012f465c01061caa336466a800f10402ee860a1ad035906b14d608910356618e8d5a090e35866b1847694c5⟩,
⟨261,0x358f9d012504001c20c906082dc16009104381e00b0037,8,0x325c0810d6e01ef20c45314646000f⟩,
⟨262,0x6f5f6439d008003e01e00e106802f816e0a004c024410e08103c01800b004101e00dc060020,4,0x19c82c4c80a0792⟩,
⟨261,0x6b1f3a024a08003841920c1054024410e08103c01800b0030,36,0x74a3ddc3cf1a721e8e41b0c09010622a617b8102055532d664b8d6e105e280c3400082941127c402284100bba18283230d6401260c746ad0a62800f1efc2b94b840f8f⟩,
⟨262,0xd63e7402320e106082841200810300104060005,36,0x1b8c3c1872e0d181a4610100d5801d077c117c16480cd01361c983d8075a041c54e4aaf808a10402ee860a0126325001cc25e9ab30c746ad0a629936336264a4c8f192b⟩,
⟨73,0x12504001c20c1054021c0d0058,54,0x71302162ae04a486f498681ebe3dd47bc019b1e800418d39106c302441e083e9ad300aa6478c9b1adc00e664acc94992e097a32e008297081efc3e3c02480d30c746accd5a090e35906b0cd629ac6358223b448814c5001e25a052f00b610402ee80330c8c⟩,
⟨211,0x10007083201820a9048821c1020780308160082030,46,0x874177423040810ac11a8833d20800d1d1a22344264b888a16db283a46e48c916602f2442ccd6e11b120281ea883e990020f86b20d62821e298a003c4100bba186258c4d619ac6359641f8b1b8cd519b44f8889c13ef⟩,
⟨261,0x1bd608003841920c1054824410e07c03c01840b0041,10,0x281060120fa42acd6e14c52c624208b1b93ef⟩,
⟨501,0x1baa12504001c20c906082a412208703c01840b0028,9,0x135b0c02140883e94c5191858c4b1b93ef⟩,
⟨1389,0x6b1c2000fd07083241820a9048821c0f0070,17,0x10c344045688dc914d20324050c80107c359058c483f10812c6e4f889f79411⟩,
⟨211,0x24a08003841820a9048821c1020780308160060028,32,0xbdc2a882aa8ae40c7401dc41d9ab400ac6aecd609ac50ada5e4885987ad03ea64b808280d327de44e09f114c5001e20805dd0c3119aa336466d0c8c⟩,
⟨211,0x12504001c20c104381a00c2058,51,0x5f90c6816d825fc49909301a8834920430d111a24344049dcc02913f20346b5c6b1190020f8180cd62961f35b86b0480a07aa20fa32e49d800d319aa5314007896814bc20805dd0c3100cc3230b189ab535706b0cd631acb20fc58dc02480b6⟩,
⟨261,0x12504001c20c1054824410e08103c01800b0030,49,0x18682e245e14a48977b35526a8cd3291b034704b9c9eb82042afc5c60672192e169c1e488141adc236241f4c80107c35906b14d6082052322466c9f7913827c45314007882018283230b189ac3358c6b2c83f163715ca497cb840f8f⟩,
⟨501,0x8003f41c20c105b82a412008703c01a00b004902080dc060020,37,0x31036017d87e0953909902344b18993b35ae41f0d629ac119720dd0045161f202803ac25e863902aa64b8d5a9ab835866b18d65907e298a003cc90997b35b841f4b1b93b0⟩,
⟨235,0x4001c20c105b82a412008703c01a00b004902080dc060020,38,0xc68183f31c45b60b6c926d2e301e7c0fa96602c3e60d080a0de901d61f2425e863902aa003cd5a9ab835866b18d659921325c65ecd6e107d276041f0d629ac11972531483f1637⟩,
⟨501,0x6c8b58e21d0ff07f02000ff07e83841b80d9064830417c0a1,7,0x6354bcd179b2f766290c0695a3⟩,
⟨1389,0x2000ff07903a01c20dc06c03401920b705802a410e060,6,0xc500f8424dc69d4af0125f⟩,
⟨1537,0x4001fa0e1064830416e0b0054824010e078030016008203c01c00dc060020,47,0x389806c98001cbe15b40fa80b7017a12f43ac01a02abe4944b8c079202185e480079ab535706b0cd631acb324264ecc800cb8325c6b7083e9aa33552578092f9649344049dcb189ad720f86b14d608cb9298a41f8b1b93b0⟩,
⟨1537,0x8003841920c105b82c015209004382040f006002c010406e030,53,0x144b28626024b7d9539260059b092898db2fc85a08ae4969e31a05ad0c7116d82db2601480a0ce40f3e1804d119a213516692893b95e010402ee860a163135866b18d65925f356832e0c971adc20fa44fcb249ad720f86b14d608cb9298a41f8b1b93b0⟩,
⟨1539,0x3645ac711804001fe0e807083701a00c9050022010e060,6,0xc50180d1ef43cb8d3a9900⟩,
⟨1649,0x6d3b645b21d63892823810007f83f41e00e106803241820be05e02ec15c0ac054828010e07c0300080030011,25,0xf801e4e54142fb00c82e601c2cc6794ea2c54180cb840f8f227e5924bbd80b7001e3230a629ab535706b0cd631acb⟩,
⟨1832,0x6eaf69db22d4de74449410007f83f41c20c906082c415209004381f80f806001800a0040018,30,0x2340e260bf802b0c0018021cbe19c425e8639298a003cd5a9ab827606b14c90993b35b833e06800cff1918587cb04160612246b0cd631acb⟩,
⟨73,0x9282000e1060821c0d0058,69,0x1a7435443decbc60f8020b24918aba857c07ec06802f184bd00e4155405e83a0008a0498394177b19c83388670879220502448b0f8cff19f018046b100eb35686b5c65c107c327664b8d629adc358241f465c93b0020a5c205728f8f01a66ad4d5c1ac3358c6b2c83f1637009230505dd082000cc5314646008a001e25a052f00b6⟩,
⟨102,0x24a08003e01c20c105802a012208704001a0092020,55,0x22e0abe07f7135230589b587a522a655946f485e80bdc1d688c3079005d00bf80a9996b327664b877c1adc1cd841f483f0a5e1db86b20d629ac11220049833f0c8c27c41a443498079001e3df857297081f1e1a54024863a35682438d619ac611da02d84b414c5⟩,
⟨211,0x1ac812504001fa0f907883841b00c105802a012208704001800ac05402480c0050020,29,0x10a83540054c46f174c35b837a4c7018d831d83db4ac6941d1918003cd629ac1122018e8d5a090e35866b18a6293e21efc5c207c790b1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨211,0x24a08003f41c20c806082c015009104382000d0020,36,0x354042a0ba6015331c86370d6e08f220bc034c0330c8c001e297876e1ac535821a443498f7e2e103e3c34a8d621220012431d1ab4121c6b0cd6308ed016c25a0a6290b1⟩,
⟨211,0x12504001fa0e106403041600a8048821c100068,43,0x5e14bb6186321dc46548c81a9f35306838d1c1a3720e0218c42c118e23ca559441808211062034cbc90c8c1db86b14d6093e21efc5c207c786951ac42440024863a35682438d619ac611da02d84b414c5⟩,
⟨235,0x1baad6383e41e20e106c030416e0b0048821c0c0037,6,0x5a6990020446b4c9f1103a⟩,
⟨261,0x375626707e02000820300100064028008,9,0x5e80f4a0ba0609996b325c42b0d6e067e⟩,
⟨102,0x12504001c20c806082c015009104382000d0020,29,0xeb040c04140330c8c14bc3b70d629ac1024c01e40078ae52e103e3c34a8d621220012431d1ab4121c6b0cd6308ed016c25a0a6280d3⟩,
⟨102,0x9282000e106403041600a8048821c100068,58,0xbfa956b26e80a3c484930b26863ddc9959549230a618c8771195231e69d0d049a43341c68ecd1c1a39346e41c0431936b10b046388f2956510c420c0410883100cc3230009000f1db86b14d6093e21efc5c207c786951ac42440024863a35682438d619ac611da02d84b414c5⟩,
⟨211,0x1babd90e6884ce10007803841b00c806082f81760ae05602a013e09104382000f006803001580a804f0248104060020,19,0x403cb3c09fe341e42cc8770f3c02a6041409313e200f218e8a62800f33806b708f29708⟩,
⟨102,0x49410007083201820a8048821c100068,59,0x37a47990a0414186b5c6b8107c20fc403c479107010b020c00698e261e68454c8f2875a05fc6700c971adc20bc4fe89fc14061200340003317081efc3e3c03c86930d221a546b10a5e1db80124d641ac535822440093000f0cfc18e8d5a090e35866b1847680b612d0531464613e2⟩,
⟨211,0xd6388c01f00f1068032411008703c01840b2019,8,0x22523be083b99000d4241f876e1ac8⟩,
⟨211,0xd63e7402000f107083241820b0048821c0f006102c810406e030,24,0x2ea41e7cc0d10742ebe034cd4a19f733e867c88a7067832826b708308edc0c746ad0a6293e2282244e441e8ecb⟩,
⟨1537,0xda769b82fc17005402000fe071034016c0a004101d00dc060028,7,0x3ef44628b2435906b14d608910⟩,
⟨2132,0xd37092833819a0a003fc1fa0e106d030417e0a80488200060028,18,0x99393432aa224244f715082ee85ab4ab40c390cfc18e8d5a090e298a32309f11792⟩,
⟨2132,0xd916b204941fc0e0067033414008e04001fe0fd07603841b40c105802a012208002b00c0050005,19,0x85c6f4955130785ef0bb2158210a85e48a628c8c358a6b044881ab4121c6b0cd6313e2⟩,
⟨211,0x24a08003e01c20c105802a012208704001a00c2037,58,0x45c09b3139c42b03d6885421661804d1d9a9f34126808cfb19f333e440048a70a140f2019e0cf099c032d66504c9d8ef835b86b5c80a06a120fa41f083f000f359019f89f1083d1d96392434f063a356853140698066121c6b0cd6308ed358a6b044880968009202d852f0c8c⟩,
⟨2132,0x3755ac708003e41c20d806482e01600a004881e00ac054,10,0xc3c18682ea25cd077c13dc1cd841e0d699ac8⟩,
⟨211,0x12504001c20c105802a012208704001a00c2037,38,0xba9181e0f3e41c083a1a9433ee67d0cf9114e0cf06504d6e08542ebe034c6460a5e1db86b14d60891027c4019841e8ecb0d3c1a6c024863a35682438d619ac611da02d84b414c5⟩,
⟨743,0x12504001f00e106082c015009104382000d0061,46,0x50490141bd223c08c302e70e4c061077c19000d4241f80078edc35903924b85993b0eb61d6887493e2227265acd6e1062119c034cd629ac11220019841e804914bc19f831d1ab4121c6b0cd6308ed016c25a0a628c8c⟩,
⟨211,0x9282000e106082c015009104382000d0061,42,0x48493432e1e1c98ac103ef07f210f48751146347267d083602e732766b70831170b119c034c764083d19180124d629ac11220049831d1ab4121c6b0cd6308ed016c25a0a62800f27c4504489c8066⟩,
⟨211,0x49410007083041600a8048821c100068,51,0x3cdcabe107c20fc37a445c106c348e46184d48c160b6627b83d285ce0eb61dbccb599410eb420c4d6e10e920c45c205728f7e1f1e034c0078a5e1db80124d641ac53582244033f063a35682438d619ac611da02d84b414c519184f8889c8066⟩,
⟨743,0xd63e90b34426612505001f00c1058827013009104001b40b205601b80c0050020,10,0x45c8434139c0ff039c09ee0e4c19f831d0c8c⟩,
⟨2132,0x369dac8d4d85c02000ff07e83b81d80e106482f81760a004e824411c08804001c40d0030,15,0x3898502184c1bd25e689581aa433ee6a78d5198aa2aa25decd641ac5⟩,
⟨743,0x12504001f00e106082a012208704001a00c2037,57,0x8b91366273885607ad10a80b9c85986780c0219f89f1113900cc34006460900093c6b002a98fa8107a3b2c34f06a10c746ad04871ac3358c23b4a629ad720f841f8ca0996b33c2401850a900114286700d6e107d1c92012480a140601a602d8d641ac5358224404b40a5e⟩,
⟨1537,0xd63e90b34426612505001f00c1058827013009104001bc0da05902b00c0050020,10,0x45c843413a60ff039c09ee0e4c19f831d0c8c⟩,
⟨2250,0xda769b82e00a804001fc0e206802800e8060028,8,0x1f7a3f6c4629ac8358a6b044880a15⟩,
⟨2132,0x1b4ed646a6c2e010007f83f41dc0ec070832417c0bc05d82dc1620a004e824410e08003881a006c030,10,0x5621aa3267645688ab98aa10a85decaa89139⟩,
⟨743,0x9282000f8070830415009104382000d0061,54,0x45c89b313a642b03d688542166232830088ce05ce40048030a14142a6700cb59adc35ae405083e907c20fc2978d641ac53582244033f13e200cc340067f8c8c1200501824f00d33580154c7d4083d1c921a7831d1ab4121c6b0cd6308ed016c25a0a628049⟩,
⟨1537,0xdbe6b1c3c010007e83e41e40e807083601920c105e024410e078,10,0xd240791352a6a4cd5017b9321441d0d6413e2⟩,
⟨1937,0x6eab58e1f907e03c01d00e106c03241580a0048821c0ac054,22,0x9841549319c61a0956167c25344a648ae8e7126066920d3e9a94352a6a4ca089139359c3be07361ad3⟩,
⟨1537,0x1baad6384001f20f007083601920c105e02e015809104381e00ac054,15,0x61e0c3417512e681e44300974a1df039b0c80107835926b4cd6413e2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨1937,0xdd589283f81ec0c803f41f20f007083241820bb05602a012208704001a00c205e02e014006e020,44,0x1f7a40985a90fd0142842cc592967920025dec84e97bd2f7c4ac0aa8872607de10f4951867819182978d641ac535822440093063a35682438d619ac611da02d84b414c5001e4f88a08913932766504ce01adc⟩,
⟨2132,0x1babd916b1f3a024a08003f41f20e106d03601920c105f02ec1700b7048821c100078030817806c030,27,0x23a88a991e513e43048615109d30ea5ecc85998682e645c9c82d8abf34625cd4c8014c519184f88cf09adc32146a8083a16fb⟩,
⟨1937,0x9282000fd070830415009104382000d0061,46,0x934106a10a823383c89593354069f8d3919f4321441d052f13e228223400480083d1d903b2c724860105ce1a6c34f063a35682438d619ac611da53149fc140619fe33f40698c8c00cc6b14d60891012d03b7002480b6⟩,
⟨2132,0x1b22d63e68849411c07c83781a00cd06482f814009f04c024411c08703e81580a803c,15,0x1c2c2b093722560684ccfb912e1df039b0c800c8c024c18e80079139⟩,
⟨2132,0xdd589281f80f907083241820b1054024410e08003401780ac05402800fc06e020,39,0x26cc50a102a10a837a40f4957511721d684e7076f0f3e19e00078a5e358a6b044881ac00c746ad04871ac3358c23b405b0968298a4f88a088d00280c64ecca099c035b842b06090c8c⟩,
⟨2250,0xdd5ec8b58f9d012508901f80f907083601920c105f02f01760b805b821c0c205602a00f006c030,24,0xac253f838594ee13e46270b990abf34623be0b848e6c32003230093063a35685314007993b35b842b0b7d9a9a⟩,
⟨743,0x494100070830415009104382000d0061,55,0x5e7080310b331fc63f450a8a1724d040a84651aa620d8233842a0c08182442b03d6879133b46700d6e060105ce1a6c34f0e491d963b2041e8a5e1db80124d629ac1122019f831d1ab4121c53140330cfd1a0033fc646090035866b1847680b612d050189fc00d3⟩,
⟨1537,0x1babd6404001fc0fd07c03c01c20d806802a014009804882000f0068030010407403701800a0040005,30,0x9969001268828806f48f7713b655f0aa888b813dc26a460b0b060f2442cc33f063a35682438d619ac632d66700d6e101435906b14d608910⟩,
⟨1537,0x1bab08003f41f00f007083601a00c105f02f01760b705702b015009104382000f0068030012008203a01b80c0050020,39,0x22847ea05b52e60416c45c0f2713522a344f707a50b9c1dbc3ad177b13f61804007867e0c746ad04871ac3358c23b4a6293e232c265acd6e101435906b5c83e107e358a6b0448810b1⟩,
⟨1537,0xdd584001fa0f807803841b00d006082f81780bb05b82b81580a8048821c100078034018009004101d00dc060028,16,0x34ea3ddc42c955123ca20c041088310c025314d5a090e35866b1847693e2⟩,
⟨1937,0xdd5e9b73a010007e03841b00c105b824410e08003881a00c004802080dc060020,13,0x75a0ede27ec3d2879f0cfc18e8d5a14c532d66b7060990ac⟩,
⟨1537,0x49410007c03841820a8048821c100068,54,0xc4e0f7529da6a74d3a9a0f10b243b8a7f09fb23ca20c041088310f22180480a14c514bc3b700249ac8356824389f10db5282201986800cff27f04fe824f1ac00aa62b94b7d890035866b18476905e2e103e3cd629ac1122025a0a030cfd01a6323017380b6⟩,
⟨1937,0x4480fd07c83841ba0d8068030416e0ac0488238110060,4,0x255855447b693e2⟩,
⟨2132,0x6eaf3a019e07e038416e0a0048821c10004101c00dc060020,9,0x75a0ede46403d2879f32d66b7060990ac⟩,
⟨102,0x24a08003841820a8048821c100068,48,0x21dc4794418083110a81e4433c0f141ef03ddcd391a1020d81804ca09adc20bc5c205728f8f05ce4fe0a0309001a0033f406991392822019852f0edc00926b14d6089100cfc18e8d5a090e35866b1847680b612d0531464613e2⟩,
⟨211,0x6b1f3a024a08003e01c20c1058024410e08103c0164092030,43,0x68ecac11a122f244640672079220281fdc9b591532aca17b83ad0ef805d00bf873600790d261a4476e0126001e19f831d1ab4298a4f884100c1419183df857297081f1e3b4883f192e32766b7083e9ac8⟩,
⟨211,0x6a734db9d012504001f00e106082c012208704081e00b2030,36,0x1ed833903c910141e6e691c2d985ce0eb443a489c94111ac4034c76e063a356853149f10820186230506460ae52e103e3c769107c320041f8ca09adc20fa6b20d629ac1⟩,
⟨438,0x49410007c03841820a8048821c0d0049,51,0x6d87130d711e783cd03ad02fe00f21a4c76e0126001e19f831d1ab4298a4f88b841ad720f841f8c971adc20fa34009fc13fa0f242b947c78ed2182820806721014280c034c4871ac3358c23b40248a5e016c0198d641ac5358224404b40c8c⟩,
⟨743,0x12504702000fa07083601a00be05e02ec140060010007402800c,11,0x69d0a780f770e163c2c1f283ef19185becb840f8f⟩,
⟨211,0x24a08003e01c20c1054024410e068,63,0x5414a79186834ea5ca07bb8f272aa21c98173807205f81d687998f6e282235880db177b19c833843c9101427f44fe0a03090019fe3400069993b325c6b70c80107d20fc297876e1ac8358a6b0448801260c746ad04871ac3358c23b405b0968298a003c9f108201828323057297081f1e3b480330049⟩,
⟨438,0x24a08003f41f20f107083601820b0054024410e0780300124060028,26,0xd49957f20e06a68d1c88c72e9837a4c7018d835b83db4ac680eb283a531464608ed358a6b0448813e21efc2b94b840f8f⟩,
⟨743,0x9281f20f007083601900c1054024410e07803000c0050020,28,0xeb41e1c17f100d325c6400c7218dc20946b709330206358a6b04093067e191801e46b109100c746ad04871ac3358c23b4a62800f⟩,
⟨235,0x12504001f20e106c03201820b0054024410e07803000c0050020,33,0xf4722a617b83ad02e805fc64b83cf9adc036c03acd629ac1024c19f864613e215ca5c207c780791ac4244031d1ab4121c6b0cd6308ed298a003ca0e82e7⟩,
⟨235,0x9282000f907083601900c1054024410e07803000c0050020,3,0x501807582e7⟩,
⟨438,0x358f9d00c803841920c105b82c012208703c0178082037,9,0x19410cf06b708a710620c746ad0a6293e2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨102,0x12504001c20c1054024410e068,51,0x61a0815188319c21e7c85612ba0f2219e0ca09adc20bc4fe0a0301b61e283de07ba8f7734e467a8cfa106c2272504407580d32e102b947bf0f8f1da4208003313e21918297876e0049358a6b04488063a35682438d619ac611da02d84b414c5⟩,
⟨211,0x3645ac708003f41e20e106e03681b00d006683241820b004e82300f004c,11,0x61206ed959535144cb46e896cd308241dcd641539⟩,
⟨211,0x359010007e83e01c20da06c03401920c105802a011808003c01a00c2050026010406002c0140080022005,33,0xc910eb456543ad932d117040040720a142028034ca9c84ec0cfc18e8a62907e324265acce0010d1bd264ecd6e107d35906b14d60891035682438d619ac6⟩,
⟨235,0x6eaf4dc10007083701b00d0054028008203f01600a002e00f,12,0x2aea42cc5aa8be20eb422e023384701872243823f05ee⟩,
⟨211,0x6b202000f8070830415009003c01a00c205902080c0050005,54,0xab68b551c4c1d6823100db1a0022e00698bd80f5a1e94075810d1bd217b823f009c013a10f4098805501580b54cb5993b325c648477c1adc0d4241f476e1ac800e63b486b106952a7213b07249ac53582244033f063a097a6accd5a085d298a2438d619ac6⟩,
⟨438,0x49410007e83e41c20c906082c015009d048021c10007802b0150060028,38,0x5d88ce2ad05c608468ef81cd823cc84e98fe2a705ef8ac11aa0353468e4d05155120e8003cd629ac1122019f831d0c8c10ba531425e9ab335682438d619ac611da54fca9c975f⟩,
⟨743,0x1baad646a6f2ec24a08003f01f20e106c03241820b004e82400f006102b01500a00380180080010005,30,0xa8d93272b2a55186f4809d087a015416a87ab18725608d069a072e945d24ba30ef81cd8640083c1ad319186b40d641ac5097a54fca9c975f⟩,
⟨438,0x9282000f907083601920c105802a012008704001e00c205602a0140060028,34,0xaa300eb1bd2027004e813100aa02b016a992e32421eb4d6e02e7036c01cc007953909d86b14d6089100cfc18e864604bd35666ad042e94c5121c6b0cd6308ed⟩,
⟨743,0x22407e83c41c20c105882b013a090,3,0x4e8cb531539⟩,
⟨1537,0x66882e209804802000ac04101d80c0040005,13,0x27d02621d6c3c8196a32546488cdf99bc3374004833f063a⟩,
⟨1537,0xd6404001fa0f907083601920c105882a012008003c01a00ac05002080c0050005,47,0x3ac3d2813100aa02b0cb5992e32426b708120a140c022f6045c09dc274e0b9c040900131fc5a18bc597be354068a0aa8990a20e80228d6400732a7e54e42761ac53582244033f063a097a6accd5a085d298a2438d619ac6⟩,
⟨1927,0xd916b1c3380e106f83701b40bc05d828013e09d,5,0x1455285a61a0a7f1570⟩,
⟨1937,0xd9169b836c19c0c603e41d00e106d03601a00c905f02f01760b805882a014009d048021c06c028,13,0x134024804cacc3d98682e5e5c9c55f96fb119c6b14d608910⟩,
⟨1927,0x1b22d3708c41f20f107403841b00c906082c415009d048021c10006102d8104060028,29,0x7871f4a48f4a7f00bb0f225b90c02800f358a6b04488067e0c742174a6284bd35666ad0487153f2a725d7c6800ef8342668c4d0699ec⟩,
⟨1937,0x6703180f907403841b00d506803241780b10500274120087,4,0x268049009959878⟩,
⟨2039,0xd3706d81c20df06b82f8150098048022410e08002d8104060028,13,0xaa7119c02ecc421570001e19f831d085d097a6accd5a090e⟩,
⟨1927,0x6ea82000e106082c415009004381e00d006102c8104060028,60,0x119c5c9c05d9471227a44e83fb930334906a5494c97340d5a1e4402a10180f0e67b0d069a3134265d1877c1ad71cd86400d67107835926b4c76e1ac800e63b4834f069b1ac41a54a9f953909d83924d629ac1122019f831d04bd35666ad042e94c5121c6b0cd63175f01a623b40078d00⟩,
⟨211,0x12504001c20c1054021c0d0061,48,0x2a8c03ac6f4809c013a04c402a80ac05aa64b8c9087ad35b81e1c30081b601a654e46b104ec0d2a1a6c34f0e491da4297876e0049358a6b04488067e1918217403984bd00cc6acc007863a35682438d619ac611da02d84b414c5⟩,
⟨235,0x8003f41f00e106c03041500a004e824010e08003c01a00c004902080c005e028,28,0x265a3d84c20843d202837a420084eb13f82174a6284bd35666ad04871ac3358c23b4c90996b33806b7083e9ac8358a6b044881551⟩,
⟨235,0x24a08003e01c20c1054021c100068,64,0x2dc80278ac11014347814041681a751c4c3ddc79f80551ac403ac45c09a92aa21e94ab280b00bd017803c8020b05fc04c4bc9020232d664b8c90810535b841f452f0edc00926b20d629ac11220049833f0c8c10ba01cc25e80663566003c31d1ab4121c6b0cd6308ed016c25a0a628f7e15ca5c207c780d3⟩,
⟨438,0x6eab58f9d012504001f20e106c03201820b805b82c01500a0048021c10007802b015006e030,20,0x35282da49229a3c01765c28736190031d80818d69800f0cfc18e8646085d298a12f4d599ab4⟩,
⟨1025,0xdd5eb204ce10007c83841b00c1054028012008704001800ac0540248104060028,32,0x1ec240a8b8d05d71bd22318aa8820b026227f00a9992e32420414d6e1ac11220049833f085d00e612f4d59800f0c746ad04871ac3358c53145729708⟩,
⟨438,0x49410007c83841b00c806082a014009004382000f006002b0150060028,47,0x61a09959570268048f47b094fe09d82dc0b7219ec341a684c29b8ef819fe3400b8500ba1cd864000db18ec040c6b4c200800f358a6b0433f063a19182174a6284bd35666ad04871ac31efc2b94b840f8f1ac42440d6308ed⟩,
⟨187,0x9282000f907083201820a8048021c1000780300164060028,25,0x6a701760804aaf81b60d261a446b1000f1db8244033f063a19182174a6284bd35666ad04871ac3358c23b45728f8f⟩,
⟨438,0x6c8b58e1e008003e41d00e106c03401920b8050027c10e060,5,0x18682ae03d007ba8f78⟩,
⟨84,0x3755ac8d4de5d81c20d106482401000680180080010005,6,0x80c0054300a6b5cd649ac5⟩,
⟨84,0x3755ac8d4de7403c010007c83841b00c905c028013009004382000f0068030010406e030,28,0x99864f071310b2325064b8c24188304161d68c3401b61e803dd47bc005420f06b4cd681ac8358a217403984bd3566003c31d1ab4⟩,
⟨84,0x1ac8d4de7404ce1e008003e41c20d806482e0140098048021c1000780340180082030,20,0x2aa23ddc0cd8055327664840829adc00a86b14093067e10ba01cc25e9ab3001e18e8d5a0ae5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨84,0x12504001c20c1054021c100068,33,0x1969325844a0100805434e441b005d80eb001e297876e0049358a6b04488067e0c746ad04871ac3358c23b405b0968298a32300330f7e15ca5c207c780d3⟩,
⟨187,0x6b235379d008003e01c20c105b828012008703c01800b204902080f006e030,37,0x7922aea3d847b41a7509da10f4a9f8ef805aa13b06f48e6c0a6e27f03488edc10ba01cc25e9ab3320041f8c908b8a0cfc18e8d5a1565041664b8d6e107d35906b1400794c5⟩,
⟨54,0x6b234db9d012504001f00e1060824010e0780300164078030,60,0x2dc853f880a1582264e1514d1e1a0d006c69d477c0f5f2a7e04346a087261bd221c004d809d014a10f41680e261e7c01546b100bb2aca178c105813117140808c9d992e32426b70826907d20fc3b70d631ac8358a6b0433f0c8c10ba01cc25e9ab3001e18e8d5a14c51efc2b94b840f8f⟩,
⟨187,0x6c8b591a9bcd108c43c010007883841b40d806082e016e0a004f824010e0600248104060020,23,0x55c091e986829fc4cacb7213402b043d84a9f84ec0a6e5594d62867e0c74531425e9ab334266834cf61a3c⟩,
⟨187,0x3755ac8d4de7402000f907083601900c105c02dc1500a0048021c0f006002b015009204101f00f006e030,26,0x6f48f6113f81c98c8f055632561738105875a01765d2877c170a1cd86400c76020635a66b14093063a3568003c42e94c5⟩,
⟨235,0x1babd6404001f20e106c03041700b7054024010e04902080dc060028,29,0x17be35401e7cba6124c31fc6390c6e010d24d037a4463020b13f864ecc97192135b8003cd60891010ba531425e9ab335682438d619ac6⟩,
⟨518,0xd63e7401c20c1050824010206002080dc060005,6,0x8302010cfc18e8d5a14c5⟩,
⟨187,0x8003e41c20c806082e016e0a8050024010e078030016408203e01e00dc060028,15,0x2ec07586930d22358876e1ac1122018e8d5a090e35866b1847694c5⟩,
⟨235,0x6eab591a9bcd107802000f907403841b00c906082e014009f048021c1020680300104060020,26,0x74993619981ea0c8e19211bd2406002a97fe300a397c0db1ad035906b1433f0073097a6acc007863a298a30c460a1ad3⟩,
⟨235,0x1baad646a6f3a01e008003e41c20d8064830417009004382040f0068030010406e030,32,0x1c4c0b40c24009d30d037a47ba8f781e803d7c02a819b323c64d8c959929041603ac83c1ad3359019f842e8073097a6acc31d1ab4298a0818d62800f⟩,
⟨84,0x9282000e106082a010e068,49,0x79f2aea55447bc0f770336082c02a993b325c6484d6e00eb34e441b005d8206006c305061880542e102b947bf0f8f01a601cc25e885d00cc19f831d1ab335682438d619ac5358c6b044768910298a3230007896814bc02d876e0049⟩,
⟨102,0xd63e9b334426612505001f009c04c02000da05902b00dc060020,11,0x263421a09ce07f81ce04f7072615e01e40646063a⟩,
⟨102,0x33a024a08003841900c1048821c0d0061,47,0x49944c68a0703d437a48c30066142840508a60d620cf01a5434f063a35683b70b189ac635964f889f78fa81d963924c80107e328267003c8196b35b841f4d641ac5043c531400796370a70015005b0a5e191820f47690049⟩,
⟨187,0xd3767444cc14008e0270130071036816c0820370180080030005,9,0x9970f4610d039c00930bec6ad4d5c0af0⟩,
⟨102,0x24a08003841900c1048821c0d0061,49,0x12651318281c0f50de9230c02ec50a10140c041a547620d62357601983c819c0331065acc9d9adc20fa6400d641ac50a700878a628c8c001e297876e1631356a6ae0d619ac6359641f8b1b80b627c44fbc02a0fa81da420f47248049⟩,
⟨187,0x1ac707c03981c8078,4,0x31a041f0d64107e⟩,
⟨211,0x3757b7ed9169b33a010007083241820a9048821c0d006102c810406e030,38,0x3cf978f26e04004b4f9a9f341c285092f11e733e667c867b0d4c0d5863f8c7e114e229a19e05b913e21f503b4841e8ecb1c9236d4a0891b41db84fbc31d1ab4298a6504ce01adc⟩,
⟨102,0x12504001c20c1048821c0d0061,35,0x46bcb369a2011f8590c875114e1aa8467457200d335826b1405d96412c80419c83311b4282236d40330c8c12d0297876e004920fc4204b1b80b627c444e09f78054⟩,
⟨211,0x358f9d012504001c20c8060824410e068,52,0x2af837a44c691861ac835884f70079135230585ec0ce205fc1e48859996b325c2d38d6e102b236241f4d67907c3590297876e00492c626b18d65907e2c6e02d89f10af010621dbc3ad11912e104fbc02a0ae51f1e019864601260c746ad0a62800f⟩,
⟨211,0x19d012504001c20c8060824410e068,22,0x17f00790d203590d609ac501a6049831d075a356853140078af015ca32308c897081f1e01989f78054⟩,
⟨211,0x12504001c20c8060824410e068,37,0x9fe19c442ccce01014169c6b708d8907d35903898d628d62358241ecd5d80d31918297876e00492c626b18d65907e2c6e02d857290f0233a5c207c7806627c44fbc89c0054⟩,
⟨102,0x9282000e1060824410e068,20,0x2cd65c3c8d792e7344a43a879b141101a6467492f97081f1e01989f7913827c43b700248054⟩,
⟨211,0xd9084001c20dc06403041780a9046021c10007803401840a004c024010407003701800b0040011,33,0xdd82d9a5b0093918412c3e370c6a490140f5a118807209ce131a1e40b18996b33804134d628d62358c02b0c909adc20fa37a4d65907e2c6e0878a62800f⟩,
⟨235,0xdd5edf35399d008003c81e20e1064030416e0b005482801200870308104060020,25,0x124f2b04559402912512cbe58c49d81ad704c00690c9d8073097a6acc2f701310cfc18e8a62992e35b86ad0007925f⟩,
⟨211,0x33a010007083201820b0054828012008704001e00d00610280104060020,53,0x126c248242ccac10c9117c430e43ad07a30eb62f604c680e4202803acb18996b33803ea083e1900358a2b90069810d1bd20878c9d809c013a10f416880730cfc18e825e9ab304c035880441ab4298a6484045000f32f66b7083e93b0358c6b2c83f1637⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨211,0x19d012504001c20c8060821c0d0061,40,0x1c8405045e961f01a602701689abf00e6358825e80880c746acc1329ab4298a3230045000f12d02978d631acb20fc6484cbd99c035b841f49d80066016c58dc02a0fa81da420f47248049⟩,
⟨235,0x1a9bce884001f00e106c028013009004001e00d006102801240820370180080030005,42,0x99698412b2a4050ab684eb1b8638983d6898c0844265c09b879015e065acce0008832f610f404e00ac2a8c37a44f985f601360b541ba008a32426b7083e93b0097a18e4d5a9ab835866b18d65907e⟩,
⟨411,0xdbe6c874dd9d112504001e40f106082dc1600a9050027c13a087,8,0x249e490c8f295652c62497cb2f9ad7⟩,
⟨438,0xdd5edf34dd9d1cd1e5d849410007903c41c20cd063030416e0b0054828013a09004382000bc05b02800c0040008,21,0xbdd006426683ac019b21664944c1a165f19186ae09d819e135ae027016a992135b812f4007953f⟩,
⟨518,0xd3767442e011e08802000e206803081780b6056028012408e04101b00c005802000c004401e006,14,0x2d586e00ee809ec1391927323465d01458d3908ea26304fb04eb⟩,
⟨136,0x12504001c20c8060821c0d0061,61,0x1b62c3e40501030ae001d634ec2fb035c015837a404d809c015012f44f982d5008218e41ba00881afe1a547620d623576034cc80107c358a08787248ecb107a3b48a628c8c002402280078a5e1db80124d5a9ab835866b18d65907e324264ecca0997b33806b7083e93b000cc02d8b1b8054⟩,
⟨211,0x67402000e106c030416e0a9050027c13a09004382000f0068030012406002f,30,0x6f5907c1ec2493cd3a146d347668dcac1161f202813ac4fe163120fc6484ce01adc20fa4ec0b1b925f10ba5314ab291e5097a6accd5a153f⟩,
⟨211,0xce804001fa0e106c03201820b7054828013e09d048021c100078034018006002f,21,0xe40a8a40506a28d6401a6003cb189acb20fc6484ce01adc20fa4ec0b1b885d298a12f4d599ab4⟩,
⟨211,0x19d012504001c20c8060821c100068,76,0x20283d8450a9a7508ea0d702768ef804e402a021e8e6c087c37a413406910a6e6b1405999161ac46b041e003bf131a034c4d488842a7e1e9408280b00f2000480450a5e1db86b18d65907e324265accbd99c0041a2e283c2956504165c20d5904bd356604981bf00490c7417a00989ab4325c6b7083e93b0016c58dc02a085d298a01985780ae51918003c7c78088⟩,
⟨235,0x4700b602000e8050022005,2,0x1f8009b⟩,
⟨438,0xd90eb1f34410007c03c41820be054829814009f04b021c0f005602a0080028011,15,0x5608927953f0e4c03ac736190020f8003cb18907e32766b7083e961f⟩,
⟨232,0xd90e6882000f107083601820b7054828013e08703c01800ac054026012408203c01b80c0040011,27,0x13b829b157534ea38a03cf8f771e7e03a0c1a010d1bd606d8b0f9631324264ecd6e107d2c6e497cab291e5024c18e8a62800f⟩,
⟨232,0x19d008003841820b7054828012008704081e00c0059024810406e030,32,0x34ea13b87bd80e92aea339029d0792202803a034889fc1db86484c9d885d17142bc031d15650416003cc971adc20fa4ec0b1b94c5097a6accd5a0c14⟩,
⟨438,0x358f9a208003c41c20c105b82a414009f048021c0f006002c815809004101e00dc060020,22,0xa90e8c0f3e06d86a28edc2c6241f8d6e107d276058dc578125f2aca479425e9ab3024c18e8a62800f⟩,
⟨211,0xce809282000e1064030410e068,46,0xd3a84ee1ef603a4aba8ce40a8a1e4880a01b6358a35900740c1401a612f4ab29ab31714082c106885d356853140078a5e1db80124d65907e324264b8c9d9adc20fa4ec003300b62c6e0150b840af015ca3e3c0440c8c⟩,
⟨232,0x67442000e106c030416e0a9050024010e08003c018009204101b80c0040018,31,0x17e08561660182640503ac047802701eec31c863a298a003cb189ab535706b0cd631acb20fc6484c9d9abb320e41ec3c8196b35b841f49d81637⟩,
⟨438,0x6df36459d1125050023011008003f41e20e106c03201820a9050024010e08003000c0040019,28,0x34e86a287b096cd033a37a43dd87c90ca45980b0f94c5001e6ae0d6193b02e102bc06b11ac635966b14d609abb0f2032305728f8f⟩,
⟨232,0x49410007083201820a004382000d0020,60,0x1e7c370c71309d7142a35c0392839b097a13acabe1014036c263039c09a9182c1e942f4010505d00498074079014bc3b700249921325c65acce01adc20fa4ec0b840af015ca3e3c0440c8c20f66b14d6083741ac46aec0698066298a02280079ab535706b0cd631acb20fc58dc02a00b6⟩,
⟨438,0xdbe6b233a397612504402000f107083601820a9050027c1200870300124060020,14,0x92c8bf724861eecab2963135866b1892f97081f1e587cb3013b0⟩,
⟨518,0x6eaf6f9ac8ce889282000f107083601820a9050024010e06002480c0040018,35,0x5b389369718309e1e7c71305f801b01d600db16602c3e32300079631276064ec57297081f1e641c31d04bd1bd21f2431c9ab535706b0cd6314c532426b70d609abb⟩,
⟨1025,0xdd5e74734824a08003fc1fa0e106c030417009f048021c0fc06001800a0040018,8,0xbf817e8646192132766b70b840f8f⟩,
⟨312,0x33a224a08003841b00c1054828012008704081e00c004901800a0040018,46,0x7b608bc1b8627442340138080202b004e0ce419c414e81698792202808183e484bd0c7218e8b189ac032426b7083e93b015ca5c207c79ac13576641c83d8374298a02280079ab535706b0cd631acb20fc58dc60a0c8c⟩,
⟨438,0xdd5edf36459d112504001e20e106c03201820a9050024010e06002d80c0040019,43,0x5b34d44879f34e649447b0953f0e4c37a407587580f9212f40db06522cc0587c9d8192132765c20d629ac10b9c0ba05780c8c024c64b8d6e03741ac46aeca62808a001e6ad4d5c1ac3358c6b2c5728f8f⟩,
⟨518,0x6f5f5919d112504001fe0fd07083601820a9050027c120087030016c09203c01800a0040019,37,0x1a9f34e25e307b9183c20b237a405080a407e01c943dd977b17ee3cf048916062c101ef8aba9ab535706b0cd63192132762bc05728c8c35826aec093000f2e305c207c79792⟩,
⟨1025,0x1ac8ce889282000ff07e83c81c20da06c03041700b0050027813a060026004401e00d,21,0x13272a0e2fdcd049a02084468e0d1b8dc32b043db0d619ac635826aecb8c17081f1e5e48aa8843d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨232,0x24a08003841900c1050021c0d0020,73,0x1a741eee6a886e1978c08c45dec45e091208024164050809c015814e81699551097a06641cd039b040c5e486720792202806d877c0e6c0d221a4c0930138182803a04b40a5e1db80124b189ac0324264b8d6e107d27605c205780ae51f1e0220646190720f66b14d6083741ac46aec0698066298a02280079ab535706b0cd631acb20fc58dc02a00b6⟩,
⟨312,0x6f5f4dd9d1cbb03841820a104801640920370180080030005,22,0xd5898c0036117c68982c90064026c3ac05f60c0018e8c9083740114557c0959539356a6ae0a6284bd⟩,
⟨232,0x12504001c20c8060821c0d0020,54,0x393056a0eb0178c73600c401720ba03488693027012f4618839b033a04aca9c955f01d02978024992e32d66b7083e93b02e102bc05728f8f01103230d629ac106e83588d5d8066298a02280079ab535706b0cd631acb20fc4148d6b907b01a658dc02a00b6⟩,
⟨312,0x36f9b21d376744494100078830416e0a9050027c13a087,3,0x66cb0f9907⟩,
⟨409,0x6eaf591a9b070837c13e08003881a00a0030,4,0x1c4c2830ab69575⟩,
⟨411,0x7042000f207803841bc0d806402f816e0a004f824010e060,7,0x3cc0d2f1a74341c68f0d1d9a37⟩,
⟨136,0x9282000e1064030410e068,50,0x50495511bd23dec7b41a703426683891e94fe1224218c0cd81991ae2405009c156510482094410086001d0641c6b11ac120f66aec06997081f1e0220a628c8c12d0297876e0049356a6ae0d619ac6359641f883e93b000cc02d8b1b8054⟩,
⟨211,0xdd584001e20e106c03241820bc054828013e06102080e0060020,15,0x5a64b3407ad2ac4559c61c958234725b60b0a9614300a5908b0f9631⟩,
⟨232,0x1a6c0a002d810004101800b8058020,3,0x1e404c68ae4⟩,
⟨232,0x67402000e106c03241820b6054828013e09004001e00d00610280104060005,47,0x5854d390d002c9256545aa9ad72a8c41f06488de900aa6b14d6080e801c840500699acb20fc65acce005ee04c00690c9d809d01380b54039847e087c04c433f063a325c6484d6e107d276058dcd59085d298a12f4d599ab4⟩,
⟨232,0x33a010007083601920c105b02a414009004001e00d00610280104060005,33,0x1680134226e85708bd513101d6c06d875a041603a0d601ac3358c6b2c83f192e32d619f804e02d500e618e8c909adc20fa4ec0b1b885d298a12f4d599ab4⟩,
⟨312,0x6c842000e106c03241820bc054828013e08003c01a00c205e02e01580a805002080e006c030016009004001700a004401e005,28,0xd8c39a43798be30b121e8c23b8bd804e40f04c8c00e413ec649cc92901404fa034c3c2801201146484cb599c035b841f4b1b8fa8⟩,
⟨232,0x67402000e106483041520a0048021c0f00680308164082030,62,0xb2080bb0526374c7130de900aa6b14d60955105bc1eb406c875b08ce1d6809c125f16e403a023f009c013a029421e843e05aa069065202601c923b2c7640ed21f50004876e1acb20fc6484c9d996b227e6ac809300c700e612f4d5985ee026219f831d192e35b841f49d8163710ba5314d5a000f⟩,
⟨312,0xd3605c022010007083701b00c906082dc1520a004f827410e08003c01c40d006001f00e806002c0140098040011,33,0x129930c854d8981929e12264ba8d23964325ce6894d069a7234e069d46e10f771e7c150472f80e40a0226346aa000f2c626b2c83f16371b6a44fc92f9565⟩,
⟨312,0x67404ce10007083601920c1054828013e09004382000f00680300104060028,44,0x34ea13b87bb81990a8a0154d608138202826a4aa88d450f4a1e4008289ee2c626b2c83f192132d667006da812600e612f4d598ae50bc017a0098867e0c7464b8d6e107d276058dc42e94c53568003cab29708⟩,
⟨413,0x10007903c41c20d8064830417c0a9053028010e060,5,0xf2f25ce5908b0f913f⟩,
⟨54,0xce809282000e1060828010e068,63,0x1c980758f3c1a825818b040e8c20861ef80a90ce40f4840500ce8d54006c305009c156524be1d682f4170815ca0bf87c780e812d0297876e0049356a6ae0d619ac6359641f8c90993b1b6a022009300c700e612f4d5985ee026219f831d0c8c325c6b7083e93b0016c58dc02a085d298a0198d5a000f⟩,
⟨54,0x6740494100070830410e068,20,0x3480834a9c80360cfc18e842e9ab4298a3230007992e32766b7083e93b000cc02d8b1b8054⟩,
⟨211,0x6eaf6f9a9cd3684001e20e106483041520a004f824010e06102c810406e030,21,0x13c1a081954069961f298a003c76e16312c6e4ec0c97193b35b836d4c839ac5358220f47640af0⟩,
⟨232,0x6df3643a6ece8e5dc49411c07c03a01bc0d006483041520a004f826010e06102e0164050020,27,0x60039c072529fc1c2c91e89121a0049dcd129a1322523be035086391918003c76e1631356a6ae089f9ad7320e6b14d609abb⟩,
⟨211,0x494100070830414009f04381a00c2037,54,0xb1798de1f8237a4208809c03d4263085600e401cc12f407410011428400c0cc901401a6531400789681db858c4d619ac6359641f8c90993b338041980441ac135766b5c83d80361d9039243c80c8c14bc3b4841e804932d66b7083e93b000cc02d8b1b8054⟩,
⟨232,0x37afa6e04f026012008003081400820370180080030005,2,0x9b863a⟩,
⟨312,0x36f9b2107883841b40d80648304152087,4,0x24e6587cb189907⟩,
⟨338,0x34dd9d1cd1850023c09e04001bc0bc04101b80c0040019,6,0x23884450f181d60d5c0af0⟩,
⟨211,0x24a08003841820a004381a00c2037,50,0x4e098c05aa03901bf04bd02626acc0a909f6202804e077c06a101d0034c3c80af0298a32300078a5e1db86b0cd631acb20fc6484c97194132d66700d6e107d27600198044107b2c6e015005b1ac535826aec01b0ed2107a3b2c7248049⟩,
⟨312,0x1a6ece884001e40f107403841920c1054828010e036,6,0xc3d1a2134404a04b0f8ae0⟩,
⟨338,0x24a08003841820a004f821c0d0061,36,0x12242ab4921156512d058c489f925f15c0400c80a013801a6641c8331ac3358c0220d609abb35ae41ec01b19c035b841f49d80066359641f8b1b8054016c3b480248a5e⟩,
⟨409,0x3757b4ed6467441e40e806c03401920c105b82a413c098048021c10007103401840a004101800a0040018,25,0xa1029ea3f0493788e425f24a6071300d9097a1d6031c863a001e6ad4d5c1ac3358c4ec0c909adc1b6a44fcd609abb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨211,0x12504001c20c1050021c0d0061,65,0x6ad30ea4a3cbc580bb24b65becb151a312158244867f8d0022522de49370ef80f961a8434d869e033205488008a142006405009c125f15c0034ca628c8c12d0297876e1631359c6b0cd631acb20fc6700d6e107d276001986da913f20cc0220d6b990720f658dc02a00b6358a6b04d5d80361da420f47248049⟩,
⟨211,0x9282000e1060821c0d0061,53,0xd909183898356929825324a203ac12f9344a069093b8f9b2a72557c67c00d31c9220f4a628c8c001e297876e00492c626b38d5a9ab835866b18d65907e324264b8c9d9adc20fa4ec0033113f20cc0220d6b990720f658dc02a00b6358a6b04d5d8036⟩,
⟨338,0x1b7cd9083c41d00e106c03241820a9053028010e060,4,0x2bc03cb4b0f913f⟩,
⟨409,0x6d3b643a9b08003c81e00e807083601920c105b82c01520a004381e00d006002080e0060020,20,0x2afc5e483d20ce4182830c48018f2e2bc05838b189acb20fc6700d6e107d227e497c80a1637⟩,
⟨413,0x1b4ed90ea6c2000f807903a01c20d8068032417c0b805b82c81520a004381e00d0060,31,0x9286f490ac288461d4c340f771eea69ccd241a4626064a3c94d14562bb23f0405d92ea2c546894d188f2e001e6b2c83f1adc20fa44fcd62925f⟩,
⟨409,0x6c873a210007083601920c105b82a414008703c01a00c004101c00c0050020,48,0x2c546a8c7e0978f1c06400450989d72ef622f092d87a403d4339060a0c311c4c37a480198002ffc397c0ce96fb122433fc6800199001e58c4d601ac3358c6b2c83f19c035b841f4d609abb35ae641c80a015224be419883d9637⟩,
⟨409,0x9282000e1060828010e068,45,0x16fb12240674921156520062094410019920280548a62896814bc3b70024963135706b0cd631acb20fc6700d6e107d27600198833008835826aecd6b990720f600d8b1b80b615e02b94646125f2e103e3c0698054⟩,
⟨413,0x8c02000f207883a01c20d806482c0152087,9,0x17e422604a5894416d8300a44fcd251a8b⟩,
⟨438,0x19ba13385002300e106082841200800388104060005,5,0x21f032453145729539⟩,
⟨518,0x2000ff07e83c81d00e106c03401920b705802a410e060,6,0xc4f056d225244fcaf0125f⟩,
⟨54,0x494100070830410e068,68,0x1318275c0570a1301b207a880087581c4c37a4bde07b030005ff8acf8e5f040c496c3d20ce4182830c40db1014033a6a8caf015392abe33e0430019924be2bc0b840ae51f1e034cd6299073582419883d9abb006c0220ce0196b325c6484d6e107d27600198d5c1ac3358c6b2c83f163700a83b7002494c51918003c52f00b6⟩,
⟨73,0x1fc0fc07c03c01c20a804c01e00d006102080c0050005,33,0x7205ee02644d98e49117028605f119c0325c274885610b335b81eb4d6b901420fa19f8093107c359018e8d62885235686b04487091035866b18d65907e⟩,
⟨84,0xce803f81f80f807803841bc0c805f02c01520a004c021c1000780340184082030,36,0x158668403ec11e524be491c724875a0400389850c077a338064b83d6879f141c42b08599adc35ae405083e907c35906b1410f000f35866b18d65907e10a419f831d1ab4⟩,
⟨102,0xd90ea6c1f00d806803241700b0054821c0f004e,11,0x49dc97c9ad72530640083e0e26358a6b2c83f113f⟩,
⟨136,0x36439d008083f81f80f807803841920be05c02c01520a004381e00d006102080e0060020,28,0x97a04047cd09b323ca26345721ac100cc1d684e90c130ef42f883d6879f141c42b08599adc202841f400790b61f483e84d599ab4⟩,
⟨84,0xce804041c20c105802a410e0780340184082030,30,0x5070e281a92419c87811b424ea4ec0c8210513590022089f8db500a819f831d08523568531485b17bf1a06341867e17c02f845f047d30fa4⟩,
⟨73,0x4041c20c1058021c0f00680308104060028,33,0xd621ae4019850c19c0141c42b08599adc20fa4028d641052358a6b5cd60907b357601500248fa11f48531400790b62f7e340cbe117c1358c6b2c83f17c0⟩,
⟨84,0x4940e106082a010e068,60,0x1e0a30bc51002311fb63a583488fbd1cd805f4120067d1ac42cb05808831104e2c18cf099c0325c1e7c85610b335b86b5c80a107d20f86b2031d1ac535686b044870910298a003c85b17bf1a0c33f0be117c135866b18d65907e2f805c205780ae51f1e0124b798036016c29784b40c8c⟩,
⟨136,0xce804041f00f0070832017c0b805b82c01520a004c021c082021,17,0x1a7628da5ff0bfd90dc2b92573c97691ac23ca463489c08211062209c92f9ab4⟩,
⟨136,0xce804041fc0fc07c03c01c20c805f02e016e0b0054828013008703c010406e030,19,0xc483ad00790d2046346b21ac123586b149d815da359041f43cf8088001e497c31d1ab4⟩,
⟨211,0x19d007083241820be05c02dc1600a9050021c082021,12,0x28da67c88a6914e23ca50444108831104e531492f9ab4⟩,
⟨136,0xce804041c20c105b82c015208703c010406e030,25,0x2053582463476e1ac525da46d09d81ac820ce41f43cf80d3227e0220a62800f2f7e340c6830cfc2f805f08be0925f⟩,
⟨211,0x33a20f804001fc0fa07803881a00b404901f00dc060005,32,0x1cd808c46970d2c112422844c60f051ffc2fc44d98c2f14403f6c5a90fb404806b0cd631acb20fc678450c1ad720f66700d6e107d35906b14d609abb⟩,
⟨381,0x369dac8d4d86402fc170070832417c0bc05c02dc1600a9050026012208704001fc0e206802080dc060021,14,0x6f48a042312389841710f016586ae0d619ac624be6b20d62913f⟩,
⟨54,0x24a070830410e068,65,0x3c41d9a2090412817d341c69d4d1015e024ea49bc8330d6201a6397c5808a18160c6784ce0079f215842ccd6e107d20146b20d62990735ae6b045d7907b3576022092f805415e05c205728f8f00926ad4d5c1ac3358c6b2c83f17c12f845f0067e0d051a0c340cb7997bf216c00d805b0a5e12d0003ca628c8c⟩,
⟨73,0x19009804301e40c2059,4,0x1ac618a46c706ab⟩,
⟨84,0x2300a804c02180f2077032016006e020,7,0xaec1b7862911dc0f747dd8b51⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨84,0x4940c805b02a013008604001e40d0020,27,0x19ac4668639356a3eec6b18adf15c001507e68ebd17360124ce69954325c6b7066e8f8f2e106ad0d599ab221ae42205dc8c8c⟩,
⟨182,0x7083201820b7054028010c0790340184082031,19,0x55f88599792171e1ad851f804919ba5314d1d90d535686accd5910d721102ee453a0a4d⟩,
⟨211,0x6ea81900a804c0218100079034010406e020,20,0x16300aec34b03710c5223b86b11ac3358c6b2c1ec1ad321b22ebcd5a1ab33564435c5dc9088⟩,
⟨381,0x6eac4ce22c08003f41e20e106082dc1600a004001e40d0038,22,0xc4f176c2f785e3c82c9699176059a85ad170f2d5042ccac1157e2f246a88d1d9a9c2e162b94ce69adc⟩,
⟨409,0x9282000f107083201820a805001e40d0031,31,0x4230c50909d2f325aa8b5a166a2ee65a30abf171820b62d605d8817d01a62b947c780b634766a70d5410d5177229d002a0a4d100e323001b14c5⟩,
⟨438,0x6d4364610007883841900bc050826010c08003c81a00c2038,12,0x1f843f34bc48b9b0d6c3e740249aa221aa6734d6e1ad3⟩,
⟨409,0x49410007883841900c105401e40d0031,35,0x136028e07590bea122c31c869616162b947c781b635b86b4cd659ad8358c358cd621ac3149c54e4aaf93e219f406645268807298a6ad0d599ab221ae00d85dc8c8c⟩,
⟨438,0x2500f607883201820be05b82c415008603c8190082036,19,0x43247f10adb1f765bec5da96a619fc5018d181a1e21aa6ad0d599ab221ae42205dc970b⟩,
⟨438,0x49410007883841900c105401e40d0061,49,0x3a10c5223b81ee8fbb1fc46324c7f178c2f123e74ac101b618721e9482d8fcd20b2305875e8b9b2f246734cb5995416e45c2c35b1adc00a8012466e884019ae3ea0a6290d6354468ec86a9ab435666ac886b803621102ee46460199⟩,
⟨786,0x66e82000f106082e016e0980430104042019,15,0x5594ac107582a7e5018324882f10b82180d1d90d535666ac886b9ab5⟩,
⟨1025,0x4ce10007883201820b8054026010c08003c81a0082030,17,0x92511dc6b186b18d620d2c1f0cce6996b35b8034c18909e90c1043645729708⟩,
⟨1143,0x37540c8054026010c07903400dc060020,18,0xc96195205760eb834b03710c5223b86b11ac3358c0f60d65904e35a66b14d6090d9⟩,
⟨1228,0x25010007f83f41e20e1064030417c0b705882180f2041,22,0xbbf9516319a53bcbc7177b2df62ed467f140621a84358d511aa821aa6ad0d599ab221ae42205dc9792⟩,
⟨1261,0xdebe9b815009804301a0060020,4,0x74218a447703dd⟩,
⟨1281,0x19bb06402a006e030,2,0x1e283dc⟩,
⟨409,0x24a08003c41c20c806082a00f2068,39,0x1a5832187250c721d60d5a85011ac613b4a9c955f2b041330bc91954325c42cc856108535b811dc6740ce710401004b840ae51efc3e3c0db0199298a3230d1d90d535666ac886b8036⟩,
⟨182,0x7803841900c105b82a010c0790340184082031,6,0x5220bac27c402d85dc8a4d⟩,
⟨438,0x1a6e078032015009804301e40b2031,8,0x358c6b2c6b1102a0d2c298c31490d9⟩,
⟨1025,0x359224a07803841900c105401e40d0031,17,0x8c81488252c8151acb347643540698ae51f1e02d802a0807149a00d864614c5⟩,
⟨182,0x24a07803841900c105401e40d0031,24,0x15ce06d85318d6235866b1820099cd35b8034c5728f8f016c01505268807298a6b20d629ac121b200d85dc8c8c⟩,
⟨211,0x375424a078032015009804301e40d0030,31,0x6730ca98b1d075c1a5847706081ac46b0cb840ae5358c6b5c7c79acb07b041386799ac919ba6b4c6461ab435666ac886b9ac8358a6b0486c9088⟩,
⟨84,0x9281c20c8054026010c08003c81a00c2037,4,0xa82dc84200fa8⟩,
⟨438,0x1bd7133832015009804302000f206802080c0040019,6,0x34b0d630f8613b4cb599cd⟩,
⟨84,0xdeb89281c20c8054026010c08003c81a006e030,17,0x36f068223b81ee868f10b806d87c780540c726ad42808c8c3564435c8441954⟩,
⟨438,0x4940f006402a013008603c81a00c2030,11,0x40a8d6589f4358c358cd6184ed10803230d6e00d3⟩,
⟨84,0x12504001c20c806082a00f2068,18,0xd631acb358640a82768ce0104001505728f8f036c6b7006980b6033253146460036⟩,
⟨182,0x1a6e08c02a013008603c818406e020,6,0x15d86ab06de18a447703dd⟩,
⟨211,0x10007883841920c105402180f2068030810406e031,37,0xa411dae42b05d88b041d963b2058d900132046b2cb6c1ac630366b0c05b19da325c6b7066e94c535144354d629ac121b26ad0d599ab221ae42205dc8a74147c201c5269805⟩,
⟨409,0x2000f207203401600820370100064014008,2,0x15d8b18⟩,
⟨438,0x6ea41fc0fc04001e40d005b01f00ec070037,4,0x21482bdc57b0ae6⟩,
⟨984,0x375410007883841920c105b82a010c079034010406e031,50,0xdb0e701ef01a7c34e06a61db806649ed13e206de28cc527062911dc6b0cb6c16d9358c6074d659ace07b06b24d6994c521ac68ecd4510d534e04344d681ac8358a6b0486c8a74147c201c5d78a4d35686accd5910d717724220c0280d3⟩,
⟨363,0xdebe9b81820b7054026010c06802080e006e020,12,0x642167815982a9000005ac1b7862911dc0f74c971954⟩,
⟨1025,0x6eaf58fa6f08003c41c20c906082dc122079034010406e031,8,0x14544f88c028b1b35966b18d618a4d⟩,
⟨211,0x49410007883841820a803c81a006e031,38,0xc6697f52fc84c0c98010b808023b7058d9acb2db05b64d63181b358605acd6e03d82e103e3c06994c535144354cf29a4521a26b14d6090d9006c2ee453a0807149a3230c028054⟩,
⟨984,0xd3705e02300a804c02181000790340184070020,8,0xb480bdc5cd86ab06de18a447703dd⟩,
⟨1025,0x3757b7ed9187c01e20e806802c010007903401840b0038,4,0x21665b705c786b6⟩,
⟨211,0x24a08003c41c20c105401e40d0031,46,0x859976f17b82fdc5191ab50c721aac7658401200c6b2cb6c16d9358c2e9cc0d9ac435860f60cf099cd325c6b7066e8f8f15ca034cc0294c521a66a2886a9ab435666ac886b803621102ee402a0a74147c201c5268c8c⟩,
⟨1143,0x37559d107802a0082031,5,0x1ac635866b2c5291ad3⟩,
⟨1228,0x6f5f4dc24a06082a013008603c81a006e020,7,0x5c207c7816b016c2ee4646192e⟩,
⟨1228,0x4940f006082a013008603c81a006e031,24,0x356a243031c892f0d1040a85a51acb358c6b0c2661ac5358243648440807149a6b7023b9ab435666ac886b8c8c⟩,
⟨211,0x12504001c20c105401e40d0031,28,0x356a18e44860b90125e40a8d659ac635860f607c78ae509986734c971adc08ee034c5268807298a6ad0d599ab221ae00d85dc8c8c⟩,
⟨984,0x6f5b69db21cd265dc4ce2300f005002000f207883841920c104001e40d006002c810406e0300148080032008,21,0x18831ef03d80a9c872521640c0833285d935a02ee4d6e195b329c64b0ca919ca32a20d0476e1805⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨1228,0x1baa08003fc1fa0f10740340160086,10,0xc6718da31c45b60b6c9a8a21aa6b14d6090d9⟩,
⟨984,0xdeb66904ce10007883841920c104301e40d006002c810406e0300148080032008,33,0x186831063dbc7bc0cf8099842c867a8ce807b06074c0290d63564435cd3810d135a06b201a0108817726400d6b9ac91db83be03531ac535824364d699adc⟩,
⟨984,0x34dc24a08003841820a803c81a006e020,43,0x30dc4a107a50b48168417405d919e60f6015d99ca32586b5c7c7995132a46b2466e834006826b701b79ab509da18a447703dd35705314d5a1ab33564435cd641ac53582436401b10881772323002a00d3⟩,
⟨1335,0xd37e5dc15009803c81a00c205902080e806e030,17,0x895111026f07dd892112186ad431c86ab17726550ce69adc35a66b2cd631ac3⟩,
⟨1336,0x9282000f1070830415008003c81a006e020,35,0x33e07b896dc0f8c3e3c29b90b30f2a3b7058d8790298a3230d5910d735144354d3810d101a66b10cb599cd35b86b4cd65980530326408d631ac307b0015086b0036⟩,
⟨1336,0x49410007883841820a803c81a006e020,40,0x2a3053bc7c0970e2ef65bec7b896e319f05b70bc910b321585c208428ce819ce421866b85383032601464610d421ac6a88d451aa821aa69c0868803600a86b10c811ad335966b18d6183d8⟩,
⟨984,0x24a08003841820a803c81a006e020,28,0x2e103e3c30405370d101e4058b8ce0205414e0ce6996b35b86b4cd659ac635860f60a628c8c3564435cd629ac121b200d884400d3⟩,
⟨984,0x12504001c20c105401e40d0037,52,0x2aea3de08590edc16202c7cd6b830c20526b24ce5192c35b86544ca9194e32a80d041b788ee07ba1a3ca08875810b80c4832489e90c105c207bf0f8f104020fc43003d8298a3230d3810d135666ac886b9ad035906b14d6090d9006c422002a00d3⟩,
⟨1335,0x6eaf6fdb2311604001e20e8068030410007903401840b0038,17,0x178d31b45dec7e116e321663f34bc90401171e2e6c35b1aa235146734d6e1ad8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<106 then (if page<53 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d49f60034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0x1040204040007f00fc01f403e007b00f401e403c007700ec01d403a007300e401c4038006f00dc01b4036006b00d401a4034006700ca0190031806200c2018002f805e00ba017002d805a00b2016002b805600aa014c029005100a0013c027004d0098012c0250048008e01180228044008601080208040 else 0x186030806080c0017e02f805e80bc017402e405c00b7020e02d405a00b3016402c405800eb015e02b805680ac015602a805480a8014e029805280a40146028805080a0013e027804e809c0136026804c8098012e025804a8094012602480488090011e0238046808c011602280448087010c02140420083)) else (if page<4 then 0x212042008201030204040406b010001fe03f807e80fc01f603e807c80f801ee03d807a80f401e603c807880f001de03b807680ec01d403a407380e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d501a8034806880d0019e033806680cc0196032806480c8018e031806280c4 else (if page<5 then 0x298052c0a501490290051c0a301450288050c0a10141028004fc09e813c027604e809c80e8026e04d409a0133026404c4098012f025c04b4096012b025404a40940127024c0494092012302440484090011f023c047408e011b0234046408c0117022c045408a011302240444088010f021c0434085810a else 0x31e06380c6818c031606280c48188030e06180c28184030606080c0818002fe05f80be017b02f405e40bc017702ec05d40ba017302e405c40b8016f02dc05b40b6016a02d205a00b3816602ca05900b1816202c205800af815e02ba05700ad815a02b205600ab815602aa05500a9815102a0053c0a7014d))) else (if page<9 then (if page<7 then 0x3a607480e881d0039e07380e681cc039607280e481c8038e07180e281c4038607080e081c0037e06f80de81bc037606e80dc81b8036e28840da81b4036606c80d881b0035e06b80d681ac035606a80d481a8034e06980d281a4034606880d081a0033e06780ce019a0330065c0cb0195032804d80c88190 else (if page<8 then 0x428084c10902110420083c107020d0418082c10502090410081c102820404060808100820003fe07f80fe81fc03f607e80fc81f803ee07d80fa01f303e407c40f8010603dc06480f681eb0c2807a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d4 else 0x4aa0950129825204a20940127824e049a0930125824a049209201238246048a091012182420482090011f823e047a08f011d823a047208e011b8236046a08d01198232046208c0117822d045808ac11502290450089c11302250448088c11102210440087c10f021d0438086c10d02190430085c10b0215)) else (if page<11 then (if page<10 then 0x52a0a50149829205220a40147828e051a0a30145828a05120a201438286050a0a10141828205020a0013f827e04fa09f013d827a04f209e013b827604ea09d0139827204e209c0137826e04da09b0135826a04d209a0133826604ca0990131826204c2098012f825e04ba097012d825a04b2096012b8256 else 0x5a80b4c16902d105a00b3c16702cd05980b2c16502c905900b1c16302c505880b0c16102c105800afc15f02bd05780aec0cc82ba05720ae015b82b6056a0ad015982b205620ac015782ae055a0ab015582aa05520aa015382a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296) else (if page<12 then 0x62a0c50189831106200c3c187030d06180c2c185030906100c1c183030506080c0c181030106000bfc17f02fd05f80bec17d02f905f00bdc17b010505ea0bd017982f205e20bc017782ee05da0bb017582ea05d20ba017302e505c80b8c17102e105c00b7c16f02dd05b80b6c16d02d905b00b5c16b02d5 else 0x6aa0d501a9835206a20d401a7834e069a0d301a5834a06920d201a38346068a0d101a1834206820d0019f833e067a0cf019d833a06720ce019b8336066a0cd0199833206620cc0197832e065a0cb0195832a06520ca01938326064a0c90191832206420c8018f831e063a0c7018d831a06320c6018b8316)))) else (if page<19 then (if page<16 then (if page<14 then 0x72a0e501c9839207220e401c7838e071a0e301c5838a07120e201c38386070a0e101c1838207020e001bf837e06fa0df01bd837a06f20de01bb837606ea0dd01b9837206e20dc01b7836e06da0db01b5836a06d20da01b3836606ca0d901b1836206c20d801af835e06ba0d701ad835a06b20d601ab8356 else (if page<15 then 0x7ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c307840f041e003bf077c0ef41de03bb07740ee41dc03b7076c0ed41da03b307640ec41d803af075c0eb41d603ab07520ea01d383a6074a0e901d183a207420e801cf839e073a0e701cd839a07320e601cb8396 else 0x832106020b8416082a1050209841208221040207840e081a1030205840a081210202038406080a1010201840208000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e107c00f7c1ef03dd07b80f6c1ed03d9)) else (if page<17 then 0x8b2116022b845608aa1150229845208a21140227844e089a1130225844a089211202238446088a111022184420882110021f843e087a10f021d843a087210e021b8436086a10d02198432086210c0217842e085a10b0215842a085210a02138426084a109021184220842108020f841e083a107020d841a else (if page<18 then 0x932126024b8496092a1250249849209221240247848e091a1230245848a091212202438486090a121024184820902120023f847e08fa11f023d847a08f211d823a847408e611c8238847008de11b8236846c08d611a8234846808ce119823287dd08c8118c09f046208c2118022f845e08ba117022d845a else 0x9b0135c26b04d509a8134c26904d109a0133c26704cd0996132826484c809c019c426384c6098a131026184c20982130025f84be097a12f025d84ba097212e025b84b6096a12d025984b2096212c025784ae095a12b025584aa095212a025384a6094a129025184a20942128024f849e093a127024d849a))) else (if page<22 then (if page<20 then 0xa3a147028d851a0a32146028b85160a2a145028985120a221440287850e0a1a1430285850a0a12142028385060a0a1410281850009fe13f827e84fc09f613e827c84f809ee13d827a84f409e613c827884f009de13b827604eb09d413a427404e709ca139027184e209c2137c26f04dd09b8136c26d04d9 else (if page<21 then 0xabc15742ae055b0ab415642ac123b0aae15582aa85540aa615482a885500a9e15382a6854c0a961528c4985490a90151c2a305440a8615082a085400a7e14f829e853c0a7614e829c85360a6a14d029985320a6214c0297852e0a5a14b0295852a0a5214a029385260a4a149029185220a42148028f851e else 0xb3e16782ce859c0b3616682cc85980b2e16582ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0e16182c285840b0616082c085800afe15f82be857c0af615e82bc85780aee15d82ba85740ae615c82b885700ade15b82b6056b0ad415a42b405670acc15942b205630ac415842b0055f)) else (if page<24 then (if page<23 then 0xbc0177c2ef05dd0bb8176c2ed05d90bb017582ea85d40ba617482e885d00b9e17382e685cc0b9617282e485c80b8e17182e285c40b8617082e085c00b7e16f82de85bc0b7616e82dc85b80b6e16d82da85b40b6616c82d885b00b5e16b82d685ac0b5616a82d485a80b4e16982d285a40b4616882d085a0 else 0xc4c189431206230c441884310061f0c3c187430e061b0c34186430c06170c2c185430986120c221840307860e0c1a1830305860a0c12181c30306050c0818002ff85fe0bfa17f039405fb0bf217dc2fb05f50be817cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e1) else (if page<25 then 0xcd219a033386660cc8198c33106610cc0197c32f065d0624197032d865a0cb2196032b86540ca61944328064f0c9c1934326064b0c94192432406470c8c191432206430c841904320063f0c7c18f431e063b0c7418e431c06370c6c18d431a06330c6418c4318062f0c5c18b4316062b0c5418a43140627 else 0xd541aa435406a70d4c1a9435206a30d441a84350069f0d3c1a7434e069b0d341a6434c06970d2c1a5434a06930d241a44348068f0d1c1a345c8068c0d161a2834486880d0e1a1834286840d061a0834086800cfe19f833e867c0cf619e833c86780cee19d833a86740ce619c8338066f0cdc19b4336066a))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then 0xdda1bb037586ea0dd21ba037386e60dca1b9037186e20dc21b8036f86de0dba1b7036d86da0db21b6036b86d60daa1b5036986d20da21b4036786ce0d9a1b3036586ca0d921b1c36286c40d861b0836086c00d7e1af835e86bc0d761ae835c86b80d6e1ad435a06b30d641ac435806af0d5c1ab435606ab else (if page<28 then 0xe5c1cb4396072b0e541ca439387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a0e321c6038b87160e2a1c5038987120e221c40387870e0e1a1c30385870a0e121c2038387060e0a1c1038187020e021c0037f86fe0dfa1bf037d86fa0df21be037b86f60dea1bd037986f20de21bc037786ee else 0xeda1db03b5876a0ed21da03b387660eca1d903b187620ec21d803af875e0eba1d703ad875a0eb21d603ab87560eaa1d503a987520ea21d403a7874e045c1d343a6074b0e941d243a407470e8c1d143a207430e841d043a0073f0e7c1cf439e073b0e741ce439c07370e6c1cd439a07330e641cc4398072f)) else (if page<30 then 0xf5e1eb83d687ac0f561ea83d487a80f4e1e983d287a40f461e883d087a00f3e1e783ce879c0f361e683cc87980f2c1e543ca07930f241e4042a078f0f1c1e343c6078b0f141e243c407860f0a1e103c187820f021e003bf877e0efa1df03bd877a0ef21de03bb87760eea1dd03b987720ee21dc03b7876e else (if page<31 then 0xfe21fc03f787ee0fda1fb03f587ea0fd21fa03f387e60fca1f903f187e20fc21f803ef87de0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c05b07d20fa21f403e787ce02d61f343e604ed0f941f243e407c70f8a1f103e187c20f821f003df87bd0f781ee83dc87b80f6e1ed83da87b40f661ec83d887b0 else 0x106a20d04198832106220c0417882e105a20b0415882a105220a041308251048208c41108211040207c40f081d1038206c40d08191030205c40a8814102620484088810101e2038406880c101620284040807100c201440208031004200440007ff0ffc1ff43fe07fb0ff41fe43fc07f60fea1fd03f987f2))) else (if page<35 then (if page<33 then 0x10ee21d843a887410e621c8438887010de21b8436886c10d621a8434886810ce2198432886410c62188430886010be217842e885c10b6216842c885810ae215842a885310a42144428084f109c2134426084b109421244240847108c2114422084310842104420083f107c20f441e083a107220e041b8836 else (if page<34 then 0x116e22d845a88b4116622c845888b0115e22b845688ac115622a845488a8114e229845288a41146228845088a0113e227844e889c1136226844c8898112e225844a8894112622484488890111e2238446888c111622284448888110e2218442888411062208440888010fe21f843e887c10f621e843c8878 else 0x11f423e447c08f711ec23d447a08f311e223c047788ee11da23b047588e911d0239c47308e511c82de447188e211c2238046f88dd11b8236c46d08d911b0235c46b08d511a8234c46908cf119c233446608cb0f2e232432b08c511a0202446201ec1186230846088c0117e22f845e88bc117622e845c88b8)) else (if page<37 then (if page<36 then 0x127624e849c8938126e24d849a8934126624c84988930125e24b8496892c125624a84948928124e2498492892412462488490091f123c247448e091b1234246448c0917122c245448a091312242444488090f121c2434486090b121424244840907120c241448209031204240448008ff11fc23f447e08fb else 0x12f825ec4bd097912f025dc4bb097512e825cc4b9097112e025bc4b7096d12d825ac4b5096912ce25984b2896412c625884b0896012be25784ae895c12b625684ac895812ae25584aa895412a625484a88950129e25384a6894c129625284a48948128e25184a28944128625084a08940127e24f849e893c) else (if page<38 then 0x137a26f04dd89ba137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a51348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c909911320263c4c7098d1318262c4c509891310261c4c309851308260c4c10981130025fc4bf097d else 0x13f227e04fb89f613ea27cc4f909f113e026e44f789ee13da27b04f5050113d227a04f389e613ca279089409e313c4278404409e013be11e04ef09dd13b8276c4ed09d913b0275c4eb09d513a8274c4e909d113a0273c4e709cd1398272c4e509c91390271c4e31265138a27104e189c2138227004df89be)))) else (if page<46 then (if page<42 then (if page<40 then 0x147628e851c8a38146e28d851a8a34146628c85188a30145e28b85168a2c145628a45140a27144c28945120a23200628885100a1f143c287450e0a1b1434286450c0a17142c285450a0a13142428445080a0f141c28345060a0b141428245040a07140c28145020a031404280450009ff13fc27f44fe09fa else (if page<41 then 0x14f629e853c8a7814ee29d853a8a7414e629c85388a7014de29b85368a6c14d629a85348a6814ce29985328a6414c629885308a6014be034c52e8a5c14b6296852c8a5814ae295852a8a5414a611dc5290a5114a0293c5270a4d1498292c5250a491490291c5230a451488290c5210a41148028f851e8a3c else 0x15762ae855c8ab8156e2ad855a8ab415662ac85588ab0155e2ab85a10aac15562aa85548aa8154e2a985528aa415462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a90151e2a385468a8c15162a285448a88150e2a185428a8415062a085408a8014fe29f853e8a7c)) else (if page<44 then (if page<43 then 0x15f42be457c0af715ec2bd457a0af315e42bc45780aef15dc2bb45760aeb15d42ba45740ae7036c2b945720ae315c42b845700adf15bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb15942b245640ac7158c2b145620ac315842b045600abf17b22af809c0abd else 0x16702cdc59b0b3516682ccc5990b3116602cbc5970b2d16582cac5950b2916502c9c5930b2516482c8c591083b16422c8058f8b1e163a2c7058d8b1a16322c6058b8b16162a140858a0b1316242c445880b0f161c2c345860b0b16142c245840b07160c2c145820b0316042c045800aff15fc2bf457e0afb) else (if page<45 then 0x16fa2df05bd8b7a16f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab03d816a62d485a88b50169e2d305a58b4a16922d205a38b46168a2d105a18b4116802cfc59f0b3d16782cec59d0b39 else 0x17782eec5dd0bb917702edc5db0bb517682ecc5d9017d17622ec05d78bae175a2ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e7835b0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b910a6e10045c78b8e171a2e305c58b8a17122e205c38b86170a2e105c18b8217022e005bf8b7e))) else (if page<49 then (if page<47 then 0x17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f705ed8bda17b02f5c5eb0bd517a82f4c5e90bd117a02f3c5e70bcd17982f2c5e50bc917902f1c5e30bc517882f0c5e10bc117802efc5df0bbd else (if page<48 then 0x187c30f461e0c3b187430e461c0c37186c30d461a0c33186430c46180c2f185c30b46160c2b185430a46140c27184c30946120c23184430846100c1f183c307460e0c1b1834306460c0c17182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff else 0x18fc31f463e0c7b18f431e463c0c7718ec31d463a0c7318e431c46380c6f18dc31b46360c6b18d431a46340c6718cc31946320c6318c431846300c5f18bc317462e0c5b18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346260c4b189431246240c47188c31146220c43188431046200c3f)) else (if page<51 then (if page<50 then 0x197a32f065d8cba197232e065b8cb6196a32d06598cb219622d506580caf195c32b42730cac195632a86548ca8194e32986528ca4194632886508ca0193e327864e8c9c1936326864c8c98192e325864a8c94192632486480c8f191c32346460c8b191432246440c87190c32146420c83190432046400c7f else 0x19fc33f467e0cfb19f433e467c0cf719ec33d467a0cf319e433c46780cef19dc33b46760ceb19d433a46740ce719cc33946720ce319c433846700cdf19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346658cca199233206638cc6198a33106618cc21982330065f8cbe) else (if page<52 then 0x1a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d351a6834cc6990d311a6034bc6970d2d1a5634a86948d281a4e34986928d241a4634886908d201a3e347868e8d1c1a36346868c8d171a2c345468a0d131a2434446880d0f1a1c34346860d0b1a1434246840d071a0c34146820d031a0434046800cff else 0x1b0436046c00d7f1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d731ae435bc6b70d6d1ad835ac6b50d691ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab06c81aaa35506a98d521aa235406a78d4e1a9a352c6a50d491a90351c6a30d451a88350c6a10d41)))))) else (if page<79 then (if page<66 then (if page<59 then (if page<56 then (if page<54 then 0x1b8437046e00dbf1b7c36f46de0dbb1b7436e46dc0db71b6c36d46da0db31b6436c46d80daf1b5c36b46d60dab1b5436a46d40da71b4c36946d20da31b4436846d00d9f1b3c36746ce0d9b1b3436646cc0d971b2c36546ca0d931b2436446c80d8f1b1c36346c60d8b1b1436246c40d871b0c36146c20d83 else (if page<55 then 0x1c0438047000dff1bfc37f46fe0dfb1bf437e46fc0df71bec37d46fa0df31be437c46f80def1bdc37b46f60deb1bd437a46f40de71bcc37946f20de31bc437846f00ddf1bbc37746ee0ddb1bb437646ec0dd71bac37546ea0dd31ba437446e80dcf1b9c37346e60dcb1b9437246e40dc71b8c37146e20dc3 else 0x1c8439047200e3f1c7c38f471e0e3b1c7438e471c0e371c6c38d471a0e331c6438c47180e2f1c5c38b47160e2b1c5438a47140e271c4c38947120e231c4438847100e1f1c3c387070d8e1a1c32386070b8e161c2a385070980661c2438447080e0f1c1c38347060e0b1c1438247040e071c0c38147020e03)) else (if page<57 then 0x1d043a047400e7f1cfc39f473e0e7b1cf439e473c0e771cec39d473a0e731ce439c47380e6f1cdc39b47360e6b1cd439a47340e671ccc39947320e631cc439847300e5f1cbc397472e0e5b1cb4396472c0e571cac395472a0e531ca439447280e4f1c9c39347260e4b1c9439247240e471c8c39147220e43 else (if page<58 then 0x1d843b047600ebf1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d643ac47580eaf1d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e931d243a447480e8f1d1c3a347460e8b1d143a247440e871d0c3a147420e83 else 0x1e043c047800eff1dfc3bf477e0efb1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba47740ee71dcc3b947720ee31dc43b847700edf1dbc3b7476e0edb1db43b6476c0ed71dac3b5476a0ed31da43b447680ecf1d9c01247660ecb1d943b247640ec71d8c3b147620ec3))) else (if page<62 then (if page<60 then 0x1e883d0c7a10f41040c15b47a001521e7e3cf879e83c41e783cec79d0f391e703cd879a8f3103363cbc3018f2e1e583cac7950f291e503c987928f241e463c887908f201e3e3c7878e8f1c1e363c6878c8f181e2e3c5878a8f141e263c487888f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f03 else (if page<61 then 0x1f0a3e107c18f821f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1ed83dac7b50f691ed03d9c7b30f651ec83d8c7b10f611ec03d7c7af0f5d1eb83d6c7ad0f591eb03d5c7ab0f551ea83d4c7a90f511ea03d3c7a70f4d1e983d2c7a50f491e903d1c7a30f45 else 0x1f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa01f3e3e787ce0f9b1c3a2eac4f58f991f303e5c7cb0f95102c3e507c98f921f223e407c78f8e1f1a3e307c58f8a1f123e207c38f86)) else (if page<64 then (if page<63 then 0x200440048000fff1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f9001b00541fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc4 else 0x208641088209040207e40f881e903c207640e881c9038206e40d881a9034206640c88189030205e40b8816902c205640a88149028204e40988129024204640888109020203e407880e901c2036406480c1017202c405480a1013202440448080193201e4038806900c201640288049008200e40188029004) else (if page<65 then 0x210a421084190822102420083f907e20fa41f083d907a017641e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c0417c82e905c20b6416882c905820ae415882a905420a641488289050209e4138826904c209641288249048208e41188229044 else 0x218a431086190c22182430085f90be217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae215a42b085590aa215242a085390a6214a429085190a22142428084f909e213a427084d909a2132426084b9096212a4250849909221224240847908e211a4230845908a211242208439086)))) else (if page<72 then (if page<69 then (if page<67 then 0x220c441488211032204440488010ff21fc43f487e10fb21f443e487c10f721ec43d487a10f321e443c487810ef21da43b087590ea21d0439c87310e521c8438c87110e121c0437c86f10dd21b8436c86d10d921b0435c86b10d521a8434c86910d121a0433c26610ce219a433086590ca2192432086390c6 else (if page<68 then 0x228e45188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949127224c4494892112322444484890111f223c447488e111b2234446488c1117222c445488a111322244444888110f221c4434886110b221444248841107 else 0x230e46188c29184230646048c0117f22fc45f48be117b22f445e48bc117722ec45d48ba117322e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b010ee22be45788ae915c22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c229645288a49148)) else (if page<70 then 0x2390471c8e311c52388470c8e111c1238046fc8df11bd237846ec8dd11b9237046dc8db11b5236846cc8d911b1235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0233e46788ce919c233646688cc9197232c46540f79194232646488c89190231e46388c6918c231646288c49188 else (if page<71 then 0x240e4818902920424064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e023be47788ee91dc23b647688ec91d823ae47588ea924f23a8474c8e911d123a0473c8e711cd2398472c8e511c9 else 0x2490491c923124424864908920123f2b1c3b3491f123d247848e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228244e48989129224244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210241e4838906920c241648289049208))) else (if page<75 then (if page<73 then 0x25124a209439286250a4a10941928225024a0093f927e033a49f493e127b24f449e493c127724ec49d493a127224e249c0937159424da49b0935926a24d249a0933926624c8498c931126124c0497c92f125d24b8496c92d125924b0495c086125624aa4950929925224a24940927124d2498492c9251249 else (if page<74 then 0x25964b2896492c8258e4b1896292c425864b0896092c0257e4af895e92bc25764ae495c12b7256c4ad495a12b325644ac495812af255c4ab495592aa25524aa095392a6254a4a9095192a225424a8094f929e253a4a7094d929a25324a6094b9296252a4a50949929225224a40947928e251a4a30945928a else 0x261a4c309851309260e4c18982930426064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b3896692cc)) else (if page<77 then (if page<76 then 0x269a4d309a5934a26924d209a39346268a4d109a1934226824d0099f933e267a4cf099d933a26724ce099b9336266a4cd0999933226624cc0997932e265a4cb0995932a26524ca09939326264a4c90991932226424c8098f931e263a4c7098d931a26324c6098b9316262a4c50989931226224c40987930e else 0x271a4e309c5938a27124e209c39386270a4e109c1938227024e009bf937e26fa4df09bd937a26f24de09bb937626ea4dd09b9937226e24dc09b7936e16aa4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d749ae135a26b24d609ab935626aa4d509a9935226a24d409a7934e) else (if page<78 then 0x27984f2c9e513c927904f1c9e313c527884f0c9e113c127804efc9df13bd27784eec9dd13b927704edc9db13b527684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527480b9c9d193a227424e809cf939e273a4e709cd939a27324e609cb9396272a4e509c9939227224e409c7938e else 0x281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee27da4fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd))))) else (if page<92 then (if page<85 then (if page<82 then (if page<80 then 0x289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e else (if page<81 then 0x291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e else 0x299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e)) else (if page<83 then 0x2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce else (if page<84 then 0x2a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f else 0x2b2c5654ac915912b20563cac6158b2b145624ac415872b0c5614ac215832b045604ac0157e2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa89550))) else (if page<88 then (if page<86 then 0x2bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a22b425680acf959e2b3a5670acd81f52b345664acc1597 else (if page<87 then 0x2c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d7 else 0x2cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c1617)) else (if page<90 then (if page<89 then 0x2d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c1657 else 0x2daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af01d516bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c1697) else (if page<91 then 0x2e2c5c54b8a17132e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d6 else 0x2eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c64b8c1717)))) else (if page<99 then (if page<95 then (if page<93 then 0x2f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac9758 else (if page<94 then 0x2fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc9798 else 0x3030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d9)) else (if page<97 then (if page<96 then 0x30b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d1819 else 0x31366268c4c9898312e6258c4a989431246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187930f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d1859) else (if page<98 then 0x31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c else 0x32366468c8c9918322e6458c8a991432266448c889910321e6438c86990c32166428c849908320e6418c82990432066408c80990031fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc))) else (if page<102 then (if page<100 then 0x32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6994c32966528ca49948328e6518ca2994432866508ca09940327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c else (if page<101 then 0x33366668ccc9998332e6658cca999433266648cc89990331e6638cc6998c33166628cc49988330e6618cc2998433066608cc0998032fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c else 0x33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999c)) else (if page<104 then (if page<103 then 0x3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd else 0x34b8696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a453488690cd211a41348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d) else (if page<105 then 0x35386a6cd4d1a9935306a5cd4b1a9535286a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7134e069bcd371a6d34d869acd351a6934d0699cd331a6534c8698cd311a6134c0697cd2f1a5d else 0x35b86b6cd6d1ad935b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd35986b2cd651ac935906b1cd631ac535886b0cd611ac135806afcd5f1abd35786aecd5d1ab935706adcd5b1ab535686accd591ab135606abcd571aad35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6592 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6656 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6720 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6784) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6877, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank65915) j)) : ∀ i<6784, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
