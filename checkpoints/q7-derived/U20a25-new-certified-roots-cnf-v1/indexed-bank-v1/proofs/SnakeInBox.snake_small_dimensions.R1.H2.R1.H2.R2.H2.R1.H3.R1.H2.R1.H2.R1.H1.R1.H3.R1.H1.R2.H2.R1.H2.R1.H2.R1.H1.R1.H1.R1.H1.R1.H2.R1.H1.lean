import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
    let pair : Nat × Nat := if page<106 then (if page<53 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then (0x2f32ff55018b100807320f090203c4041c19040303c8041c09100c06022f8501eb04400c307f090107201f0c0303c0082418040301e32d2f32fb0208018620090809160c0303c008291304032d32cf020238446012020807290c04019d5b2eab02bb552b4020080501c3041910040432de0266670205030708080a0401f630b61a1601901a160f11090601f630e601c0160a09070f0803019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d0704043a01f40c01900e380a0709030a0402e933c6710704040801020c0a031b02a201d920010f040b0803048632a9640a0c0614070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050303b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d060301b55b34ed1112130b0d080302bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c030905011868601807090305073f01050c01308801841f1805010218215f210711040e0137a401025b200183051305020402040300,594) else (if page<2 then (0x19d31a801e802080707090f09031c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e070301cf140d030531b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf051c010e11300b0236d7032404282506023484671040392f060333c609073048070a070b0d120e0c0304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a40200704028f01cc31d21d192a06082f2011100c0301cc30b6301f30102110300f050410080e03715b30e61f30102140200907180c0203b1030809270503070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d03150702018732e718686018070908072e130c02028d432eac02eb064238080f111f0b03019c31e128561107020f08210a0401c0201807040302b3019f2139040402b301c0201906050336e31c031127020211080231880c2f202040201118090301f731b50c100102030801102003020509020c10301f1110081003051a00,592) else (0x28f2d33c60c0401a10604378a09200304180d04081d0b060301b632f5306e3a0504019f2138030433b101b7071921050401c020020501c11f18030430a402d93010130608104801070808070e0301e118060303338d03d8380319010408080231881f1c044505052fa801e01c0309080b25245729070c0201872d02a52d32a8045c350803378a010603c0010603bc042510040331863b040801991c0c07032ed803ae04184204020810020a0b0301c13b03030402ae0201e01a020109030c0901049d31d920201155030117100a02049d43319620206603011707090b0c0101c020100f04030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f10040336a04338040117070c080208010231c604172107018806032d01f931a20f10091c011b013f4f0c033c01031c01030c01032f8502b301e11e080408070136e6052b1421050203db2fb103a310542018070201bb061a24040333ad01cf111c03110602110e050c140b060332d104371907200325202217070d0d0231880180043d3b080c070230a40482120e15050333ad01cf111c03050401e32d339b0f090c010b204f200908100102090812021b02bb1601b119100f07035b33ab5b68031510140c090330fa01b60c36070901060809030a09080305039b3a080715030507080106010133d973450107071f0702049d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f05050900,604))) else (if page<4 then (0x5b01f72f8502b301801f192808032f8502b3018040202706023192743b1804042ffd01f90f09100f060432c51b03cd0214100807191f0a0236e605300f040336eb2b11031c050233fb300801c7040301af0848030301cf210b042005035a33de205137050434a601b730030401c027020431e121380718081807035b019d329b7c040401f83291473f040401b5019d32d8073811060301b5019d32df38030e060308130908040332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040402a338284f41050501c03008030401c1300707040336f22d0b04180502018732ff38019f09110e0821090331861f1c0401a11c0603019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a1708032f8502bb01c106191006036001900f0918200605262f2b3d1008081b06010502010f0e0302bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050333ac101001a1040501c0011f030501c10619030502e9019d32d11f110f07030710010e0c02019f1c44030334e8200204019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c030433cb01e01f0938011f0a162202011b030e0301e11c02041c0e1b010205033a03d61a02010c060201fc030309040201c11628030332c202e901bd022605032eef02b33d0183201f0603049d2ef003ac022a38031e080c050b00,563) else (if page<5 then (0x32f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f180106060204872f8503ea0c38050336f60c142404032d3488716c020a070c0803028e34e80722180304070237820c2c0202050236ff201803030114070101f931881f1c044537070402a5328804082f202907022f9002f8041f14240f1a08022f32d11c0e31030e070908083414280e0331884f350704311b21080331880180043706050631880180043c011f011b080302e933d0020c02e901cb32850608101f110f0a071008130e0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f08092208020601900a060107010612210a02318a01800858180a0602328a5d030117010207080201db100e01020304070201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090201b434bd0265020c360705048631d978010205073302010301230d0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201b901e0080f0508030930080a02623707071a1a02040121020f0c010201f72f8502b3206001870702319368184057050232f7080f41073f4907022d2f33f1026319060401a70a0707020f060334b30198020535b219010e040301e0100b0404032d32cf01806022050433d1700c060138060232d10180700c0606060301d709100f0533060231863b0410018c050333ef0f020634e24f01190f08300c050900,625) else (0x36e313090314050301bb140c240402000636eb3c0204038c0c350c03100602038c044106090c0602038c0441060e07060236da250335040303ad0403082d050301c708111c04033191247428251a0a070808030b0201bb061a22040301bb061f1d0218060133d160100309062f070236de241a03140916070101c0201c0304039538040612030315080131b8019f181804033001cf12120c30060201e0130c032d050232fd28580f2005032008781f040301b701050708090718082807022e2d33af01be061427070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b0090718081117080236d70711112e05032d33fb01b7030533fb420273040533f930018601300504182018030301c00120030410570a4f270a0e070334b3774903042d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a2003040187339d021c124e041b070a190b04019f30020501b718020533b101be11030501c00f1217040336de24190a12050304b52ebb03a62504182a021311100b0302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018090714050800,512)))) else (if page<9 then (if page<7 then (0x29059019d31e170030c21070f110b0230a302a34d4b2830060334970807110f050201c11e02042e33e77c0417050401ef010701bd2001b61a080712070301b5019d32b926013007030e090230a402f10179300503019d30f12030501f08191f062b0b0331d601ea6901af040402a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030432fd28580827050433df01f8020501c01f020501885b34ed0208070811080330fc019008292f050402850804032d050403860d010219060707052d33b1280201c60f2404110904048631d97b0507370208080302e9019d32e0091b0c07020107070b0202a301af301a040331a93001873a04042d33f901df12080624070132f2541008101f09170a0708230c0101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e0703028f2d33cf67090c0606090301130c0236da28020603a024020636fa081904060e1f0701318604374504082f202109022d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064005042f01f630df18010d1120050c073021210e0331850185241802021c0401170a02019d5b30e672020c2f180f0a0a0302eb33ec03300c0a07100802318a018040200f05035c02fd31d9780f19170a0e0903328a260e0c1711060432ff0f681107200b0607090a0236a1360707020a020306030218030301050109081b140104b53286041828171110011a0a0136de180c0c2c050201e32d31ab01ff0907311f180d0b202418050f00,641) else (if page<8 then (0x33d4371803032f8502b30180400f0503318c0180082f1008083c0801432d32900a1e37210702328908182f2108103b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e940412806022fac028c183f1811401808330a0131b87a060859050201f92f8503b337040303db31d45b09082f2a07023293441b12040233ce06084f040333ce010631b87a0640170a060231b86f0b0e1f3109070204872f8602e940040431b837202069013207012e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a93030081878080230b71b02ff4c0601080938090201f730cf0180103137060230a402cd0184010809182008022f853f02fc03053192740c2f1805032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a930302067060301f731b7382020110f211f110a0231f320700804021730e32837202011103f09044331d9021c1f061a0a072b0a0101805b150c030917070201b333c50f110f38042c080336e6240c14040236da301d0328050103ad30ce3017100801a0070201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f0702019d2f8602d3370709212027090331b8018037030432f003e70718040401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c050334e8070a072005021f01402830050332f003a641071424060304872ee903f6102005032f8502b301804017050331b80180400116050301b728081824050600,618) else (0x2602b31842040402f63d380952050101b42d5a2f338c08403d06510a01338e08085428050202ba33bd145324050236da180409035006012e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090133a31812025a18040849090136da15020433af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336e31309030805022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012806022d34b2042054111f070236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f1015033818070202e833f21c070403028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de010503941d07030336da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c010304040202349511020240050136e3080403040333d9770d060121060203a4180403113f06012ebb02a7287c0408100f30090233d23037030301cc31b850121806082f080331e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a018008381705025b02a531860180044209070332b206083809020c070201f92f8502b301804f083c050800,536))) else (if page<11 then (if page<10 then (0x2d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120102d24010280601050406220a0101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c0380601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111050102d75028060105040612100a014d0e25020502020f03100a02338c048a020f07050407050e0a011001d0100e04061001d01707010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120c030201de020e020d0504080210260201c601090608030d0f0b1024020206110031c204052801c3050104872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e1042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c070132f326020c670953070102b343020402db1b3d41040201b632fc20401822060232df02db1642281952050800,567) else (0x2eb33ef0c21160a0903130903019f28082104045b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f080332f70187170305348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080231a2183f0a072a2e170a1e0a0301c0011f18040401c021020507070a10170a1707080301c01722030401c0201801060f020808001e01030e0103060240030102a301c11e19072206013e01030e0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d06013801020801023e01031e01030e020803010401011e0102300103101002020e02020133fe1903050741060231a93001801030080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0c0335b10a130507300f0201070a0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070181060d00,486)) else (if page<12 then (0x2eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d01328a183f0a071102150801019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060201895b30fc02cd041a60031c090f290c0333d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e001170102041107012d32eb018e2f3b077f0807050d0f0c0101b22c040e050e060201c0201807040301e0180304030e060131bc03ee112c040f06045a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f040632f003e707110f181110080402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a10080e0220190b04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060131d902d2019718083006025b019d2f8603a32f3f060330e002cb20510f0729070230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d1003050302eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a060201895b30fc02cd1e064218031c073a0708090f010a290609060516070201c020100f0306060101ac29040803041d070230e601804020101404080800,641) else (0x36d70711020c020807122f0a0135a30e0119040536d70f0a0f08071907025c2d34a9780f09100807080a07280d01348701bf02080720060201e1170106051b0602029033cb7c072105052d33a95001a80711100f110f0a02039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c0030533ef071130040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b032d33a95001a807210f20080333ae297738040433ae2901882718050331bc03f02e11040435ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a70e23030501af30020607051c0f081106044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027030608018720110405180703020c0807070333d47a4a030401b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb01804020100602019d31911871373f07030707090b0235ab021c29371807060b15040e0c04019d2eea02a718670180040d0805192603020c07050418080a00,562))))) else (if page<19 then (if page<16 then (if page<14 then (0x34a601af112718050333fe3a020401c0270a030401b70930010e050334a601af1127110504019d31a901af08092e0a0718090201f00807030213060235901d04387f0702180f090201b70c1e1e0807060131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad020408470502180840030138082003012d31f11302b4110f121806080a5e0c03400103041c0240203e021e080101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e0301083802022018020230100202300103100808030101c0201008070501400103200206030120100f0184040501328c010531b101051008473f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070133fe10090f040301e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d050232f701940f0c050c30080800,465) else (if page<15 then (0x30010122010101801d020110010101fc03040e040101e01e01090b050120100f060401040101020b02002ef002d13207230204081f17024e0c0132dc50301f280502038320181f160a080702019f2f8503b32721073f070103860d010202333007012c018934a00f1120480809070917100d02328a08171820070927080131f3120e78040201f9010d010918160a080231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c027203040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f080101af121e120e051a07013192740c1f103106032d35a101060701090f090f07030710160f0133fe100711040333fe170a0730050201e0130507052b060204b531a51c0401851728070230a403e3380710050201c0012e030432f004b7020536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f06012f8602b27709404406024330df7a064f1101170803049d329c06084304110107100c0b0201c12e0907040301e0010e090106050a080131d902d201971838050233ef0f190f191f070a0800,512) else (0x2d32cf0180700c060603018060100f04040180601c0305018070020601e0100c0303063807015b2c01f930d6303b18110807090f0a260b021003351301048631d908420234060c2513220b0134b02403641009020405170a0236e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad010603a5010603a00106039d01060398300c03091806015a5b02a52ed801a20a01822b1008182209050a261920081302542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060130e11c02d2019f031a1c03040d0a0133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d06032d30db1f1c04019c21070331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050401d101f93f0a0710060401eb021804140403070301e11b010204033501f901e0030702fb5e020702ae01aa1c0218021a0201090a0201fc0303060402048731e304253741080408090101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090101c020100f03020c070036c6010134e3010133b0010132bd010104a6010104920b0200,550))) else (if page<17 then (0x2b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010907022f864503c7041a010306080201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf7e026b0617070233d1600b120b0502027e6010020d0603018060100c03050302bd60120a020109380c0900,429) else (if page<18 then (0x34e7030840301f11070131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b04032ef002ca2028180713070403bb0a68030301c0201f03020c06011731c2202066200b070131e110019903022eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f09040231cc200f091a6a060301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e02400301018001032001031001030208020201f00f043804014001021001020220020108010201bd4101180401201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702451731e202087d290702202002022d31fd019f411e0109670803028e1731b10a0707020f12111e01580d03201e020230010332ac01c03f0a07110603100e020f04000180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109380e0800,434) else (0x379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902120e0a18040302060202040408030131881c030c0c0420090f220a042fa801e01c03110407090f0818031f46290f022c015a30fd02ae1c01020d0f1107080302010d020309190b1c4018032d2eda6901c53e1d1012071117480808070f0101bd12111f0905060101bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4002020382200b02137906012f8501bb01af141d280602318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac02f06a03022eac03ad022b040203ad020c1f6105012eef02ea404604022eef03aa083e4b050101e0100f03023c060101e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a27050132ae01801f08194808200801038a10086f0c050301c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd09681804023381107613040201c0300f030301c0350204020a02290a09060201c03f03020418100700,570)))) else (if page<22 then (if page<20 then (0x32fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e05032c015a33c902018308090e11190b024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e0908050259019d31a9357a3f02080709020206020201c0300b030304041803012fe13001c0030c09180f0910085f1009170f0136f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090232bd61020c09085a061f0504380c0232bb7010124e1f09013709020180600718051329070202ff2d2eac02cf0c10601f07201a0b026e2f8502bb6858050402a132200717014f20080302a5328604480f09081008026001900f091f1a0f070233fe21020536ef180f180403309f01a90f300a0e060330b61801a83f0a0806090f090132dc01af180f0a11060240010320020e030132d05c643e0d0501338b394744040201c00f3003061b0602019d31913001900f28080a1a090230df03d10408070c060236eb3c03090705022004020202a5328a480f0504081003090202e933c618103f0a1701020c110b00,523) else (if page<21 then (0x13038c0502160204122b0902328f201030061d02051e090236d70916091705040107170a0231a76977201005025e04018d01f807112a02040f0503080d0201e32d34c7071148060360019b04221621060302a7280198281705040810070a024028170505180605080101be1d021c010207070201c02018070302140700368f0101018001012ed41c038a5060050104892fd901c91f0c05070f1a19270b0202eb2fda1b5101fc0254070502eb2fda1b02cd0202523709084f0b011b02d1018903031b03d1092004021b02d10199030333ab226d03030204670303018730eb02b0030730ff01f00f09384f06031b03cc021c04031010020233c61f09170a181816110f400b012f8501eb01e01f090306070220010310023e03012001031004020202023c03012c5b32ff01cf08090e1108025b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080102bd32ee0e01210f090807091a2520052b0f0132ac245b20081949070231f06f1009170a26070133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390070920110600,510) else (0x1e0101100101380802013288018302023c0102040415030001872d0187019e2d5b2fce01af490722730c0132ef01020c2120101a12140803410d01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d4010503a10105039637020432fc7d033404045e019101f807050c2c070407061b1c040401c304021804050336d703091820010314080236e3390301130502039535030404040395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a090507025e04038c0736040f0203100a0132ac245c5f081a070107100a020c3303020202020608040c3303020406020c040c0a010711070903110c1b080201bb06020601c0011f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080301e00b0218041405070333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070131860180041b221a0522080201c0201c0303060601028e34cc1c07162b05140800,498))) else (if page<24 then (if page<23 then (0x4c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070235901b7e07071a1a07080301804d022f04044001883601051c1e060418600b05018040380601051c07014201b60711012906010e0902754b0d280a050108080232f11b03d2123007071308010180403803040180413707040301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080102861e1f090f19100f0a27220b0401a320020532e102c901881e040501c1021d1e040336fc1d030417050336fc010701be1d030912050301bd12110f0f0109070101c0201e030403aa1d030912010504080132f901b221030334e807221807031607000180010131d21603071007080a0802041c027204016001010801020440020128010124150200,459) else (0x1b52eef02f210694806012eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f807020512060103020c300701018633ac2b0907150308070307100f0901262029120133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f0602018931d802d91018080a07100f09010f17260a100233d6084f07091906012f85028b43250b370e083f0306080c0230fa5f2020213f0a0718090131d802d91018080b0610190f173008110e0130a303a317086110060104872f88029c0f100818030620070a26410e02049d31d92020660504048731a40e11200a0707091907071e1d030417110230fa01a20204183f0a070402bd019d2e31a604020609010603021b300a262009010710150203da2d2eda02ca031c091710120f09091e0e055d2c018701ca2f8702ca01021c18081008190909021c120502ca1f09170a180f0909020c1030080808100131de744c0f070a10080709014c1b01070f0131e120018503023288010431db047c030231df40037a040340107302040501329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020238082003010180010340010308041c170400,601)) else (if page<25 then (0x10010230a402db01c0030335bc03072a040330fe03d2410807050232c401e70a08061006010830481f07120f070132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f030331ba0f3009011f12450803202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e082104025b595b01f630db04180e0110201107091926201104338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f111008022f8602a3101c018b1d2b0907090101804f260a05130602028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d011907002f851a02d0091b01a506012f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c040230a3038a02022505022eef03902303022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a201004022f8501b301c01709220579080131fb18087104012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f27948180700,522) else (0x1337490704020233cf019e030334d8010432d4516e03035b34ce020433e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c03015b30fc02f1423e01053b080101f80106121e0502348101042f33d4019a03032001030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040233ef0708090720060234c2087803030851271f040232f70187161a0402590e2003035832f7018718040302ea33bc1f310718060234b377221628050132be0e0377392706012ef003a33737040232ac01b0103f030202210801329118020333ae0612030333b80e6f0302400102082002012f8602b201c10e111f0601348818103060050334ab08701f2a050201ff050d1e12050201a0070a0720050331b2018d0208291d060301cd30c0722d1031100f09012c1a0c0330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020134a2202001801018060102bd2f6f2f8502ca081801b108022f85028b01c0013e11060201e35b32ac403f030e070306010702060907102f0304020817170133ef071f31040201872d31bc03a648381810190900,496)))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then (0x3f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801018040201c030501403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c0202030102b001c00204018040201e04024331dc020431df40020431bc207d030301c0201c0303200c020e02011b070004b1010101c0201c030181050136dd1c02011130060134d4350321040136dd010503920105038f0105038b3c030918050131b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e031b03031a080033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805010232cf01f807110e06025a33d77908100741070134af1301870302028e2f32f5306f05025a33864050040233c60e32480818060202bd32fc102a070719090e09170b022f33f10273040332f94d450303180840190400,462) else (if page<28 then (0x1c03f1468040230e203ee11074205020180601f060b310602338f6030072a0502038d0242030436d8023f03041806022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090101e01c03030e050201e01f020501fc0303060830060101f731b7018024040103ac31b8180f300703070709080809501b0f0130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b027105022ef002ca2047080a690702019d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a2020061b0700,475) else (0x1061e1d030418070136da221d030913060132ee10317f050c060235ad019d020635ab0201801b20050408080201c01f20050401071108011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f0303202002030132bd6f20044d1f093808025a012c32bb60030c1018080a07130c0a071f09023614020180601f090906290702019d319101804048050401c03f06030810011f080032b201023287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01e01050438060101e01f020501fe0105040830060102ff31c2290807090f0a3f2a0a0133ac067d1f040102eb1b021c041f030914090101c03f020501fe0105040810060134b1100f0301039023084f20031e07000180010134e801031c0440030103f0010220010304023e030134d66b0407390501200103040838030120010304100202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f0701028b01c718201113060131ce01bd0a4651121107011010020101cf102003150c06012020040301018061021c030638070230c0745b111f090126061a21030c0104ac021d0300,511))) else (if page<30 then (0x34b8757c3f040535b03b450a30050535af010734b07d0207359815019b030634a5047720040601c31c2003052d35ad018b0918030c030609030180403f05040401807f020601c03f020634a306087837050602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c03042d5b2d34a30201830830080433c9020c57382006043801c00106110f060536d806110708180a070335aa08380180040534a3060878370505070301c03f0604040303db30b201a21b2a170f0a073f090b0432e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d2e30e301a21e3f090107020e0b01019d319101804044040c0c080132d40180180711102f070230cd0199100f300a060301c10e3005050e090701308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030102043c0301200103020838030120010302100202040c020208083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d23070201fe0109052211060201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09015b2d5c30fd02ca020c0121140c3007110d24100201fe0105011e1a0a07024001030208020201ff0216062604181f0800,551) else (if page<31 then (0x180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101b543319742021c3007032d33e960220e0706020180601f0a080629070132d903fe0f030d06030909260a01018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c070135f760031c06031a070335f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a018008391f0502432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070132d67010120d182a07022f01cb2ed802b2181f200a07110e0a0e21210f0234eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e0505060202e933ad0a0f10121e270901170b0135f7630c10061d030a11090132e102c908018841050202e933c610121e38060230a102bb01802f18050330e60180430419050235af3c473804032d34e347030530060332c403a6043d071106045b2d31ba02e6031d2041070809270c0301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f300404338a256002019a1f2002030517030933200f0402a532860408400f090810200a00,649) else (0x2f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502432fdf01b7090f1101170708500b02712dfe03bb030332b20e020332860104329c020c03032eef03b30204329c060204328801050204084f04022f8602ca20291e080a070332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f030320202003010701090e02170181070202b1261903050c03140a030c09080803019d309101c046030770070234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c0202080810030113381070040233840847090847190721090002e9019d329118101860070132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f401107203909015f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f09013709010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c03060830200800,458)))) else (if page<35 then (if page<33 then (0x3a40106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060202cd3e050330050401b70a260a0e050231c2027701051c1d1108035c2d31ba01ef5001a8071130080a0301af12020501b70a300707050235aa1237030434c90f053408010605080101c0300807030224070001c03f0307040302ca4302043f03010607018f06010180010102d0182a0678050132fd40080b020c060232b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01018b01c018271805042704141809670601270414180a66060131c3302047040232b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020430a402f043030428082f030231e40718050c2d060203b101041028020231f0054a0a040340031518030726070203c401032540020120043c03010180080202040438030120100202020e0202040c0202080830030131d702f21e7a20210600,450) else (if page<34 then (0x32a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e010917060210010230080202020802013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f05027032a0043b0408500414090230100202300e0202380802023801030801f702051a082707030806020301030c21200127060036e1050a180623060136e1010603a20106039e010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e01014008020108040321019b05022d34a107111020018f07023c010238080202040425030033a74f0d071031060136da0c09030434e04d0190030536e30804032120240700,370) else (0x31db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090134aa07311921050232fc0110180805040808090e0b0332ee0e011007020f080a07080b0c0a0e023288380401050203190c015f0b0133c6225e0301348819210f50050131fa104148040101e15b7131f01008081031070809400d0101f008020506020703023c060130a402ca0e0a07090807081108080118273810012eac038a10563305015a33a026182f1029070101cb30a901c0032e303f07022d5901f731e9070702212f010a0c04250e0201f0080721040201f00f02050609020501f80703021c20060132fa310a1307045819080132fd4071030232911868030201b433c30c04590502019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa1076030232a302046d13050133b20971030337092051061206012eff01fc03070911210f0a025b0a0f0d0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510902420e1007500b0e070101e430fd02e92019170a0f1730090b0130e101c829060802021d080431fe01c828010e090315160a0a0201b402a631a2030b011018080a0708170a0e0702a63092019f102002080906170406071f200908110232e002ca0f1020110808100907071907220710021f20100819090e07020f08180b06080f0132cf30100183040233977902026f32aa205906050132d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c66e0c0204280600,625))) else (if page<37 then (if page<36 then (0x34d231780e0e0c21070235a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f40030208380202019d2f8603bb352a050230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130a402a3604f49050230e203e7070841050230a402a301af301905022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e05035b019d31a9382830302e0307070b014330e570503807051b1424120b02400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e70502041607056c0a0133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080132ec3f0604170f0267080130bc018801b1470a1e60280800,466) else (0x33f6010334b301045d34b1020433d701040377020301b633a54f10040234b3010433cf087e030335aa070903022d35b0020334d8010333fe010331d90187020334dd018202030134a93057040308010335b1010434a901860108040233a102913058040301e334ce090740050110010308023e030131aa2d2801c80f1908071928010e10033d0f0110010308043c030132ac018047183805012ef003bb0a0d1e32060133ef0106018732cf01f80711050433cf08701008070731080134af020c6407070218080235a307070c0e2f060135a30721012e05012d35b8020301e334de020334860103358c010433d70187020332a013029d0f2103130a47090310010335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee0830040233d41f180303308803ee081020050235aa08091017050233cf0801800f180818070135a301020c082b02130801319c435f0302400102081002015c2d33a90180780a023c080201b632f134480721060333cb04086a061018200f09015c2d33f82b02047807420902018d01f90608090e2307022d33a901f80721050301f807120f210e290700,448)) else (if page<38 then (0x31d76b3f030232c2132c030232c2142b0c0401338a01044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e3584080187040233a75f020235b2721d030235d3010334d01040290400,402) else (0x31ff01f00f0918030617080101811e213f040234a5021b682117060201ff030607040401ff030904110f060230e601802f14040811070103db31d260063720050c080101f730e1019f0838110f092e0a0a012f86028a019f08191f29070232f37c0708091818070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607020180403f03020408070131f32071030232840f280742050232e15201ff212136103a080235aa080801b0040335ad023c7f04034330b701a2021c050431907f200819050431905f202011100604432fdf58682001170711080a0430b85868170a1e1101073f0a03018041023c040331cf20200a0707220f3709030e0901090e0f0a0702319001a20e03061730e301a20608103f0505090234a7010901882d34a3027c07080918180107300d00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a200602070132d7780870081004171d012f0b003390010232d301024332d102024332cf0180030101f00e010938050101f00f020401fe01091820050132be02087d0c2e0600,500))))) else (if page<46 then (if page<42 then (if page<40 then (0x4004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050101800103400808030134a220204838050302be019d31d00f1019070901260a0e1907180a100201895b01f62eea1d02ca1f201819090e07191e040631120031bb0304080903110c0801900a0131c2310f0189040131f3120e78040133d0381921570501018858338e1040115007012d592d32ab018f1008490804339f1d1040110f09070201f00f03020438060132ac018047183105012d32ab01ff1809170a370f210a025b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c0780843041906011b01db762b4f0f03062117300b00,564) else (if page<41 then (0x36f8010503ad04020436fa021d030336fc100d030905012d33eb018d02200e3b07080201804f20030501805f10090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a303902b030330a303a3020418181f0302019d018831b0030431fa17101018050233c6221540040110043c03011008020202060202040438030102ca1f20192f1137070131c201890f30040130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a030203d9010502bc019d31e1486705022fa002ba35030205175f080235ba48184f040230a303a322030333c6180a4504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f0303180a1503031030020231f201d429020c0c24070201bb440908101b060234ac350505174817100801018001030e161a020e05010180040c310400,444) else (0x1c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f070710050302b803152a040501cb38071704043c01071e21070704053f070304090712070201b7182603057a01b71b230a050401b718290601210f07020280080907200a26070302ca0102070213200a071f0a0333c90f10200a0707180803019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1308031e2005050707090a0e01510b0101b52d31a402a4400a070721010e02410d0101e333d61009170a260a0f083a0b01018733d0050c310707220610102b0c0131f006030f2907392a080133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a100a030302040105020a060a090305040105020a060109560a02071127030205070722470a023e01b70a07070907120e1110180a0d01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c0309191d0309320800,540))) else (if page<44 then (if page<43 then (0x35a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e070204010201fe01061b031d0304080130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c0600206348818103069050333d401f807111020060201f8030413020a02041c0902018933a901f807110718070333a90188700709180f11080235ab027c07110d1d030301370b0004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f07020a01b63f0306010707053f0302040105020a060a0a0231b601f509060c070960080131b601c03828015f060102b2232005110603070a560a0102e70707070310060302cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c038020630ca02bd0e0208070b0601052b0b024201b60711111f01111f0902019d31d10e01090718081809190b02018701a60f08200a07070a1851360c00,560) else (0x368036110b1f0501039803041f0404039807051a040401f807070a070702041d090135aa2020483005022d33a901f80721050333d473071110050301ff050d0f0f0502338649781f0a0e12070132f95506570402338c42061f38050271308901a2020c100f07032d33a3019d180b070710010e0a080e300e025b01870233c90185080927080232f301830810200502348201a90f1009080f050401071027191f0f0201fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d060201ff0e0a0c040303db30bf01910e011009080f09010710271905100333ef01021f02011a0702048731d0031c180818180a0904308845045501b0260a14040708070a070902060704062f150334a20f31482105032d33a901ff080404348821780e011906035c2d33a901807818060434a24048030535a3010633ab01072d33a901f807110504019907070a040433ab01ff020633d801857a080910060334a57e07130e050334bf29080711070a26080433cd018318090403048731d001021c1112071708070a27080e0301e332cf018078180e0217080234a50185180a160502018d01f801060809121508023485018006731e0c14070233e60810311807111413090235aa1818030333e76007190611060335a307020535a406210f040301ff081a0e080a0601400103083802023e010335aa400a3e1127020808015c31d701f00305060109182030220c035c32c9018606730e031020090236d802041e04035d2d34a02020410f161d0902420180360710020f1a080201fe01110d0a19060201fe011117081107070135aa1030481e1d0205080131d94e0201fa020518071e021d2b0c0435901b027c0e013604370900,631)) else (if page<45 then (0x1e332cf7a027c07110e110902019d07031e040301ff03110d040334b201800870100f07020f110a0132a4200180410f0f050c080103f17130cd3c1818103f0909015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a070180090140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b30f0840040334b3171030194906012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030132f102047818050235ad020183030335aa1030030435aa202048040302ca1f20192f050335ad018104113105010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134a2103069040234ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b072106022d35a4060819050201fb04080910050208105a06200806025b33cf0f2020292607035b32cf01f807110e02210801080103022002021010020201f80711070a050201f80304210120370700,508) else (0x329b0e67030202f033105704024040020238080201018002060301040101019d31de7a3f0139060032c63007290710210a4e090131bf0450280a3e060131f501880f084019070938090131f501882848071031070132c43b02ac030c10200a07102007110d0235af7c07030e050201f80703020c050231d9780d030301f807060b30050101cb30d90180302028070513290a0133a748071f040233ef07031504035a34c9020633ef0106018732cf01f80711070722080130a102b301800838050201f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030435af7c07030435a30106110403339e3111710e050301f80705030401ff03020c040301ff060b0303018831bd1b02ce2c08381808090a0333ab01f8070a0710060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a307080b0e050201ff030e030d05022d5b31f702ac0f09180f4109062d5b32b301ff0918203007090535a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07110e02200a0131b801800839040201f807050c040335802d0183030501fb04080911050234a24048030401f9020421040318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073005020199071020040233ef071f1111380600,529)))) else (if page<49 then (if page<47 then (0x2eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206014c0311110b01020909090101fe011110031a0607016a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b070235a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101807c03030301807e020401fc02012120050131ba081870091816070132ca02022013050131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e0370918085106070102bf32f07c010c0233043a090001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020030101ff0c101414390600,512) else (if page<48 then (0x1f090f08030e1f0a27090201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010102043c030103f001020404380301040c02020808300301019d329b096c040230a103a20266040240400202023e023f040001fe01050408050201fe010c053005015b32c8018e2226280106030d2b0b0135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c11070134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005015b31d902c901880339060138010132df02ce0183030e2b0601404002023c040201018001034002023d040034a2202047010203033509012f33ff0184067203030e080235af7c06030401fc0303060830060101e233cd7c0f0b0525070135ab0f09100807080a07100f11070d0301fc0303011d050201fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc0311130419060101895b33d70f090f0811100f11080602140602183c1300,533) else (0x1df20030204087007010503042d3034018c0c0309030b11080908026e12012ed44202a50f4805023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b08022ed402e70f410704650701030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b07050401fd0f3005020218070201c03f030e04035d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b126190a040426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040207029d071f19071a070330f301f92620040501993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906124e0801019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a07091809031f05020a0f070a110e0901470c01019d2fd502023801c003041f021e020711263a100132a7102831040101ff0302040830060110070220071107120e10290b012ed44302b34828202107010110071108032d0a2720400b00,613))) else (if page<51 then (if page<50 then (0x18732cf01ff11070719070130850386202048050234cc0c0c0c040235af7d0c120818060133d40104318a018008380402318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c030534881d018303045c32fc0185730705042d33a901f9030533d801857406040435ab027e0511050333d77106090805032d33a901f8070a0710070201990711020e050233cd7c0715040334a77c07070e0c17070101fb0411030301ff05030911050234b3010501e332cf018602772101160801318a0180082f040334cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070135af01891203035d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f0c060102ea0408090d0b0303092110440c022d32ab335301ff0513095710250b0c0134a50678071818060233ef071f030333d10197071104022f8502b3018040040334a506780e040434a70183071a040301ff0503190f050201f90611110e08060134b21001800303104828101807060133ef0711101106410700048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e06022fac02b31020090503020b0109180f0306080301c03f0302040870400800,512) else (0x31a937290707090602080870030140200202021e0202041c0202081802021010600301202858030132f93d180657050101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810493f06015b34b60864023e06012d018834a906010907110f0a07101f0d0333b56b01be0601100b02130505051c060906033d120103105f04040202023c030134a30e6f08040202060202040438030135d806185f0937060135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d35aa0302033006012f33ff018a7503010d2b080103d931d95047040235d80677030331cd02830816401a200702021e0202041c0202318a018008170403081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f3039070201b45b31e701e008170602030630100f031e0f0201b630a102db2750050301e4319f0426021c2001d00f091718091f0819100233cd0c2f410711081f08012d31bc6f01fb04211750131d0a0135ab0f09100807080a07100f11071d0e0201fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f06022e33fb081006591116080234d011070719410600,536)) else (if page<52 then (0x338620403906050132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800404030110100202100e0202180802022d328402a7080642570703180103080103020602470400018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a463208022001020801020410020160200202700103101002027c0408030133f006021d11050210100202100c020218010308080202180103080103040404030101d127020301e010080403050120020245040007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c70410400,371) else (0x1f801061111050201f80712060a050220010308020e03013680361c0d04012001030804020233e9630c19030c06011b02cc02018c04031b02d10189030331d86b01ff063b072807031b03cc020c04031b03d109200402081802021b02d1019903031b03cc021c0403101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e40080131a701e00e0a37120602338e092807090f0a070201b5338c290807090f03073f0a0132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07013384403703032f338c092807090f0a1509034031060228050135e2202f090721060101f008020506020703021c060134a2030c10091709010e0a1827180d013393014039090f060133964045030201e0180703040612060103020c480800,448))))))) else (if page<79 then (if page<66 then (if page<59 then (if page<56 then (if page<54 then (0x33fa010433cd027e03022d31bb01e01f0603083052024c0b0001800101181b02d1018d22050104010202100201602004030101f00c030301701002020c0202030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020331d90801870302019d31d9503f04025b01b333c6030434aa50221d040235d301032d35a8020333f6010331e177020331d9502f10040232f50878030335b250300f040233cf06027e040335aa0104038c010432fd284f0709050235db01032d35b0020333fe010333cf010432f50187020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820060110010308021e030110010308041c030134b177070207051b070130fc02d813483f050234f901032f33d47a030302eb2542200402101002021808020233d1010401e333cf019e030333d413018603035b34ce020433e7671f030335bf010434e801045b34e60204348e010433cf0197020434da3037070110490700,374) else (if page<55 then (0x35af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f410116200802601c020210100202700103100c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070132ad1802e5083875060101db150c03031d060301e7090c0309171c070231fa0201de100216270703031107150309081f0c450a012d31cf4001a01c0606181c090202b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c300a025b33c7030c090c0606030c1124400d0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd02300601181b03d1030218038666030230b71b02ea1057050230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183024c0600,548) else (0x3af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101f30d0304020801090c1f0203480d016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e0601380a070201f00e01054102390701020c090a0f0247380801018633a3200807110807220f2a0b0101f00e0109184e060003b20102039a010202fd01021c01030c040180030110027e0301200103100878030120010310400202083840030101ad4f032e04010c042003011001030408184d0400,391))) else (if page<57 then (0x38d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d0302349901850202349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c022f33c80d0a0707020f080302010a0809010216260b1402329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e70180020432b601910f10090f290f0a27060402540e000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a001020180010320020e0301018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f03020408500800,436) else (if page<58 then (0x5b34ce020433f6010433d47a18070159060032e102c9107821050134a22068041d050101f807030e1005012ef01b018801a70f31181020180a0201ff030509070958070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722070106022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f302018003010187328101e007090b04413409012f33e60810311f25540800,398) else (0x34cc0103041c0403012001032eea03e7051902025d070035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e050131d940103604012eef1a02e120100f09012c090102022003011801012eac03a3102716050135af7c0f0c0a050130ff02c9206107180607011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f070108021e03010804020202021c030108100202020e0202040c10030130a403833037040260200202348101042f33d47a030302d83842030301895a5a32fc10290807220e0a0330120d030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d0180701590500,406)))) else (if page<62 then (if page<60 then (0x32b101be2317071106021f0302043807030e2809015b33c7180a0202030a04200a033818020301020b0a07090608010d0a0705040807120707220c020711070c0507111808035b34b00907090f08180306190b021f050c03071f0908010e0a18070301c10e0a070908072908044201ac0a07090807080a07070901180e0201021c091a10020c0102160b0231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f08031f05010b0f0a180e0803011e0a0737080a070201c10e020f0306100a0717010f090d0202b00e010907090f07055b319702b0011707050c080602b00e0a0709080729180903011e05020b150a10050a0901270d0134c20103135a26030118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0130fc02d31868040233950161030201e333ed01035e18060134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be181138050401e333e6090f08090107100f0a170c0232eb0e32030435a90f3149040301ff03020408050233de0968060210060135ca67070108090601045a20030335ca6e0c0204600600018001010404180301080810030103f1172ed902ea1f025e025f090001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b06026020045d0400,567) else (if page<61 then (0x33d01f0179040101e01f020603011107030204087009011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e00127040430070201e01f03060b2d060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e028030602b00e1109040430070302b00e1103060b060402b00e1109010a060401e01f0909022d060302b00e011009040b2908035001e0030b1109080f21013f0b010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060302b00e011009020d070401e01f090b042906030f02a10e030905070208220e030c0231e901e0280831050333c928080f0901071001023d0b010401dc041b0304020434043c0b0101e01f060338050301e01f060b040401ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a090201f91f06031a1e010936090101e007180c040501e01f0903082d0f070208090706400208310801011e09080f2106051f03020c121e0109082e0a0101a91f060b33112c600800,599) else (0x34e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c0402018833d7018003035d34b10c740a0264070031c2019802010386010202ea0180020120027e030102027c03012008020202060202040478030120100202020e0202040c020208087003010838020210304003011f20030204081109050306270c015b33c7031c03020c070b02011b0109080710025b33c7030d0f0503100803030f0c010905090126130101b534a5047720050102021c030135ab027b08040202060202040418030133c7031c18080a0e180a0f170b0102e9019d329118370502280102020e0202040c02020808106104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180600500,383))) else (if page<64 then (if page<63 then (0x20e026f04000180010104020e03010408080301040c046d040033d1010301e333cf08018704010180010102bd32fd020301e32b33a408285f0601019d31d93003032e01e033ac28203f0601019d32890f2030050133d70277030233a7010332d451020332fa2b4f10040108020e03010804020202020c030101e333cf0187030233cf050182030232fa2b5703020808020231d602d30828071039070302d12f8502d3080f08402107090235aa0104039407010804011004020202020469040002e9203a1f040102ca1f1907192f1168080001b733d4018c0301018001012d34a1070701090718110829200c0106021003010c010133d90180020234a90878080905010801020e020803010e010208080202060267030001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01010801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183640400,394) else (0x273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040101e333ce1079040134af020a0274050131c21f0169040130ff01f001132319013f08013591010335b1010433ce10020334b1094003025d34b8202039050135ba60020201e333de401920050101e333c71f200a0e180a080201e3328601cf3406080703060102070609170f0134a9087803025b34ba71030235c101045d31f102be0940050334b7202031040201e333e61808111f19070234af020f190719210f080901018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c03010404086f0400,458)) else (if page<65 then (0x32e1038b3e030232e1018a01c00f58081008080102020479040035b00102358701022d358502022f3583020234ab0102018934a902025b5b33cf030203ac31d90180030101b633cf067a040133cf12026c040101e333e60701035e060101895a33de0303015a33d6030431e00820030230fc02ea07011051060131a202a5030418180849080101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090131a202ac1818080a3f07015c2d5a33ca0c040527070307380c0134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e100801339520111012050235aa010b31d1070810181108100f0a0f780c0001800101020602770400018001012f3583067508050104020603012d31f502f0040609151b0802040102023e3c02040204070108020275040035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040101f72f8501b301cf11180726080108010104730200,455) else (0x28170a0710010613080101c020180711050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f0b080101c020100f040201c0201e0109050119072018040201c020100f040201c02018030301c030020401e01008070305010e012120071a07020186090001800181020031d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da20401705011b01b201bf110f0a100f0a0d7a0b000180010101e133ad0f04085c06011c03c908790400,502))))) else (if page<72 then (if page<69 then (if page<67 then (0x5b32af019f1f3a050402ac07180238050401c00137030401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a03041a0501040611030408030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f08070830080301910e011908070f0a1f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d050531dc01af140c070a06055a01f13f090810060401c00f120f0f0503019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e1221040402290705091308070302cb0f09180f09180f03060a020b0c2f0703041d040101870a0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e022032070135aa01020c0918202a08012eef039d022604012eef02da4008040201020235040435b9020205300b0423080101c0300807040201c0010538060121040102cb26190908101a07013f05050711061301860800,513) else (if page<68 then (0x1af121f030501af18191004041c140c0309040f07030304081005011f0c10030c0b0302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e010060501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f01990711100f11300802010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020632fb0108018801b60207019f0a3003050289010730a901087901c0020701b12e020807050301f10703042105020804030d090204251c09020a350505070709011709022f8501b301c01728110101870800,472) else (0x43401ac0c04040719080502ca1f090b0c0908100804018d01d6030709070307031902b120410404019d2eeb4a029c0f1008180919020c0c022d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f3005030702dc0205018d0401cb0424050331d0281703071e060301af121f0304180217030409100f08110504281703070717060302ac22370304080f041d040402d9082003050708090729050609100f110810060402e120070907050302ca20410304100f39030412200703040b1d100106050302ca49020501d70a1a04040302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a090633050330a202d91003150811070a090a0301e0031b0102070603038902081a0403050a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af18191004042207081804050110290807090f070332fa29080a0e10080703200b0507030503070801019f1031030501c020100f050501870700,501))) else (if page<70 then (0x1e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e06021b01a201af080a100f0704081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d9111819050436030c042d01f00e010907030203100e0607090f081105045b32f901c030040501b60a2e020805045b34a10f102009010707090301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d0604019d31df010907090f08070a100b036001900f09073106056001900f091820030d08030f05230305190f20030401913f0a03050707310307050504060e03042d34c0020807090f1907090f070201c31a020502a407110818050501bd0a160a18050302ca1f18080a07110703019f1038030401af1120030501102908040502ca1f200a07070a0703019f1e2a030501c02007170404251a05050710060401a8202307070709010e0902028809100f1905041c080c11130503019f1034100403141104080703090703019f241d10030c0a01870800,524) else (if page<71 then (0x2c9010602bd01061001b038030502cd010601e901061001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301c033020401b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e05042101fd020903130220051701060c0201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a070703029d08081512020902010301210c0201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e010905051902b13f03040a07030601090b025b32e001cf013306080703060102070d02060204110404050304030e1f060302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c020020505051008071118070401e10e0907040301d007021e021d0205080202a937040c0c0703020d01870a00,450) else (0x1c0031d031b050301c00f11070404241f0104170503019d2f872d5d01c03f090107100a03019d2f87018a01c0182706072d01b3019d2f8702ca0e29080a07070901180e010c10030503042c070232f002070509110703130a130b025b329001cf0711070e030f03090b025b32a9019d2008100b1e0804019f1e23031b010216080101c020020501d7091e010513060101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602029e1e0a0e121e06021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e050302d40e2a07050906032d32fb01c038040402c9070829040432a101df19030401c031020502d9210205073012030501cd01db02060e10019f3b070707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f02051008010612050402b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b301410709071201870800,501)))) else (if page<75 then (if page<73 then (0x319902d60208040402c81003050720060231f3018801b61a0807060408070d0b04110603018801b629020f050336030c045d01c0030b010202050703020303021309140331e801e10f2116020f07024f01b0220e12050301b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302b00e010907090f070402bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c110304030c0c092004080703070402a5030701c107073b04040a0e02080712060404029d0e010907180802080a0401f2010701c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070134aa0731030334aa071120040307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e230602080d100f2005030117020807081807035b32e001d03304020f07032d32f901df030501af300205029d030b01090718070501f0030c0907090f070502ab1802080a0e0208071907031f090101c0300807051d060131d10f0907090f0805020a0a04170720050406070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac019f1f11040401ac01be020f2f011801870800,511) else (if page<74 then (0x1c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a060301bb019609111f020f10010e0a02018d0401bc04120a04100b0902308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060134a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b07012d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b0603319902d6020807202201870800,539) else (0x2b30806011f2018070201c020100807050120040401890400328101d10f1003050741080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a080609060202b13f030e0703060702182703020c07050418090101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906045b02d02eac2302d005052f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050302c9010601bf1001b0102f050402b401071001b0102807090711080102c9102f030501a201b20e310e050502c42807030d050301c038020418070804290504029c3f030e100706031f1a0303091504030e0901380707070310010d08012e309902b133110705100c01880a00,542))) else (if page<77 then (if page<76 then (0x40010320010302b13c060510050304020e03010206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c0303063807010402a606022e02052e0801030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b24040d0501019f1c41030401c020020501c11f1c0309050201c0201f030401db2103030608060101c020100f040301cf1810080302018c07000201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c03011030020220100202380810030140040c030108380202200103081802021010020230010310080801890400,394) else (0x20010302040c0301040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001cf0e21040501b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e1605051f03020408121e070402ca0711101a011d0704019f1e2a17040401b9019126190306081001090a022d02bf043a04052d02bc07033705051902f302072d02df041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004030c044003012001031001030408020202063803012101ff0418051b02030e210a014001021001020420020101c00b10081c050108180201201010030101c020100f040101bb0c24060e018d0600,445)) else (if page<78 then (0x1b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f30030223060202d9170a1e04021018020230bc02be12030732fa0a0806020f2007032f8502f3270810050201fb04030d040240010320010301c0201908040202d92117030302d908180810050301bf1001c0171805041001b01028070907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050102a70c102010050f070202a70c103003020c030d090101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030120010310043c03014001021001020220020101c01f110f051d06010818020101fe01091b040240040c018f0400,496) else (0x5b34a40c0c041808030609020504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020402dc070920040101f0030c091b050301f30c0907141d060234a6040711090f08111f090140010310021e030140010310041c030101ff090310251b0601319802c927030308040321031806022fd81b4f01fd020903090c20130b0201e130be02e80f020f06027901e702080e0502400103019d31f62a0303100103019d32970908040233c907181819050331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100305029107090f04042f8502e3100305071907036c01c0030c042c06050191030b012107080a07100a0201c03f0505080f06020e2908030213090f080140010320020e0301050407200a1a0602030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c120a01910900,435)))))) else (if page<92 then (if page<85 then (if page<82 then (if page<80 then (0x2dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040202cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d12903032001031008020202060202040438030104080907140c3001910800,410) else (if page<81 then (0x1d71018110729060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f03020401980700200102080102024002011030020103c010020133b518080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a38060201bd061d031b0503241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e030402d61d02010912010504090102b70318071105030f02ab041404060b032d090201b70c1d180403100f1907030607070202cb2817032104030196080060010108010204400201103002012801012401011e01011001013808020140010304020603013c0102380802020404020102c4093309040202c841040301950500,413) else (0x2af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060120010201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a2003022018020202a8021e1d0a0e0308080102bc1d020301e107070119050301e107111038050202bd10080729050201e1030c1504030d28080202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d9210e030302d928020402b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c3001980700,468))) else (if page<83 then (0x2de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b6010602b3010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070102b20241050902120701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c0301338e180202338e0612030231f302b007071811060220010308010301b5339301103001990600,383) else (if page<84 then (0x2f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c06010303220311050202b41c03080927060140010204200201100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c03211d041b070260019c0328280d03070102b23c020104180602221d030303081107020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101b001bb20030201e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818019b0300,426) else (0x40c1001a1040001e01f030204083007011c01e309130603080f051c0a01018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e2005050710070121171803024e01fd3f051305025b01f62eea370c641801a80f30090f0c021a02b118270404018b01c31c2011050302b10a3503070502070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02030102cf031d031b0502019d31d404080910080f111001019f0c0001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f019d0700,502)))) else (if page<88 then (if page<86 then (0x2bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202c03d020302cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090102b81138030301c0012f0107070602010e09181908060301c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c03011c02f1020220080202040438030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e03015b31aa1f0201fc01021c05031008031d0e014004020202021c030140100202020e1001a10400,386) else (if page<87 then (0x2e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f041908020289180705140502328801cb0806012f060301e130be02e8030401cf29110303080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a070707090140010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e0202380103080802023801030806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e040434a30e01050616180807090201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb0101500101080102044001a50300,417) else (0x1e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e06012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090502437c01b7092702070f080102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e0201291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e020307240c190701a90600,427))) else (if page<90 then (if page<89 then (0x100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a17101010060102e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c01a90400,385) else (0x1f00f050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a0b060206080a0f0820060101f00f0504191f060101f00f03061b050201f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c09070c0805030c091305030c0602040809100b040811080132ef0f050718040c0d0801030c0903090c140702030c090304141107025b34a1030c0c090c070d0c0a0101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104143801ad0800,494)) else (if page<91 then (0x1fe0105011b05030501050c070320070201fe01061c021d060201fe01051c0719060201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917060302b70711090f08090101b7090003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202041c02020818200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb30070904010206080301020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff030204182001b00700,435) else (0x2b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b0071103055a31d101f80308019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a050232ab01ff070a07050401ff11010609170a0701083802023e010302a60703150219020801b70900,490))))) else (if page<99 then (if page<95 then (if page<93 then (0x10501030e0a061a080102070505041107011101be0a0004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc03180414050201fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f85010201f72eac0390030102024003010401030220020201fc03110b0620060102f520080e040101ff110b061a0606013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a07072201b80800,492) else (if page<94 then (0x200206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c010701f808090e0217060101fc0311130414060101ff04081014050201ff0c1c080c050131d101f80708171108070101f50a161a0601c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff050408102001be0700,393) else (0x10010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac0718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e0208030110100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e010080701c50500,322))) else (if page<97 then (if page<96 then (0x20020e03012004020202020c03011c02f10202200802020206020204040801d1040001f00f0302041806016b01e01f0302040801d008000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120010304020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be01082001c90500,357) else (0x30f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120040202020204030133d018020302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f80601111001d60600080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b004031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a00e01d10300,336)) else (if page<98 then (0x801020c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e10202338901022d358b020334b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c01021e020403011e01021c040202020201db03005001fc02012101da0600,343) else (0x1f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d02000288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01e50200,303)))) else (if page<102 then (if page<100 then (0x1ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f702910200,278) else (if page<101 then (0x1ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d102b70200,280) else (0x1890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f10200019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001ad010101a9010101a602df020001bb010101b8010101b3010101af02dd0200,280))) else (if page<104 then (if page<103 then (0x7e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019a01010195010101910101018e038f020001a40101019c01010197010101940101018f038d020001a8010101a4010101930389020001930101018f010101870381020034d80101019901010195010101910101018d02ff0200,275) else (0x5303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018203a70200,225)) else (if page<105 then (0x3101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015803d10200,216) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003503fb0200,277)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6784 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6784, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨2899,0x12504001e20e106082a00f2068,44,0x19164ee09ca8471099c2a904689a580c2438183400e8616a65f00bd610902122699cd3718a62f6a3ad45b58b7c208069a4d33079834fe3278626904234ae6958d2a909210123d245550b1814443e84a3b8fa0⟩,
⟨388,0x9282000e106082a00f2068,45,0xf98192a3ddc4270850105827681460e06000024300c2032e11a20f0cd2c06120cbc3f985a99a6e34d22dacd33079832e0658cc7c1a7f193c20248200f4915542c605110b7c208451dc6269a5734ac69548490fa1⟩,
⟨814,0x1baa08003841820a804301e0082031,39,0x5854983934624ba49b483a96832d042ee07e613cf272a27dc5089a6634d262447fb1a7a34dc2858d36103734ec51dcd169090332a66208461a5734ac69548491a6b34d0699084a0a38⟩,
⟨2594,0x2000e1064030410c07803801840b2019,16,0x2dd45c1c7e29038314c69b875a8eac34d219d469090943472424074c866a⟩,
⟨2840,0x3757b22d3704001e20d806803241820b004302000f005e02b015008203b,26,0xb15961520665974c43175e20da2e9875a8e29347269a0d321094330869fc5dc0fc22d0640bcd2b9a5634aa4248d169090⟩,
⟨2899,0x69b849410007883841820a803400dc062020,44,0x310e61bcb8197bb2dc05c1c81c0b182d0640bc5110e880ce019cc7a48e992d644f3c15303590f3627dc508860211680f10a3b9a39345a4240d2b9a5634aa424855a8a3814206348d3f832e03083e846268ff6⟩,
⟨4000,0xd64e6902000f907883a01c20b8043012408203801880a4040019,12,0x2d065bd89e782f509440da82771092347268b48480a38⟩,
⟨2593,0x34de10007883841900c105402180f006102080dc062020,25,0x35a054c0ef47d00d2214442ad4c691a7f065c3f1480398a62e0e1848d2c0a211fec40e0d371a6934cc69548491477⟩,
⟨4000,0x359222c08003e41e20e807083241700b0,6,0xb4196f62f585ee4d1c9a2d⟩,
⟨4044,0x4001e20e807083041500880430104062018,25,0x1611260e4d18b41968224ba49b49e7939508e22ee027709f611a269603091477211c69548491a2d212066548460a38⟩,
⟨2593,0x49410007883841820a803400dc062020,32,0x77a0da81ad02f51f985b10b590f491442348883a8fa02e0e3f1481c18a634dc69a48039a6616a63fd8a3b9a39212066208460fa103082ad46268a38⟩,
⟨2899,0x34dc24a08003841820a803400dc062020,34,0x5e00a220ce619c07430e991e92402415316b21fcc4e541ac879b144e284430108b4078851dcd341a6421282ad451c0a0014206348d3f832e03083e846268a21⟩,
⟨3008,0x4600c204901b808003200a,3,0xa981ad066a⟩,
⟨4000,0x1babd3787e02000f9070830416009104001c40c203c01b808003200a,15,0x3e785e69871275c5b80bdc8d2217806348d3f9a6e314c69a4d331707⟩,
⟨2201,0x6eaf6a1ac913389282000f907083041740b0054028010c08003901c409203e01d80dc050020,36,0x113254545608c8c2a5e54b051f8b9f1d6a38dcb6a066605ea0aa01ad1a39348a6778d1f9090156a3134c691a7f34dc6298b8383bd14921848d2c08d134aa4248a3b96b2⟩,
⟨2201,0x24a08003841820a803400dc062020,46,0xb5997b91a442264b590f491f401848d2c087f272a23441de8a0e131625a050388f32e0e3f9881c18a634dc69ecd349a67200e69985a98a21065c28405000a02147051dc626909134724240d2b9a5634aa42487d08184⟩,
⟨2567,0x6bd849410007c83c81d00e106082180b2019,15,0x3d2434116b2303e5ad0b7396f9212268e48481a6834c84250b838e99⟩,
⟨2593,0x1a6ece885c022008003881a009203a0180080022008,6,0x20d094f13b20af0268051a⟩,
⟨1881,0x1bd6cdd050023010007083601a00c105002180fe071030012408203701800a404000a,21,0xf1f070a41942c087690eb251dc8489a552124684c8461a7334d62ad4c521a7634fe69a0d321094⟩,
⟨1881,0x6f5b37414008c04001f20e106d03601a00c105b828010c071030012408203701800a404000a,18,0xb7216e530505b6883607591e644244d1c909034264230d399a6b34d0699084a1707⟩,
⟨1881,0x1bd6d3704001f20e106082dc10c08003881a009204101b80c0052020,43,0x27246f18da627964f243ac9395094428843b11a5734ac69548491a6b34b0696cd371a7a34d8630cc85995f31e83a643350eb51c521998153062d31a063d8195835907881808a3b9a6834c84250d3b1a7f⟩,
⟨1881,0x1a6e12504001c20c105401a006e020,42,0xb698e58196a32883ac96b21e9219a83168d211fbc6240be38a071d320a98d3498d0314869b8d3898f6206e69d81959a7f06b21e6030108b4078851dc6269a39212069acd341a6421283e840c20899⟩,
⟨2567,0x25011805401a00c204901b80c0040019,4,0x6560da81de8bc0⟩,
⟨2753,0x6b242000f9070832417008602080dc060020,12,0xede5becc5717c52dba5ee48489a3921206298d3b1a6e⟩,
⟨2899,0x4a00d004901b80c0052019,2,0x195836a⟩,
⟨1881,0x12504001c20c105401a006e020,52,0x13563c8478e93951b4e37902430d2a1a58146870e09e3135c3f40b6a02f506b40ef45a996b21e92281c3091a581a4426c0560990f31f06348b839a7f207069d8d371a7b34d2699cd330759113251dcd2a909234724240d09908c1f42061055a8c4d⟩,
⟨2201,0x369db22d6388c03c014808003e41c20d9050027c13a0680300124014008,9,0xe1c1e680aaca9114fd1d6a60d074c98a4⟩,
⟨2478,0x10007903841b00d004f827410c021,8,0x29f23c907989091342642304140808⟩,
⟨2531,0x6d3b591a9b0b803841a209104001c40d0030,7,0x27246f18da627964f24d359a68⟩,
⟨1587,0x1a6e08003841820b805b82a010c078034010406e021,46,0x69088992f7226b84f19a6934f46290d370fe534d840dcd3b195f323a69fcc7a18f631f01ca819587f90c440d64412063334b0180845a03c434b651dc8489a1321186958d2a909234d669a0d321094105020203f587d4⟩,
⟨2201,0x11803e41e40e106483041700b7,2,0xb5997b9⟩,
⟨1587,0x9282000e106082a00d0037,43,0x3cd0a9114fc306a609478c072a0c4427a03fc8612104869604d80899207069d0c531a6e34d2699831996b21e703d243ea07eb101020a03ac9477189a4244d09908c34ac69548491a6834c842507d08184⟩,
⟨814,0x1a6e08003841900c105402180f00680308104062020,18,0x14c000006160bb80a1038a31f063485111a7f144e0cb81ac83c40c0451dc48388b4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1881,0x3755a6e0ce04a01f20e106e036c1b20c105001c80d004101800a4040019,15,0x3db8c68829e108c000c001031602b22144a3b9a5834b60d641e20907⟩,
⟨3,0x3755a6e11806701f20f20708364182072034018409204101800a4040019,12,0x605a4c6818f60eb260d07ac8f5e34b0696c1ac83c4⟩,
⟨3,0x1a6e08003841900c105b82a010c0780340184082020,41,0x299069c0bb8c8e98d0000463d80b18d2f073e3f78c4816b4000619a86909a6934f46290d37100a34d840dcd3b1a7f0f300cb884899ab211869acd341a6421280d641e2060228ee241c45a16b5⟩,
⟨814,0x6eaf4dc10007c03841920c105b82c012208603c01c00c203b,30,0xb23965d2a5841b45d89066271a5a0cb411a7a20603f4481a903833bc68b48481a5734ac69548491a6b34d0699084a1395278665f4cc21a7f⟩,
⟨1881,0x8003e41c20c906082dc10c078,10,0x81497b911324244d1c909034d0699084a16b5⟩,
⟨3,0xd3704001c20c105402180f0068030810406c020,20,0x65c289c4fb8a1114701e60d3f90370eb2000c552947734ae6958d2a909234d669a0d321094⟩,
⟨814,0x540124032009,3,0xef41b5035a⟩,
⟨847,0xd3787e02000e105c02a00f00610248104040019,30,0x47983bd067c32580000299069e34bc7e816ea1d6a38dc2bd82ee05c40bd419701690cd4401cd3398a620706348d3f9a7634dc69a4d330652⟩,
⟨3,0x4941000708304150068,57,0xce30ae420e42bd8ebf17a8326c33b8e42108c419880a906d1d6a606c7bf16e72ec05be4b7d96ec112c5b80bdc97c60eb234881a7861234b03d94b839a7f207069d8c531a6e34f669a4d339a66000620247a48aaa0c660610a3b8c4d212268e48481a5734ac69548490fa1⟩,
⟨388,0x69b81f00c804c02180f2068030810406e020,17,0xd21178069a43269a6e16e22b8464c0e8a2128695cd2b1a5521240f103290602⟩,
⟨388,0x34dc0f8064026010c068030810406e020,15,0x2f0069098d234d269fcd37103720700610d359a6834c842501e20602⟩,
⟨360,0x6ea823207903881a00c20580248104032008,9,0x34e054400080b40d2f18d63260c8e18cf⟩,
⟨674,0x337411808003041700b705802180b00410100064014008,16,0x2a5e5454a7786e20e5415f015202f205c467788481a5634aa4248d2c0652⟩,
⟨360,0x3755b4ed9088c02320f207083201820a903c81a00c20580248104032008,11,0x5574ab916041efa3f80b9d0f8102d031c86358c98⟩,
⟨360,0x1baad3704001c20c806082a410c0790340184082020,43,0x52bc9a595c419804e84371072a0af8161c15102a405e40b880b4035a1a4269a4d3d18a434dc69b0d3b108e212269acd341a64212857681e21a5834b619483010aa503085780d2b9a5634aa42487451477⟩,
⟨360,0xd3704001c20c806082a410c0790340184082020,38,0x8368b512a5869b89d0939534d21288690835606b40b882c20b5e2e7465c0c690b6134fe05a064c0e8a2128677884803c434b0696c3290602154a0610af0147734ae6958d2a9092⟩,
⟨360,0x69b82000e106403041520860340184082020,37,0x4a209784e8414c800005440bb80b4835a0cd43484c8f98d234d269fcd371037207005a0552818434ae6958d2a909234d669a0d3210942bb457801e21a5834b619483011477⟩,
⟨847,0x1a6e13384001c20c806082a410c0790340124082020,34,0x95390762c0854a4ae40cb415bc62908051a7634fe6348153035a0cd6423884899c733bc4240d341a642128695cd2b1a5521245768af003c40c0451dc55516b2⟩,
⟨874,0x6c8f4dda6dce8899c45822408003841820a905002000f207203801a00b605902400f0070031,21,0x96912b82f0c55d8e942a5e41985b995d616e834287f319c733bc576855516b232fa69fcd3b0a38⟩,
⟨874,0xd64e9bb4db97713388b044810007083041520a003c81a00b60590240104070031,24,0x2a582e7c57909f406d46778d341a6434ae6958d2c1a5b15545ac8d3b1a6e34f63ff4c53100b147028085000a10⟩,
⟨874,0x34dc26708003841900c105482180f206802c8120082031,34,0x7eb8af4254e53a4a87939520ec0da85080a38211c4244d2a9092338e4240d2d865215545ac8c53190f34fe69d8d37067e0c0451dcd341a642bc069a46909094⟩,
⟨1587,0x37562670e003841820b005002000f206802c8104060020,9,0x106d2a581d983c98aaa2d64643ccb81a7f⟩,
⟨1587,0x1bab13389282000e106082c01400790340164060020,12,0x2e7454bc833103f195018cc62699de21203e84aed0003⟩,
⟨1881,0x66eb2ee118070830414203801b8080032008,7,0xb482be05c529d2543ca3b9a58⟩,
⟨874,0x34dc24a08003841900c103c81a0040008,62,0x4d114e60af81604b9182df15642bc86470fe62b8857206600cc1274218cc3ac836a0cfc3a64153108f211c6914cef1a4b2120684c8461a6834c8695cd2b1a55212457801e21a5834b61948301147715545ac8d3d8ffd314c402cc69190f34fe69d8d371a691a420d3c7a481680006313484a0fa1⟩,
⟨847,0x1a6e12504001c20c806081e40d0020,44,0x15e454b07eb9647254e4a709d0939509440d581ba836a34f63ff4d3b100b314c69b8d348d21069e4244ce399de212069a0d32109434ae6958d2a909207881808a3b9a5834b62aa8b590f4902d0000c7d08c4d⟩,
⟨874,0x6eaf4dc10006082e016e0a004c02180e205b02080dc062020,19,0x163c39505c52a2a54bc5cf89f41420280851c19de2120695cd2b1a5521246960d2d9a7f⟩,
⟨1587,0xd3704001f00f007083041780b805b82c010c078024810406e020,31,0xe142c095150ec654bca9619de21200da87e88e290ccc0a9831690380eb20d681e218d234fe19483011a5b34aa424881b9a6b34d0699084a1477⟩,
⟨1894,0x1babd90e6904ce0f806082f40e20410180080032008,5,0x2e0194a15f0a77973a⟩,
⟨360,0xd3709282000e106403040d0020,72,0x301e5af0b9697f32e461dd06f18ca517aa2fc820402c214420af828d0bb80944571066093a10c661d981b50eb51fa238a4a9486660eb20a981ad062d1a42658cc6918c534d269fcd37103720700d3cb590aaa1e9205a08471091348a671ccef1a4b2120695cd2b1a55212469acd341a6421285768af0000307886960d2d86520c043e84a3b8c4d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨847,0x34dc24a0800384182079034018406e020,46,0x2e29510271414d4ab8157b0af64a7c56993a120fa4e542510d1f31480d581ba8ae115bc0a945b8868019304244ce3909034d0699084a1a5734ac695484915da2bc0000c1e21a5834b619483010fa128ee31346b90168⟩,
⟨874,0x1a6e064830417e0b705802a410c037,13,0x15702c2a5548b5c9651165c671c8481a5734ac695484915da⟩,
⟨1587,0xd3703a01820bd05b82c0152086,9,0x15552c8e55ecce3909034ae6958d2a9092⟩,
⟨1894,0xd9169b82000e1064830416e0b005482180f206802080dc040008,45,0x10892f5841b065a0ca918e62b5c33d996e34fe14d8384874131a0634837b857c0e5417143ac94e92a1e54bc319836a33bc4240d2b1a55212469ccd359a6834c85768af01a5834b6194830114771a3e42508488d72⟩,
⟨915,0x1bd6da76c844601e008003f81e40e1060828013e08003c81c80e2068030016408203a01b80c004000a,7,0x38701c98f1f20d81da0d398e99⟩,
⟨915,0x37adb4ed9104001c20c906082f81760b7057028013e09004302000f207103401800b204101b80c004000a,26,0xba194c416524c9098e90772f4e3cc8a9283932122692c8481a13211866c8cc8908d34d662908049a6834c842505dc0e99⟩,
⟨1939,0xdd566eb2ee11804f026012008002d810406e0300100064022008,14,0xc70042932120a384d100020b0202d83a082d20e541714d2b0652⟩,
⟨1939,0x1baad9166e84ce11808003e01e00e106483041760b1057024010c07903401800820370100064014008,28,0x295e4d2c2be058705be0e4c3c99a7a19683f94d361477211c6954d3596b2147032e46608cc009444248d2c067b054c69a0d321094⟩,
⟨1939,0x1b22cdd099c23010007083241820bb05882a410c07903401800820370100064014008,36,0x295e4d2c4d1057c0b0e160416f990f191c69fc3c98e99054c51dc847908e348a6778d25909034264230d2b1a55212469a0d3210942bc0696051c13a119723300ae415b1⟩,
⟨915,0xd9169b84ce10007083241820a904301e40d006002080dc040008,46,0x22284290e821d7439503930cf669e82dc079119683f94d36196e321a6380d3f98d0319863483c984a22b8856c4ae40cc119724e8451c076634ae6958d2a909234d669a0d3210942bc00f10d2c1a5b0ca41808a3b96b2⟩,
⟨915,0x6c8b4dc26708003841920c105482180f2068030010406e020,25,0x13a109440db41ab039334d26290d371091338e4240d341a642128695cd2b1a55212457681e2060228ee6960d2d96b2⟩,
⟨874,0x34dc100064830416e0b0054828010c037,14,0xacc95522c8e55eca97836a338e67788481a5734ac695484915da⟩,
⟨735,0x69b84ce10007083241820a904301e40d006002080dc040008,44,0x295e4d2c4d1057c0b0e160416f8c8e2b88572066013a114700da874c8759054c423c8471a4533bc692c8481a13211869a0d32109434ae6958d2a909207886960d2d86520c0451dcb5918d2321e69fcd3b0393⟩,
⟨735,0x1a6e12504001c20c103c81a006e020,19,0xda89d0939509440d5816f96b21e920d3c626909200060f103010fa128ee6960d2d8168⟩,
⟨847,0x34dc24a08003841820b003c81a0040008,62,0x37b94e9095654b02510da620d841f4b950f9c1c8069b8d388f9f17ae1610c390e7a168669d8d3f173a16b03e78cb718da34fe31c863598d0319a63481511a4533bc4240d399a6b34d0699084a15da00060f10d2c1a5b0ca431340b40aa534ae6958d2a909220801a007a48aaa05be18087d09477⟩,
⟨915,0x337411805e02ec1620a004802180b00410100064014008,13,0x14af26961ca82be058705480b888471a5634aa4248d2c0652⟩,
⟨847,0x1a6e12504001c20c103c81a0040008,42,0x4de0f980a4c39e87f2996e32c069fc63598d0319e63481c984a22b8857206600cb9274228e01a78c4d34ae6958d2a909234d669a0d32109400060f10d2c1a5b20801a007a48aaa05be18087d09477⟩,
⟨735,0xd3709282000e106081e40d0020,51,0x5cdc63b98a231404c1c68f95ee2bd6585495496b92a5e591c92e929c27864e849ca84a206ac0dd41a7868020803d245528aaa05be31348489094348a671ccef1090332a4230d2b9a5634aa4248aed0003078818087d0947734b0696c6b90168⟩,
⟨847,0x1a6e08003e01c20d8064830416008604001e00bc05602a0104062011,15,0x5eb058c0fd10a001424d2b9a5634aa424881c103734d669a0d321094⟩,
⟨1894,0x6eaf37410007083601a00cf050026010c080030810407c0370180080032008,19,0x54f8a8e95010b8a1bdc16907090b021dd43be9a552124684c8461a580ca46348c879a7f⟩,
⟨1300,0xd3709282000e106082c014006803080dc040008,51,0x27647e8841a0a2825685e987662f4e378c16602bc0ec40d3c251107d0ce6381874406701d1e3a641530c4d34ae6958d2a90922bb40f10301147734b0696c0b41a6e314840e0c6298d2321e658cd3f903705be57800019a6b34d0699084a0fa1⟩,
⟨847,0x69b849410007083041600a00340184040008,58,0x4a78979088a1cb416116150e540d3cb5c95152ca21288a9786731c0c3a203380e8f1d324b1031982a2254e2a9428a1091338e677884815da07886960d2d86520c0451dc626901f02d0695cd2b1a552124629081c18c531a4643cd3f903705be57800019a6b34d0699084a0fa1⟩,
⟨1300,0x19ba08e04601f00e1060828410c0610208064014008,14,0x33b061d05481bdc39514e92a1e6958d2a909234d0699084a1a58⟩,
⟨847,0x1a6e12504001c20c10340184040008,42,0x442041a08b20af016109d91378149864b0fd1094457209d08a38069e14506269a5734ac6954849094834c60f10301147734b0696cc6298d231be658cd3f903705be57800019a6b34d0699084a0fa1⟩,
⟨847,0xd3709282000e106081a00c2020,60,0x2f1a4c24bc0107825645440a9795a62b485668ab8157b20665ec07af925d24d84a8494f907b20fa4f0c9d0939509440d581ba834f34a2671ccef1090332a6780cf4108c332267e884695da07881808a3b9a5834b6407c0b41a5734ac695484918a420700b7caf0000334d0699084a0fa1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1300,0x6eac2000f207083601a00c1050027c10c06002080dc060020,7,0x1dbca928f1f21223cc8d09908c⟩,
⟨1300,0x1babda76b234dc10007903841b00c9060828010c08003881a00c004101b80c0040011,26,0x222842b0eba1ca828a0ed01e64279cd09908c34ae6958d2a909234d669a0d32109434b61948301147731ca643ccb19a7f⟩,
⟨360,0xd3709282000e106081a0040008,67,0x5af0c14180f1e2a5cb4a5097230ec632945ea85142d4a1288ae20cc0198228e07e8907d06d454a474c8759054c423c8471091348a671ccef1a4b2120684c84615da07886960d2d86520c0451dc626816834dc629081c1a7a206a695cd2b1a5521246348d3f903705be57800019a6b34d0699084a0fa115545ac87a4834f⟩,
⟨360,0x69b849410007083040d0020,32,0x274212881b6835602d05ac87a4834f34d26290d37103805be696030103c434b651dc84899c7212069a0d32109434ae6958d2a90921f425768af00003⟩,
⟨735,0x69bf3760f807083201820b005002180c2041,17,0x173a2a582a906298c5415a43a28691147733bc42408038c98207069b8d349a66⟩,
⟨847,0x1ac9cdd84001f00e807083241820b004302000bc05b02080dc062011,18,0x8330ac92f582aec7f304ff0a122808d16909034d0699084a18a6207069fcd3b1a6e⟩,
⟨874,0x34de1f008003fc1e20e807083241600790340184082037,13,0xb1519282dccb3b16842f586298d3b1a6e34d269985be0c98⟩,
⟨847,0x1a6fcdd84001f00e807083241820b004301a00c204101b8080022008,30,0x4a7041a08b227644de0fe606d441b415e02c20ec41d941a78e061d102b80d169090318a643ccb1997034fe69d864c0c80207069b8d349a66⟩,
⟨874,0x1b230e003841820b7058028010007903401840b0038,6,0xa96173a20da2d845a89a76⟩,
⟨1300,0x35939bb08003a01c20c9058021810005e02d8104062011,18,0x8368ba62e2e3f08b4196822f582ee07f304ff0a124238d169090330869fcd3b1a6e⟩,
⟨1893,0x22406082fc16e0ac,3,0x5844b5c9651⟩,
⟨1894,0x100074030416e0b005602a4140086,11,0x584caaa971b2af654bc3b2908e338e677884815da⟩,
⟨847,0x9282000e106082c01400680308080030008,50,0x3be963f17f461c4a9792e32b5c55c0b1a876608460af028a0e061d100da8552034f08e241f4bda95f105be4238ce399de21205768c530b7c318a69fcd3b1a580c2469548490fa128ee326075a8c80189a40e0d371a6934cc05a0af00003⟩,
⟨721,0x49410007083041600680308080030008,44,0x1c0c0b085af0514051c1610af880000a92348806787090ea60b442ea072b08e253a4a879395069e2df0c6298df32e069fcd3b03c334b01848d2a90921f4251dc64c0c80189a40e0d371a6934cc05a0af00003⟩,
⟨721,0x24a08003841820680308080030008,34,0x4a7041a08b20af016109d91378149823888b2113a4e8451c02d112906314cb19a7f34ec69603091a5521243e84a3b8c98189a40e0d371a6934cc05a0af00003⟩,
⟨735,0x1a6fcdd84001c20c105802a414008804301a00c2041,38,0x58f971c192a58447c4959f1efc54bcab915702af62a90950929f254e57c416f908e2122671ccef109034d0699084a15da34f6699cc531a7520705780cb81a7f34ec69b8d349a66⟩,
⟨735,0x1a6f08003841820b005482180d00610208080030009,44,0x816256c39692a707c81dd428a15f10d4a1c5c38487531a441750395835d08e253a4a87939505be4244ce39090314c2df0c6f990f34fe69d81e19a580c24695484914771930320081c1a6e34d26998af00375⟩,
⟨721,0x12504001c20c10340184040018,47,0x39046d397b52be22e4069109d9137814981ae8471116422749d08a3805be0dd41688eb519002d0c64c19e821182520d3d9a6716f840e0af00003189a658ccb81a7f34ec69b8d349a6602d00f0cd2c061234aa42487d09477⟩,
⟨735,0xd63e9bc4601c007483841820b705802a41400800340180082037,15,0x54b0b9d0af2191a3f5cb021a7b34ce6298d3b103834dc69a4d3315e0⟩,
⟨847,0x13384001d00c105802a4140086,12,0x165c554ca9795702c6a1d98ce399de2120576855516b2⟩,
⟨735,0xd37899c2000e106082c01520a004301a00c0041,18,0x65082df1fae0d3c84899de212069a0d321094314c40e0d371a6934cc578055516b2⟩,
⟨874,0x5000f207102080f803a011,3,0x13186508b7c⟩,
⟨1300,0x1a6f13384001c20c105802a410c0680300104040018,47,0x5eb0b43107320da41989538ca919503f5c7f3077506d413fc25f87090e821750395847129d2543c9ca82df2122671cd16909033104230d3398a616f840e0af0190f34fe69d8d371a6934cc69603091a55212451dc55516b2⟩,
⟨721,0x9282000e106081a0040018,54,0xb5e182830203c54b9694a12e463a646468af215ba3284b5288b22b8657206600cc119721450b590aaa1e920b44d2c061228ee3134847908e34aa4248d229a4b2120684c8461a6834c842507d0894834f6699c81c15e0000665c0d3f9a7634dc69a4d330168⟩,
⟨1300,0x69bc4601f007083041600a90340184082019,26,0xaae95722f583df85a90f892e743f5c7f30b5e16c219843400c9834f6699cc530b7c20705780cb81a7f34ec69b8d349a66⟩,
⟨1,0x35939a4ca4830414209c048016408203801b8080032008,14,0x829601940bc416906f70af81288d2a98d231be69fcd3b1a6e⟩,
⟨1,0x12504001c20c105802000d0020,56,0x1d765a182c905900e8816b83a0872b00023ef8b4103752f584a9c6910fe60d0a19ac32f0ae00d124248ce39a6834c84250d3d9a67314c2df081c18e532e069fcd3b1a6e34d2699833195e015545ac865d950f29d20b7c7a4851405a268b4848109102d0000c7d08c4d⟩,
⟨1,0x9282000e106082c00d0020,36,0x2f5841ccb4312a720da41987eb8fe6195232a065080012d643d2428a14772122671cd169090331042307d09a67314c69d881c1a6e34d2699833182d102d03134af00003⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1,0x49410007083040d0020,22,0x344865e19423f98ae4000105a265c0d3f903834ec69b8d349a6602d03134d341a6421283e84af00003⟩,
⟨360,0x4ce10007083041600a904301a0082021,16,0xc441ca83011a5b2a2a0b7c415947733bc4240d2b1a55212420a040416b2⟩,
⟨1,0x24a0800384182068,50,0xa73072b0ba8132426304710c245c8cc87865c191a2bc8d3f8b10207069d8d371a6934cc22c8d2e1a5b1048570cae40cc019824e840b416b215543d243ed87eb0fac202000095e01290000ca3b8c4d21204238d2a909234d0699084a0fa1⟩,
⟨3,0x69b81f80f807802a01300860340184082020,17,0xfd1144e1a283cc197020cc69fc64f1a5734ac69548491a6b34d0699084a0602⟩,
⟨3,0x69b84940e106082a00d0020,32,0xf2469e850b0fe534d840dcd3f879b2d642aa87a48003120e22d0a3b8c4d34ae6958d2a909234e669acd341a6421283e8483817662ece5da4bb40001⟩,
⟨360,0xd3789282020fe07e03e01c2068,11,0x320075490381e9269b85551a69163869986269070⟩,
⟨3,0x24a0708304150068,37,0xad505ee3f9481b996d31a041b0d3f98f531ec63c8c7c032b15543d243ea080806b2000c45a0c4d34e669acd341a64212841c0bb303c40c0405a0bb417692ece00047d09477⟩,
⟨721,0x9281c20c103c81a00c2020,57,0x13651b4c12882be05871b6014982af89dd0ed01df080a0bd432c00ec4832996d32d665c06381a7a314869b87f29a6c18dc0e2863b8b6116c41a0084919ab211869ccd3b9a7234d669a0d32109420e05d9866303c434b0696c329060202d05da0bb4976700023e84a3b8c4d⟩,
⟨388,0xd3709281fc0f807803841b00a904c02180f006803080f006e020,16,0x944142483e8763030831348491a5834b63f44d3598a4207069a0d321094⟩,
⟨735,0x52023007103401840920410100064014008,8,0x5320d3800002ee1a5e05a43350652⟩,
⟨388,0x4940e106081a00c2020,54,0x4ee85260a12128883e8d2105be0db4552818417a8658cc8f98d234d269e8833106d34fe6290d370fd1206a40dc81c02d11ec04244ce3909034ae6958d2a909234d669a0d3210942ecc5a746620c4d078818087d0947734b0696c0b417682ed25d9c0008003⟩,
⟨721,0xd63e9bb3a226711806a02020e106082c00f20680300104040019,28,0x155619ec4fa0a02054a1e481b69a7a31483f94d361a7634d22c6c6469a7334d65d9866217692ed00f105b8865220e05d9c55516b2⟩,
⟨388,0x24a07083040d0020,57,0xe290c5a1998690907d1d32128856302a60a122b2cc69036d34d269e83b7906d34fe6290d370fd1206a40dc81c02d12d642aa87a481842122671c8481a5734ac69548491a6b34d0699084a10702ecc5a746620c4d078818087d0947734b0696c0b417682ed25d9c0008003⟩,
⟨721,0x6eab591a6d0c803e01900b0050027c13a09104001c40d004101b80c0032008,17,0x12d225ec4cd86d30de31a5434b070e033c1a421a18d359a6934f469b0d341a64⟩,
⟨721,0x34db9d111808b03200fe07e03e01e00c105c02dc1600a9050027c13a09104001e40d006002080dc060019,17,0x12a8258857b4168836d34f462907f29a6c34ec69a458d8c8d338e69acd341a64⟩,
⟨945,0x1ac8d4d86402e00d0058028013e09d04882000fe0710340144092030,7,0x4b4897b13361b4c378c69509c3⟩,
⟨1,0x1250384182068,59,0x4aa09620d1f1a420ec44ee89e332c669a4d3d106620da69fcd370fd1206a40dc81c02d12d642aa83950f490ff2188841207d4101006100019a580c04696c0b417682ed25d9c65e8cc42d3a5d98838000134d6695cd341a5634c86654ce39a5521284244846109021243e84a3b8c4d⟩,
⟨3,0x3591a9b0bf04001e20e807083601920c1058024410e08003f81d80c203e,10,0x5f48fc21be05a0c6f19a2d22be45889ca97ac⟩,
⟨360,0x35eda6e12504001fc0e106082c015007903080dc040018,45,0x96c129e1d883ba84cc09dc128c0018e4015a82b2c58f906d1f702df064c06020c246960d2d8fb5128024f07ba98f8321e65c0cc21a7f193c31348211a7a1ef224ac49408d3000269acd341a6434bc695c3099477⟩,
⟨388,0xdeb81e40e40660320158076038012007c036005,3,0x387c0b886b2⟩,
⟨721,0x69b84940ff07e83841820b005402440f207203080dc040018,62,0x20212f600f80d7c35112d92a020c3038485dc0eba1dd44fb81840dba10b0216874f0e82378c395110e2216119093590f1272a696c5be0c9812800658007860231ca63e0c87992c34fe327862698d81edc5ce8cd716851eea24ac4940fb82f5824f04699a6834c869787da904234ae184ca3b8001⟩,
⟨945,0x34dc140094044021c098048020008203801b80a4040018,18,0x129075701301d744a78762099813b803d04a30c246960d2d9a570c2600480078602⟩,
⟨1300,0x6f5f645ac704001f40f2066032018407803b01c00dc048005,6,0x5570e7f03262aec5249970⟩,
⟨360,0x1b22d3709282000e106082c015007903080dc040018,63,0x5ed049491ff345a67a8b3199b133346664ccb9995220c3698a92910b03aa1ca84ad0bfa0e741df44fb851417a8419816890f1272a0ec40b418ba1ed44024d388fb834b62df064c0940032c003c30117ac12783ed47ba892b34d06990d2f092811a60004c6298f8321e69fc64f0c4d2084695c3099477⟩,
⟨721,0x45a0f107403841b00c906082c0122087,2,0x8b11395⟩,
⟨360,0xd3709282000e106082c015007903080dc040018,55,0x2604a7876205801330277007a09460b44d16968420cc2bb06450e061d103a1474c8b67200240007ff893702d03ee05be0c980c246960d2d800f0c045eb049e0fb51eea24acd341a6434bc24a04698001318a63e0c87997032fa69fc64f0c4d2084695c3099477⟩,
⟨1228,0x6f5f5edac8d3704001e40f107403841920c105802440f206101d808003e018,23,0x36981178e522cc6390074c999a332a45682eb8bb8001e69a0d321a5e34ae184cbd618df272a43c43011477⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨1300,0x3757ac8d37092823411608003f81e40f107083241820b0048818407403801b00c0040018,37,0xe630d441b74132842c0b1811906f1894f220c42a4384896c27181cf03be874c0ea841b46268012001e6990d2f17ac31ca69fc9ca90f10e5445345529a570c04696c3099477⟩,
⟨1628,0x3fc1fa0f207883a01c20d006082dc1600a0,4,0x33ba54b0b42973a⟩,
⟨1228,0x1b22d3709282000e106082c015009103c8184040018,52,0xe80c282ad826820222f503be90660cb8145052409f709981ca88a693951f70696c5be00121280065800786022f5824f07da8f7531f069fc64f0c4d20842a940b41a7131da631c7b518d81edc4024d341a6434bc24ac49408d334ae184ca3b8001⟩,
⟨65,0xd9169b849410007083041600a803c8184040018,61,0x10572cea2fa86d3106d1c16026405a065c05840ad03be845610d409bc136804106f213b803d04a3099863b47b510091f700f105be0c980c246960d2d80121280065800786022f5824f07da8f75125669a0d321a5e1250234c00098c531be63e0cc21a7f193c31348210aa502d0695c3099477⟩,
⟨1228,0x375624a08003c41c20d8064830416e0b004882000f205c,6,0x6459395189a3ee000097ac⟩,
⟨65,0x69b849410007083041600a803c8184040018,49,0xb9b129e157022b009801380b0815e037909dc01e825184cc1c0c3a1474c8b6714a43ffc49b8041154a05a01e20b7c19301848d2c1a5b1f6a24f0d341a6434bc00040cb08d3001e1808c6298f832e069fc64f0c4d2084695c3099477⟩,
⟨46,0x34dc24a08003841820a803c8184040018,62,0x80b8a8416d067445eb93560eea1df443516a504da2a941d885d5317463b40170f6c1ed42d9c703004f177001e8251819e2d2058b89dc0cc1197c28e00209970321e63e0c6f98c534fe24ac494093c193c234c0009a6320842df064c0c4d0c246960d2d8012001e1808d341a6434bc695c3099477⟩,
⟨65,0xd916a6c19807403601840b005602a8140022005,10,0xc9404010adc02641090db51b4c69a0d37011f⟩,
⟨79,0xdd569b72ec10007083041600a904381e40d2061,55,0x5298bbf971d29844ac8b2f92502e3661d0b3215bc008214a42518e5222d83ef872017b41ebe3d787371682246668accf619c8338a671cce219c324585eb0adb90f71a4235acd349a7a314869b8d388e8b34d83ee4d3b14771f7041087b2000f34d669a0d3215da⟩,
⟨360,0xdd5ec8b4dd9a308003c41d00e106082c015209104382000f2061,42,0x5f48b1d20da2a94b8e161d2c1e3f085fd11592d0654bcd1599dd338a6718ce219c30e9e4a84b238de30e54444885210a92294441086418a434dc696cd341a6434bc695caed198434fe4e5487813cf⟩,
⟨945,0xdd5ec8f3759a308003c41c20c805c02c01520a0048821c0f2069030810406e020,38,0x5e3901117a83ef83690ad920cc5a082160ac934561d043a78de4338a1ca823210a934d243288a51104219034847d78fb820843260d341a6434bc695cc72997d34fe43c09e78ad2⟩,
⟨1300,0x6c8c4cc10007903c41d00e106f03701920c105802a4122087,11,0x45b0d1599c8338a671cce219c321945768878116b⟩,
⟨1321,0x69bb3a226608003fc1fa0f307883b41b80d906082e01600ae,8,0x2cbe5c70cef96152c3c5908bf41647⟩,
⟨1321,0x1babd91e9bb3a224a08003cc1e20ed07083641a00c906082e016007903080dc062005,35,0x3a8c7200bc304744198294965d2cf83e2456d8f75158a280050114771f70000464c0c4d34d06990d2f190532e065f4d3f8b351ec83a647af0f5f1f7c611cc5098a2⟩,
⟨1669,0x23107403841920b00548280122087,4,0x22244418ac4999a⟩,
⟨384,0x1a6e12504001e20e106082c012207903080dc040018,49,0x174317f41dbc3bc973420c453bc2ea818034986918d1706850a526298c5118a1314014507df0f5f1ebc455c8b583b116f83d900079a642bb4643cd3f9395279e05a00279a5e34ae1848d2c1a5b005c18083099477193031347dc0001⟩,
⟨360,0xd3709282000f1070830416009103c8184040018,35,0x464c54099cf221e348462c19c324da69a4903916f22a645545380aa5030005a07dc10421ec83260626804f34bc695c309861234b0696c000939521e01808a3b802e⟩,
⟨360,0x69b8494100070830416009103c8184040018,42,0x8a08da60baa08bcb23817f1ca444308890e401a2669c45b20e9922d62dd46b48fba02d04e547dc104216f83260626800f34d06990aed197034fe013c0171a5e34ae184c3091a5834b61808a3b8001⟩,
⟨56,0xd9169b849410007883841820b003e01e40c204901b80c4040018,67,0x48244279664032400e071201831606214c5248bb812c209a82f204f309ea28005010fb816f8326000909482bb46314c82991f3258128c7fb1a6e31482cd47b20d4c06bc0f100fe800f02d03134c691a7f009e00b83091a5834b618087b70f6c32a8358cc768f6a32443dac6a98d5500024024d341a6434bc695c3099477⟩,
⟨56,0x6c8b4dc24a08003f41e20e1064030416007903080dc040018,43,0x363cb3596771b00108c6d302cc05781d884dd003801685ce88358fb819306990c6298df321e128c1af03c403fa3484d349a6e001e05a062698d234fe013c0171a5e34ae184c3091a5834b61808a3b8001⟩,
⟨56,0x3645a6e12504001e20e1064030416007903080dc040018,37,0xea817961ef47528aae04382f50833003803fa354c6aa8d4c1a422df064c0c4d001e6348ca6997032fa69fc027802e34bc695c309861234b0696c3011477000205a0d349a6e⟩,
⟨384,0xce884001fa0f207883a01c20dc06483041740b0054828010e061,19,0x48e8b4196823390671cce219c32f645ec07af90c7218c48207b210f72f5856dcaed173a⟩,
⟨387,0x6f5f645a6e12504001fa0f107083241820b0054828012008003080dc040018,33,0x5201b4c04acb3a85e42a2e5c745dc01802a5e3ee00009a6e2f5856dcc521a6834c86978d2b86132bb45ce805a04a30c243134007860228ee6960d2d98df⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨945,0x6f5f4dc0e1060828412008002080dc040018,6,0x2f205de0bc451dcd2d990f⟩,
⟨56,0x1b22d3709282000f1070830416007903080dc040018,49,0xda6045e59907200e7f218c482055d8bb80bc81df45fd152f29de1754068101120cc060c1d895b721ee00e07dc0b7c1930313400795da31be69fc027802e0c04000425181680c246960d2d9a7134dc6290d341a6434bc695c3099477⟩,
⟨179,0x1bd7d6466902000fd07883a01c20bc05802600ea0490208060022005,15,0x69080599a2a2fd059dc6d300b1202a21382c21a6434bc695c30998df⟩,
⟨387,0xd646a6f2ec24a08804001fa0f107083701900c105802400c205002480c0040008,13,0xd8f2cd659dcbed84231b4c0af04dd0c4d1f700004251973a⟩,
⟨387,0x3645a6e12504001fa0f107083201820b003c8184040018,46,0x6385d50e5453a4a878a030bc8060c80b8b68016602d0b9d0fb816f83260d3218c531be65c02518aa5007035301af03c403fa3484d349a6e001e05a062698d234fe013c0171a5e34ae184c3091a5834b61808a3b8001⟩,
⟨387,0x1b22d3709282000f107083201820b003c8184040018,48,0x129e02604ca8ba305781df48368a03240e53a4a7790170baa31d40681066030607f41af0d4c1a423ee01e20b7c189a003cc6298d231be65c0d3f804f005c69783010001094605a03091a5834b669a4d370aa50070695c3099477⟩,
⟨56,0xd9169b849410007883841820b003c8184040018,19,0x48cc7ac95891502060c90b0aa5007062907dc00010c0469a0d321a5e34ae184ca3b802e⟩,
⟨387,0xd91e9b42f016007f83f41e40f1074039c1600a604382000f207403081780b805802400e0040011,10,0xac89a2919fe5a102910e1c202e1ef45b41886⟩,
⟨509,0x69b849410007e83c41c20c806082c00f206101b80c4040018,67,0x6054a9f1a2a247259acb3b17db0208381874c818320da28fc51e8a3c157838dc0f50a49177017905000a021f702df064c192c329a65c0a74921730de3e246710f7e245004ccc6f9a7f009e5768a778132001e1808626802e34f63ff48059a691a420e0401c04a302d01848d2c1a5b078841087d79a5e34ae184ca3b8001⟩,
⟨387,0x34dc24a08003f41e20e1064030416007903080dc040018,68,0x3063824705812c2a3054bcadc9017310c2da056d80dd14a21dd44a7895a01f21d880fe8f821f12485c7cf0f7e30de48a00998fb816f83260aed18c531be6414c87994d32e069fc027802e29de53a4099000f0c043134d3d8ffd201669a469083810070128c0b4061234b0696c1e210421f5e6978d2b861328ee000459a8f64⟩,
⟨387,0x1a6e12504001e20e1064030416007903080dc040018,52,0x33ba54bcce30bfa245c1df47bf05e41f042ea45e38e8020223afc5ea0ad920cc060c7dc0b7c19305768cbe9a7f009e00b8a7794e90264003c3010c4d34f63ff48059a691a420e0401c04a302d01848d2c1a5b078841087d79a5e34ae184ca3b8001⟩,
⟨509,0x353ba6d08003f41ec0f1074039c14c0870308144090011,7,0x5fa0ac78da719fe37902900522⟩,
⟨1321,0x1a9d0a603300d80610280110022005,5,0x401013236f06d39a69⟩,
⟨1850,0x353ba6d0a604001fa0f607883a01ce0e105d02e016e0b0054821c0d8061024011006c011,9,0x10f21522431cd1716770a5207f40079216⟩,
⟨509,0x353ba6d0a604001fa0f607883a01ce0e106082dc1600a9050021c0d8061024011006c011,11,0x68b8a9316772d4a5ae4294873a03fa003caed1216⟩,
⟨307,0x3647a9dcd209282000fd07903c41c20c105e02dc1600a9050021c0f206102400d8030011,37,0x166b0a5239087030e4816d05b3880b81fd1f0433887c48f7e30de48a00998fb816f83260626800f2bb4637cc96197034fe013cd2f1a570c261848a3b800134f63ff48059a69⟩,
⟨307,0xd3709282000f107083201820b003c8184040018,43,0x31a87c10e80178e320c8088ebf17a84198099906d240e2a940c194e929de04c8d348d211f5e3ee064c0c4d001e65f4d3f804f005c6978d2b86130c0400041c08038094605a03091a5834b651dc1e21042⟩,
⟨387,0x1b2308003f41e40f107403901c20c905c02c0152087,6,0x9069217338661bc86510f7⟩,
⟨387,0x6c8f34824a08e04001fa0f107083241820b0054821c030011,25,0x12b22f00486ccf519e22b12690cd2316752e686288c50181e030648a005a173a28ee31347dc0001001e576887b97ac⟩,
⟨509,0xd3709282000f207883841820b003c8184040018,52,0x2c582b6cb0a8bb816b0595c2f20e992d061df49199a2b17f46720ce2952f15024328adb8fb816f8326062695da32e043dcbd6101129de53a42ea80d020cc060c0998038094605a000798df34fe013c0171a5e34ae184c309060200026960d2d9477⟩,
⟨897,0x1bd7d91eb1c1f80f303e81e40d206102c010406e005,14,0x7518e32178608e87c10b0018d23260cb8197d17a840448031847⟩,
⟨1321,0x2f810007883a01c20c905802a410007d03a01840b203c,7,0x3ef8b410bc72b7a3a1474c97ac⟩,
⟨56,0x69b849410007883841820b003c8184040018,50,0x7358e3220da3a8c9038bc3154a08e87c1038118d22da02949847200c07f4a7494ef0baa03408088bd420cc060c09980381f702df064c0c4d001e69a0d3218df32e065f4d3f804f005c6978d2b86130c04000425181680c246960d2d9477⟩,
⟨307,0x6b1c2800f004001e40ea06602080f8040011,8,0x1fc414247bc87751f122f5c5be1a6b⟩,
⟨299,0xdebe9b813c09804802000e206102080dc040018,10,0x9585260a12184c007860209461848d2c1a5b⟩,
⟨307,0x3757a6e078030417e0b605802a413009003c81a40c205802080dc040018,53,0x5cd04ee12b09998de32fea565892812171f203f8809599903390670c39510c62cac5460b8e106d163a405c5b40133158a3ee0009000f34d669a0d3215da31ca6414c8784a30c246960d2d8fba208443dc5ba9a5e34ae184ccb81a7f16f832603010bfa⟩,
⟨509,0x69b826c0f005b0260120076034819008203e01c00dc062018,17,0x87910a63de45248fe20bc81424d359a6834c86978d2b861309461848d2c1a5b⟩,
⟨221,0x1a6ece8850026c11007081e40d206102c810407c0370180080022005,10,0x4a780dd12d829443ba876216f8326059a8f64⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨301,0x1b22d3709282000fd070830416007903080dc040018,68,0x29e25de4ce31212032843a851e10c6147633884268f8c14922ee07f1012d03fa17902848a0001ba39fc7030e851d243a640998bfa2a5e0ec459a8fb81ec8003cd3598c531be6414c8784a302d03ee882110f72b6e6290d341a6416ea00e0cb81a7f009e6978d2b86130c246960d2d860228ee00045be0c98189a5768017173a⟩,
⟨404,0x3645ac70bf03c01820bc05b828010007f03481900bc05802080f8062011,8,0x1f282fa47bc90171fc4280c2849a6b⟩,
⟨404,0x1b22d3767442fc1780a004401e00c105e02dc14007f03c81a40c806102c010407c02c010007c022005,16,0x1fc43de406b0b58129e2f5c396877503282df064c1a6b34d06990d2f0754⟩,
⟨404,0x3645a6e12504001fa0e106082c01400790308160040018,76,0x29d45e00b9685d52564415c38497a717d41dd4b258fc21406565880b925016d03f747c48f831f1806503aa157012f21ca8836961d2ca22fe88fd92072a5e003cd3598c5321e661025181682b6e6290d341a642bb45ce8cf299ed34506918ac499c425424858552812d1f7043dc5ba803832e069fc0279a5e34ae184c3091a5834b600045be0c98189a1808a3b802e⟩,
⟨509,0x19a412508c023810007e83c81c20c906082a414c0a10438184030011,13,0x10e82f1648f8257924c1eb03d646268fb8000243dccf69a46⟩,
⟨301,0xd9169b849410007e83841820b003c8184040018,49,0x10572e682fac9090e881d243a648368bfa0328481ca9781fd348c562490b0aa5025a02d0b9d0fb8001e637ccc204a302d056dcc521a6834c82dd401c197034fe013cd2f1a570c261848d2c1a5b0c0451dc0008b7c19303134aed002e⟩,
⟨307,0xdd5ec8b4dc266078030417e0b0054826012007d03c81a40c204101d80dc040018,11,0x39fc0998abb166a3260d341a6434bc695c3099a7f⟩,
⟨301,0x6c8b4dc24a08003841820b003c8184040018,57,0xf791f042f985e78bb20ea81ca883691fb240e2a940998fe20bc814243be8bfa2a5e53a4a7785d501a040445ea1066025a56dcc520fb81ec8003cd359a6834c85768c6f9984094605a05ba803832e069fc027802e34bc695c309861234b0696c301147700022df064c0c4d⟩,
⟨307,0xdd5e9b838010007083041780b8058024010007a03b01c40c205e02080dc040018,7,0x5460a978aec02560ec4a3b9a7f⟩,
⟨56,0x34dc24a08003841820b003c8184040018,54,0x5f5906d17f4481ca9781fd242c2a94099973a20cc3228ce41001219456dc7440e851d243a447d28faa16c83f9809690f716ea00e02518168330865f4cb818df34fe013c7dc000120842df064c0c4d0c041848d2c1a5b34d06990d2f1a570c2651dcaed002e⟩,
⟨301,0x3fc1f40f6070830417c0bb050027c13a087,4,0x336c69308fa951a⟩,
⟨299,0x69b84940fd07803841820be05d82a414009003c81840b003e01b80c0040018,52,0x34945d00aca17f32fea33fc51d8f900a5614887f1012c025604b4b91906d163a405c2ea8b680e122f5c5288ac50eea3ee05be0c98189a003c3011a6b09461848d2c1a5b1ad26414c87997034fe3ee4821000134d06990d2f1a570c2651dc59a8f64⟩,
⟨300,0x1babd3709282000fd070830417c0bb050024010003f01b80c0040018,31,0x31036e85d523e847d4cdb1a46309c5c8c7df152520da03e44d10acb12b42f4cd2b8613321e02d02518612189a003c301147734b0696cc6f9a7f⟩,
⟨221,0x69b849410007e838418207903080dc040018,33,0x12b01ba04b064c000f0c0428e065c8cc1189a235c4a404a327421848d2c1a5b318a6414c879a7f1f72572001c002e20840004d341a6434bc695c3099477⟩,
⟨221,0x34dc24a080038418207903080dc040018,58,0x74c953e16b053d8bd28f79095a36987c1152503aa03e47f105d51344256807000d020222f503be876f20cc03745be0c98001e1808d358948147032e462684a327421848d2c1a5b1a4269a47dd0d6931be643ccb81a7f1f72572001c002e20840004d341a6434bc695c3099477⟩,
⟨299,0xcd209282000fd07803841820be05d82dc1580a904381e40c205801e80d8030011,43,0x588825788ab2f4a5ff0ce31a42344047dcce919d01508405c2ea8b680e122f5c7dc0f64129057686909a691f7435a4c6f997034fe3ee48211a6834c86978d2b861328ee4858b528b64193000045be0c4d⟩,
⟨307,0x3757b22d3709282000fe07e83841920c105882a40c203f01e00e006c018,41,0x17b42e3c12bcd2119d01f7c2a4807c919d11081ca84ca873c20da3ee00009a63001e69a0d321a5e2bb428e06608c4d09464e843091a5834b6637cd3f92160c045a9455288d71290695c3099477⟩,
⟨360,0x2000ff07e83d81e40e106e02f81780bb05c02dc10e036,10,0xc0a97432e326924d2119d133a02a10b529723⟩,
⟨299,0x69b849410007e83841820790308160040018,57,0x18682ba66904d231734202a2da0b6c101702d05c8c0998775025662905b20fb816f83260aed0a3819823300ad788d712903484d348fba1ad2643ccb80aa501ba02d025193a10c243134007860234b0696cc6f9a7f1f72572001c002e20840004d341a6434bc695c3099477⟩,
⟨307,0x6c8b4dc24a08003841820790308164040018,59,0x1d0160055c109203e404c096c149022107b704491f2a3e0c75a888c1cfe4024c520fb834c62df06268bb811ae252087b8d2134d23ee86b49216154a037474c8e910150381825193a10c246960d2d98c534fe3ee4ae4002e20840004d341a6434bc695c309800f0c0451dc51c0038⟩,
⟨404,0x3757ac8d37668c4940f207083601920c105b82c414c08804382000f407603081780a003e01c00a0040011,25,0x11fd0e54112406a888420da25b05f587751f700004d319a5b1972330062688d734ae643ccc200a8318a69fc0078a38⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨307,0x34dc24a08003841820790308164040018,57,0x740ab80b0042480f90130221022c0bd3032829488008fa51f543f9809980a81c0c3a207490e911d32698c5be0c98189a003c4a40a3809464e843091a5834b66314d3f8fb934d0699087b8d2134d23ee88211a5e1ad2572001c0001242c2a9406e9a570c261808a3b802e⟩,
⟨46,0x1a6e12504001c20c103c8184040018,62,0x96b140826084a78bd28f5b338c66b0cc611f733a4674054210170baa31d4068106602562d9009996a5242c2a9406e90f732e0637c6909a7f34d23ee46b48fba0946235cae40cc0198232e49d080382bb425200171a6834c869780079a570c24180830994771f700004d2c1a5b20842df064c0c4d⟩,
⟨56,0x37adb4ed6469b849410007e83c81e20e106082fc1600a8048822010e07903080dc062020,52,0x25ce063c7af08ce21b05958b8e106c163a2da07c48f90114c2b14cb7195131b463fcc6818cf319a63300f808b7198651dc7dc0b7c19301a007fb173a166a3d90d2b88d334e64f3c6909a691ad669acd341a6411aa0578007802e000228085000c4d⟩,
⟨221,0x6f5b69db2108003f41e40f107083401920be058022010e07903b81a40c2037,13,0x17411ebe6928c4310d82d0a41b07c80b1d1f2c405c7dc1a73⟩,
⟨299,0x6eab58e10007e83c41d00e1064830417c0b80580280122087,10,0x8bd98722fd0677c9df93be2a5e5ce8d359a6c⟩,
⟨307,0x6d3b5edac708003f41e20e807083241820b0048821c0f2075,11,0x5a08d16987e05a23df47200f891ca451dcd3593cf⟩,
⟨56,0x37adbaad3709282000fd07883841820b0054021c0f206101b80c4040010,59,0xfa000199c5336241b0ccb999524d6441888585cd03e014d4c6818da32fc0d7ccb7196b32d40b945b400dd00702808a3b904216f83260340011b34e612a09e798a4094004cc6909a6934dc35acd359a7a34d869c4d3b04a334ac695c4699a6834c823540af000f005c31347dc0001⟩,
⟨404,0x34dc24a07903c41c20c906082fc1780b605802a0122087040016007003701800a0040019,25,0x4550b2c109c52887180eea1d884da190d31fe63b0c6818cc0b5c07c039608b719862fe8a3b8c4d0002003cd2b88d3⟩,
⟨56,0x1bd6dd569b849410007e83c41c20c105802a010e07903080dc040010,58,0x8bd987233344bd8b33910621f4540488586f803e00f48c68035f32dc50281728b68025603740ca003828ee41085be0c980d005ce808d8b351ec812a09e798a4094004cc6909a6934dc35acd359a7a34d869c4d3b04a334ac695c4699a6834c823540af000f005c31347dc0001⟩,
⟨56,0xdd569b849410007e83c41c20c105802a010e07903080dc040010,54,0x9b2917b33581be0ccd19960e124418a05055c1f20442c45b85c116b02da00f80535071465c0c690038026634846b59a6934f46290d371a7134d869d8a3b8fb800020f105be0c980d005ce808d9a6b34d0699046a84a809466958d2b88d302bc003c0170c4d⟩,
⟨56,0x69b849410007e83c41c20c105802a010e07903080dc040010,48,0x2e68405482b8b6817e02c745658fc220da5a0c9911a2d348466c4ccc9996332a49b488585cd0f4c07c029a838f330865c0c691a7f00704f3c25184a828ee3ee000083c416f83260340173a02366958d2b88d302bc003c0170c4d⟩,
⟨221,0x66884122050bc030416c09804801e40e40690308160082037018809002800a,11,0x3e242ab8f6914922b141d80a0014042df064c18ff⟩,
⟨56,0x34dc24a08003f41e20e106082c015008703c818406e020,68,0x2e4659d44670da625ce41b004c8423133e2c7400b088016d033884b60bd72a023da43ba89b4158a00d43b100dd033669e8d37100a34d869d8bd6196e321a6308c5c98ff34fe3ec0c6818cf319a6330c6900b906ac14cc01c1a7334d669a0d2b9a6411a62354a3b8fb800020f105be0c980d000578626811b001e00b859a8f64⟩,
⟨221,0x1a6c12504001e20e106082f01600a9048821c0c205801c00dc040019,20,0x218a545cce28f57332e66582e6914c221614d40f8866528ee31347dc00010236003caed10f0⟩,
⟨404,0x6eab643a6d08003f41e20e105c02c01520a0048821c0f2069,16,0x241a348488919c31ad644108b81a7a314869b0d349a6e34ec3ee0d341a64⟩,
⟨509,0x37afa6ed3689282000fd07883841900c105802a412208703c818403c019,34,0xa9794e821466774cd606f8348c6718ce2038f07124ea08b8872a0e5869a4866914a1a423ebc7dc000134b60f10340173a2bb44e5487813cf02d26348626800f⟩,
⟨221,0x34dc24a08003f41e20e106082c012208703c818406e020,31,0x61b4b0f117b30fc5908bf40f5e0d0a455c8b581fd0b5c14d4c691a7f0328037456d139528ee3ee00008b7c189a1a00b9d011b001e00b8aed0038⟩,
⟨509,0x3755b21d3684001fa0f107082f01700b0054821c0f2069,21,0x172b2f645ec090b9233241a6720ce219c3245834846b59a6934f46290d371a6c34ec3ee0d341a64⟩,
⟨721,0x69b42000e406403041780b0054828013e08804382000f206902c0120082037,14,0xa8c152f15b667747cf19c630de432cd371a691a423ebc7dc15da⟩,
⟨384,0x67442000fd07903c41d00e106e03241820b0054827c10e061,7,0x54bca8b95b703005ce8aed150f⟩,
⟨384,0x69b7375977125047023010007e83c41c20c105802a411008703c81840b004801b808002800c,30,0x918178033d46788ce41a43348c5cd0b3a98a2314060780c017ac05a248a01ee950f0318695cd2b14771f700004d2c0c98189a5ce800795da⟩,
⟨56,0x1a6e12504001fa0f1070830416008703c818406e020,26,0x25180b9030001bc1ba8169008a637cc691a7f03fa31ec9b180dd2bb400e0a3b800134b62df062686802e74046c007802e⟩,
⟨221,0x6eab4dc24a08003f41e20e106082c015009104381e40c2020,48,0x31bc65bc0c78b68119c405cb5c90a42202280c500013302564e3044784a01a4235acd349a7a314869b8d389a6c34ec3ee00008b7c19301a00b9d16b5112e00e0d2b1a5711a669acd341a6411aa0578007802e189a14cc9ca93cf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨299,0x1bd7d36e6884940fd07883901c20c806082dc12c091044021c0f2061022006401800a,35,0x9f090a110e19fe379020190172fd02da09c38f821f12486837c0f7e30de0e24d371a7b34d23ff46908faf1f700004009016931a4003c5b3997019301a005be0c4d⟩,
⟨307,0xdebec8b5379d00c804001fa0f107083241820b7058024411008704001840b0056020808003e019,11,0x38a409c07010df01cc0d37000f34ae69a0c6f994d⟩,
⟨384,0xd6469b832011c07883841820bf05b82b8150091046821c10006102080e0050020,10,0xc78a00119c2238b5c800f34c82354d2b88d3⟩,
⟨721,0x4001ec0c105f02f016e0b0053028012c036,5,0x19d133b82a54a9796b5⟩,
⟨307,0x1bd7d3704001fa0f207883901c20c906082c015009104381e40c204101b008003e019,42,0x37c12f5071223380c016b905a2405c5b40f891efc04cc88910a424da4404d3d938c1ffa0f10b9d089734c823549ca93cf31be1e98d2b88d302bc2d9ccb80c980b9a14d408d813a31a41a000078b7c⟩,
⟨221,0x34dc24a08003f41e20e106082c015009104381e40c2020,49,0x164a2d0642908549a2c34486668d221a41348c5cd053898a231426280c4401330e58453409585cd00f80d7cb3387a60a6a01141c798d234fe03749e793951f7000041e20b7c0d005ce808d88d5112e00e0d2b88d302bc003c0170c4d⟩,
⟨299,0x19a208e03f41c20dd0208080022005,4,0xdf01c24a8080e2⟩,
⟨221,0x1a6e12504001fa0f107083041600a804381e40c2020,60,0x1b30609cd16958f1b1c5fa0b3b8da60132108c80b801616d033887c4925024343df4c3916670256066cd3d1a6e34d869d8bd6196e31b469fc1ab0fb031a06334c6904a319320374d359a5634d0695cd32089711a62354a3b8fb800020f105be0c980d005ce80af0c4d0236003c0170038⟩,
⟨307,0x3755ac708003f41e20e106082c015209104381e40d2036,7,0x2aa47e981941fec57689ca9a6b⟩,
⟨384,0xd3604001e20e807083041600a9048821c06c028,13,0x11593456585846099c5214849b48b7915515524e5487813cf⟩,
⟨307,0x12504001fa0f107083201820b0054824410e07903080d8040019,33,0xfbe08065a08b3b9a2e1bc84ea08871a69220834847d7807c06be05a402298d234fe04ccd34020928ee2df034015da272a4f3c0c0015e001e31347dc0001⟩,
⟨307,0x9282000fd07883841820b0054824410e07903080d8040019,15,0x61b4b0f117b30fc5908bf40f5e0d0a455c8b58133272a3ee0000973a⟩,
⟨56,0xd3709282000fd07883841820b004381e40c2020,61,0x12141bc8405c2018b681f043e247bc1a691a424834b3b8f9e232668ac8c919cf33906714ce192a1245048581ee8aa50b9a128c03e006f06ea695c0b485350172011464c997031be6348d3f81fd18f64d8c09995da01ba00e008d800f28ee3ee00009a5834b62df07b20c98189a1a00017173a⟩,
⟨221,0xd3704001820b0054026010c0790308104040019,17,0x2a22d6a2a943d098d234fe0d6464f08b434b60f10821068034ae6958d2a9092⟩,
⟨307,0x19a40ce03f41c20bc0500268032015,4,0x2a024f7c2be0587⟩,
⟨307,0x1a6ed36e5dc4581c80e206702000fd07883841820b005482440f206902c00e0040019,42,0xad212a130e44ac89621a7f1f60634829a81332f005cb42e294c22e3a2a94a881615271a61f8b2116572d065a08a9793cf272a51dcd2c1a5b2e746914ce399de2cee68b47dc1a6834c8695cd2b15da⟩,
⟨404,0x8003f41e20e1058021810007903481600700370100064014008,25,0xb681f122c747be987e20d869e8b41108934d85eb0cb71a7f1f606340c6902a61f7068b48481a7334d669a0d321094⟩,
⟨56,0x69b849410007e83c41c20c105801e40c2020,54,0xabc0aa0310e555cace876530da61f8b2118a42d065a08d3b17ac34fe3ec0c6902a2154a06501ab04a20266576806e9a5734d06958d3219e833c066acd1699c733a6695484a1091211c42308481092007051dc7dc000107886960d2d8b7c19303134340002e⟩,
⟨307,0x3539a6d06401e40d206101b808003200a,3,0x2f006908fb0⟩,
⟨3,0x6f5b755a9bcd109282000fc07883841920c1058027c12c09104381e40c205801b80a004000c,30,0x1f4000331b465f858e8acb32d665a88360b0c1f70000464c0ad9189a69ccd358d7234ec69b0d3419c5332e4c88cd8999524da43c49ca910b⟩,
⟨3,0xdd56a6f3a024a08c04001f80f107083241820b0048821c0f206101b808003200a,37,0x11ff2a44545c87190ac07d0637c00199c533626668ccb999524da442c1af85cd03e00a9829a947716f81a000af0c4d0236003c9ca93cf34ae69ac6b910f134d86290d3b1a68⟩,
⟨3,0x6eab5379d012504001f80f107083241820b0048821c0f206101b808003200a,42,0x7268e40190e3e0886c08a61f202d60586101432dc6544cbc106531a0633cc6698d2000669e8c521a7134d869d8a3b800120842df064c06801fec05780078c4d279e69ccd3b9a7234d669a06b910f1⟩,
⟨404,0x37560fc03c8160082037010006402800a,12,0xb82157029a838a18ea40445ea197031a44198d3f8b7c⟩,
⟨3,0x34dc24a08003c41c20c105802a012208703c818406e020,17,0x30266699046988d500020578d348ad90328046c00780380d0000b81e20c4d⟩,
⟨897,0x6c8b5380f107083201700b0054826012208703c81a40c204101b808003200a,8,0x229462900f89a6802660824340000f⟩,
⟨1000,0xd3609281e20e106f03241820b0054824410e05801c00dc040019,9,0x5cd223214d40f8866528ee313408d800f⟩,
⟨3,0x1a6e12504001e20e106082c012208703c818406e020,37,0x116c338e6710ce1916531484448d340d1334c80fa0d170f5f1ebc1a148b58d72070257680019a76032869a456c94771f7000041e20b7c189a3d9034000380236003c0171395⟩,
⟨897,0x67401f80c805401e40e00690308104032005,18,0x7c10bc718d43afc8088bd432fa69a48331a7f1a42341c0b70fb019301a0046a815e⟩,
⟨1000,0x17903e81d00e006102080e006c0280120080028010,10,0x2410779321c63f02af055f32de65b4cb58bd4⟩,
⟨1027,0x1bd6dd56ea76f79d008003d81e40c105e02dc1600a605002580fa07903601840b004101b0090040014,17,0x1978193e64285d9106c0ef21540b608bfa143e0b445be0c9834ec2f5080a1042⟩,
⟨1000,0x37adbaad3704001f80d0064830416e0b0054028012c09104381e40e006903081600820360140090040014,36,0x119c5c6cb1a910c080609d87c112502434405c7bc8f9016d02d601f4101420ca41085be0c980024003c29988d334e669dcd391a6b21e26290d3b1a7a34d869a0d3208d5⟩,
⟨1027,0xd9169b823810007883841920c105b82c015009104381e40c205602a010403e019,16,0xdf022d830e8eb51c8038a4a3b9a5711a669c4c521a6834c823540af000f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨721,0x6eab4dc24a08c04001e20e106082c015009104381e40c2020,57,0x161d2c746658168921a270e53bc8a010171f201be06d30b6816b004e01178e52080665c0c6f83e80b9a04e829a838a1f700f105be0c980d00046c9ca93cf34ae69ac396114d070200e07fb000111264108001947711a669b8d3b1a7a34d869a0d3208d502bc003c0170c4d⟩,
⟨721,0x3755a6e12504001e20e106082c015009104381e40c2020,40,0x9041de42af055f033640505ea196e321a63f083298d0319e6334c6902d134f46290d361a7620842df064c06801fec00e008d8533000669ccd3b9a7234d669a0d3208d502bc003c0170c4d⟩,
⟨721,0x1a6e12504001e20e106082c015009104381e40c2020,42,0x5238e25149e2f0c5e785751f7c01f09c3855c16ce0ba81c506f80a7240445ea197d32e063481c4106634fe0b44d2b889311a651dc7dc0001078841085be0c980d0000e00af0c4d0236003c0170003⟩,
⟨897,0x6eab4dda6d08003841820b0054824410e07903801a40c2036,7,0x695cd2b0aa5009e3f4cd341a64⟩,
⟨1000,0xdd5eb241f807903481840b0041,10,0x7c10bc718d43afc64c197d34fe2f508089066⟩,
⟨3,0xd3709282000f1070830416009104381e40c2020,47,0x611c7518514178669c47df0e401ebe3d788ab8d091a4269a41f4057500f82d9c0b482e220222f50cbe997031a44198d3f838134d069900c002d100064e54a3b8fb800022df07b20c980d003fd801c015e189a046c007802e⟩,
⟨384,0x1a6e07e030416c0a804c02400f207203481840b004101b80a0028005,21,0xac5022a65b8c7f906531a06330c69099412d632641d80a001404695c0d108d307882df064c1364⟩,
⟨721,0x6ea7643a6dcbb84602000fc07883841820b0054828010e07903081580aa04101b808003200a,22,0x72690650a7e6378c6c98df00f818b01530ad934d84028c521a760328046c007868034d069907260e52⟩,
⟨384,0xd3709282000f1070830416008703c818406e020,50,0x6310e4d32f04194c6698d205a23ef87200f591cdc5a089199a2b33906714916004f2bb40600bd61a7a314869c4099900a34d869d8d34819415b22cd47dc000107883d9001c015e0236003c9b2136334d0699063d8003189a51dc340002e⟩,
⟨721,0x69b81f80e106082a012007903081600820360140080028005,34,0x3bc855f143e066ca7494ef202e69e81238c7520222f50d361a7632dc6434c6d106534fe6340c6698d21932695c44b88d316f832609b2136334d0699063d9477⟩,
⟨79,0x6eab643a6ed3684001e20e106082c015208703c81a40c2036,20,0x246667207ac922c15023484d2b8d6b34d26958d3d18a434dc013cd361a761f7069a0d3215da⟩,
⟨3,0x69b849410007883841820b004381e40c2020,41,0x119233866220c40123715022a942e6847d34ae34840b4853501723264d3498d207d00e20d3f804f05a2060063d93630006046c0af000f28ee3ee000083c434b0696c5be0c4d1ec81a000170038⟩,
⟨79,0x3c41de0e807083241820b605802a4122086,12,0x2b4c42109a312a124da4b109ca99c1338e4240cca908c⟩,
⟨79,0x69b849410007883841820b003c818406e020,49,0xe4d1c522f1c5e18b0020222f50d3b196e32f04194d3f98d0319a634815303560944013c7df16832d045eb00999a6915b22cd47dc000107886960d2d8f6419301a0001c109201ba00b86269477345a4240d399a6b34d0699084a0003⟩,
⟨384,0xd3704001e20e106082dc1600a904882180f2069,23,0x4b107d792a9210c58d0b4196822a5e1d989e793952128671ccef1a2d21205768d2b9a5634aa42483198fb8⟩,
⟨3,0x34dc24a08003c41c20c105801e40c2020,51,0x53a437b87660e1642147df16832d042d60808900a2f5865b88329a7f1f606340c6698d205440d582510180154a013cd399a6b34ae69a0d2b15da34c868b4d2a80dd212842408490003007051dc7dc000107886960d2d8b7c19303134340002e⟩,
⟨56,0x1a6e12503c01c20c105802a010e07903080dc040019,49,0x10e11d6a39007148e5216d02c74836932233626668cca926c221617349e181f002981e9829a8c9903dc65c0c691a7f31483ee4d341a570266699046988d528ee3ee01e21a691f744108d388b6419301a000008b7c02bc313408d800f⟩,
⟨79,0x6ea81e00e105c02c0152098048821c0f20690308160082037,17,0x114b24544f0c0f88f76041269907ca8f8334d069ec7f28fb934fc41080078ada⟩,
⟨384,0x668849410007803841900c105e02c0152096048821c0f206102c0158090037,32,0x2c2c4bd4a89151704043d5c92c0cfc2190442cc5201f134d02dd41048fb81f7441085b20c9816f8003c9ca90f031be65c0d3f804f2bb400046269477⟩,
⟨79,0x9282000f007083041600a9048821c0f206101b808003200a,43,0x45046d306f8045e04e0729111207f469a06899a6434bc2ba00c0071f00f801bc2d705cd02980a985e005352e7464b0c6f98d2032869fc027939528ee3ee88210b6419301a000008b7c189a046c00795da⟩,
⟨56,0x69b8494100070830416008703c818406e020,50,0x13808681ed4214c3ba8f8914a62f5c5b40ac5163a2b2c836818b094602e4b9d1970321e6414c69019434fe4024c520fb934d0699063d804f00702cd4a3b83c41ec82d9064c068016f869a47dd000320840004009015e189a046c007802e⟩,
⟨79,0xd916b235379a2125053023810007083241820b8058028012208703c81840ac054022007c03200c,13,0x113e08081be08af861d1c8038a4a3b8c4d1f700004d389a68⟩,
⟨384,0x1bd7d646a6f34410007e83d81e40e106482f01700b7058028013a096048821c0b004c02080d803200a,13,0xa93243461a0a048d9021f40e3c9e199cf332a43f897b0da6⟩,
⟨79,0x69b849410007083041600a804381e40c2020,56,0x20cc15d40c010170df008bc5b401381ca4013c09d03e00e5801f003785cd229a0b8829a8c991a42093ccb8192c31be63486b29a7f201262907dc9a682d6a695cd32089711a62354a3b83c41ec82d9064c068016f869a47dd0003208400040af0c4d0236003c0170038⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨384,0xd4d09282000e106082c015209104381840b003801b00a0040019,56,0x2e305d8ca54178c29566038be490dc260e4bd454b90a625646694ce7961611824454ce190a4220c43f8854920725421734d231a4033e467b4cf297b22f603d7c7af115522a6452490b05350d0a4f0c4618aa90cca0824d321477189a3ee0000811b001e57689ca90f0⟩,
⟨395,0x1bd7d916b234d824a08003841820b0054824410e07903080d8040019,43,0x15cc7148db50808369885316b925342a38ce7813a3388670c39612a122a6452490b0aa934bc64b085490c8314869a00c0015e2bb43ee0000939521e0173429a806f00f80b88c690b7c189a1a0008d800f⟩,
⟨384,0x49410007803841820b0054824410e07903080d8040019,56,0x2e40583c986139c1b4c419811792b20aea3948ce219c3348c67b4bda0e40254243f834293c322d6443088a91121a42344c0c5807c05c463488640d6534fe4024c520fb934d00600878139528ee3ee0d348fba208469c45b20c980d0000045be015e189a046c00795da⟩,
⟨395,0x4941fc0bf04001fa0dc05e02000fe07903a81a40bc03e,5,0x105717d65cd07d61015⟩,
⟨395,0xd3709282000fd07083041600a004381e40c2020,73,0x6f70e121e0439e140914062a5080b8b6803161d508368bfa0e54481c54691fb32e06610adb95da0b9a14d41ef92a6348c5624cd299c3335867109509216154a695c64c90f71a423594c52100916c83260d348fba1f700f7403782e231be128c05c98d234fe3ee4d341a6418f651dc82100010d002df00c0004f0070000cd2c1a5b0236003c0170c4d⟩,
⟨624,0xdebebdb58f9bacd189281e40e1064830416e0b0054828410e06102c00e0040019,20,0x1c5e609c09d0138247c4894395047d1eb03d64a878c4d34b002e4c69000f2b1248587dc0001⟩,
⟨56,0x34dc24a08003841820b004381e40c2020,55,0x405c5018c750efa41985fd018b151a09c0953121607be2a9403785cd0946695cadb90f705c414d405c8c991a4265c0c690d6534fe4024c520fb934d0699063d81802bb4013c01c011b001e51dcd2c1a5b34d23ee88211a7116c8000c64c0680005c00045be0c4d⟩,
⟨79,0x34dc24a08003841820b003c818406e020,50,0x29a85c50af65440720138a20fa4e54ab8157b09444a7c1ab0375054c3ee01e21a5834b669c4ce390902bb40374a3b98a416c83260340002e16f831346908d6934ae6958d2a909234d23ee8c691a7f1f7269a0d321094007041080008003⟩,
⟨3,0x1a6e12504001c20c105801e40c2020,35,0xa881b68aa5009e6348d3f98a41f72695cd341a562bb46990ce39a5501ba42508489090212400e0d348b641f74000ca3b800134b60f108210b7c19303134340002e⟩,
⟨56,0x1a6e12503c41c20c105882a010e07903080dc040019,49,0x1723025a41b058e901705ca2f5c3ba80ad006a1d5cc8698c231722ee005b835631a0633cc6618d2119c06882518c992c5c593c9dc1477078841085be0c980d0028e065c8cc102366958d2b88d334e669acd341a6411aa05780078c4d⟩,
⟨56,0x69b8494100070830415008703c818406e020,54,0x4da1118159666d883690e12a4a54887aa8f562216173446293aa278607c029a87a619320e3cc8798d202660650d3f98a434d23ee45b20fba007051dc7dc0001078841085be0c980d0028e065c8cc11980000c08d9a5711a669a0d3208d502bc003c0170c4d⟩,
⟨79,0x6d3b591a9bd2165d841214008804001fa0f106e03401920c105881e40ea06102401040500240100050010005,18,0xb0423199e36402900f7d00a03e247290bd716f832606601a6b34d0128c9dc1911⟩,
⟨79,0x69b849410007883841820a804381e40c2020,64,0x26ac674437c0a840e12405c2ab82e5009e066cd3d1a6e025669b0d3b17ac32dc6434c6118da148669fcb528bb806ac2d047d818d0319e6334c6618d2119c128c64c82d12c5c593c9dc14770002698c1e2104216f832603400cbe1982000c08d9a5634ae234cd359a6834c8235444b803802bc003c0170c4d⟩,
⟨80,0xdebe68849410007903a01c20dc06c032417c0bb050027c12208702c00e0040019,17,0x1340df01b7488c1315336c4384a91131f22161e989e185cd0a6a634808d800f⟩,
⟨221,0x6eaf5edac7ce809282000fd07903a01c20dc06482f81780bb05c02dc14009804381e40ea06101b00c0040019,28,0x30d05df4d2094f22e6838bcb6c17232da005a00c1013a13721cb00280e401ca440545eb8b7c19301a000078c9931a469fcd2b8c4d⟩,
⟨80,0xdebec8b58f9a212504001fa0f007083701920c105f02ec1580a004f824410e06102c00e0040019,11,0x1407aa8fb8000262903d305cd0a6a634808d800f⟩,
⟨307,0x1b22d6388c01d00e1068032413008804381e40ac054,6,0x75a90e11c523900d3898a4⟩,
⟨80,0xd4de74049410007e83c01c20c906082f81780bb05c02dc1580a004381e40c2036018008003200a,46,0xa61940f25b24d9497b0da6045e04cc0c1072c00a06908cd619d433a02a102e5901716d003741c78fb81f7469c4c520b64193065c03d305350236003c5be068027863264c691a7f1f7241080009a6834ae3134a3b96a5⟩,
⟨56,0x34dc24a08003841820a804381e40c2020,55,0x67505420133202e15d463a853920cc0140b52807c118a4ea89e182ea0f4c3264690997031a43594d3f9009314869a47dc8b641f74013c44b803834d0695cd3208d311aa51dc7dc0001078841085be0c980d0028e065f0cb919823300001815e189a046c007802e⟩,
⟨79,0xd916b1f34997712503c81c20c906082ec1620a904f821c0f20750308158074037010007802800c,29,0xe2c20da3ad437b8acb1c5239001e687751ca42f5ca3b8fb816f8326051c0cb9198233006269a712012637cc879a7f1f72410800095c8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨79,0xd3709281c20c105882a410e07903080dc040019,57,0x12d0dee5c8c384906d0a7a2c7480b8b68009e16b80a6018c03280f10d2c1a5b147032e46608d211aca1a30d38900916c83260d348fba32e014d408d848434c6057825180b900de01145be000f2b88695c64c98d234fe3ee4d341a6418f61a0082100012b904e846269477⟩,
⟨80,0x6c8b58f9a4cbb89284601fc0f604702000fd07a03c81e00e4070832418c0c105e02ec158088043808002800c,10,0x86d17b42c445c84bb1973407ba31347dc0001⟩,
⟨56,0x1a6e12504001c20c104381e40c2020,75,0x1010bd38e2e026638a472005750a7241980281582253c435091d99eb338c6908d1019d433a4674054916a5242c2a9402795c40b9a01f003784a334ae14d402280b9193243dccb8192c31be63486909a7f1aca40247dc868c34d069c4d349a6416c83ee863d95af2b904e8401c011b001e51dc7dc000134b0696c8210b7c19301a000170cbe198233000018c4d⟩,
⟨79,0x69b81820b105402180f20690308104040019,22,0x1c998d22d204ee0d3f83591278327845a1a5b078841083400cb9198069a0d32109434ae6958d2a9092⟩,
⟨3,0xd3709282000e106081e40c2020,27,0x63481c99a7f06ac3ee425115c32b904e840279a6834c8425084710920070330065c80030d0000b8626800107886960d2d9042⟩,
⟨46,0xd9169bb3a224a08003f41c20c105802a012208703c816004001f,49,0xabc13ee38a43ba842d1ca42f5c2320de316d032a48831160163e41b49c6065c1f702df0b5909401eea5eb049e0fb531ca643ccb81a7f122035a0499904234f43de4d359a6834c86978495892811a600049ca874115543d240018c4d⟩,
⟨46,0x6c8b4dd9d112504001c20c105802a012208703c816004001f,40,0x308097c47109f70b981dd463a8b0019502f50833002e31743da88048b7c0024065800798e5321e65c0d3f8910125669a0d321a5e125035a0499904211a60004299874115543d240018c4d⟩,
⟨46,0x1a6ecd189282000e106082c015009104381e40b0020,36,0x20da19706548c7616ce400049b802e0e5445349ca8fb834b62df062696b21e92000c7ba97ac12783ed4cb81a7f122024acd341a6434bc24a06b409332084234cd2b8001⟩,
⟨56,0xd3709282000e106082c015008703c8160040018,54,0xa7481200cb8157083690661f5a32a463a877510e821c843e030106f213b8251807a005c3ee01e20b7c189a2aa8b590f4900061848d2c1a5b032c003c7ba97ac12783ed4c7c190f32e069fc488092b34d06990d2f09281ad024cc82108d334ae184ca3b8001⟩,
⟨79,0x69bb3a210007903c41d00e106c03241820b805b82c0122087,6,0xa9796b92e3645689c81395⟩,
⟨80,0xd37674428012805b820008203701800a4040008,2,0x3b10303⟩,
⟨56,0x69b849410007083041600a804381e4040018,39,0x14027704a300f4013c7498e99007031347dc0f3815545ac87a48003001e1848d2c1a5b1f6a3dd449e18f8321e69fc488092b34d06990d2f09281ad024cc82108d334ae184ca3b8001⟩,
⟨56,0x34dc24a08003841820a804381e4040018,47,0x5c8c020106d20cc32a4654005000f45a40b17164f277033006608cb9147000e0c8798f831be6314d3f893c1eea2440d34092b125024cc4a01a641ad0234cd2f1a570c2651dc626800134b0696c8210aaa2d643d24001800f⟩,
⟨64,0xdd489282320f207883841a00c105b82c014008003c81c80b003e01b8058028005,13,0x10650cb82f502d0810f14983ee00008b7c189a6348cb718d0⟩,
⟨221,0x1baad63e74049410007883841820b705802a012208703c816006e019,28,0x195c32a402007410b5c634839601f0229a341c6b59a7a34e662908051a6c34d651dc6268fb80002410808d800f272a3fd89e79a76⟩,
⟨301,0x34d99a205402600b004101c0080032005,3,0x61c33288d5⟩,
⟨221,0x1baad63e9b849410007883841820b705802a012208703c816006e019,5,0x8d301ba24b00008ff6⟩,
⟨221,0x1a6e12504001e20e106082c015009104381e40b0020,33,0x131c24da4518885951503e0173446985350f4c0508b9d18d2032869fc06e83c41e702aa8b590f490006046c9ca9a6834c804b40170038001e2df06269477⟩,
⟨46,0xd3709282000e106082c015009104381e40b0020,25,0x1f00f406348d3f88d334d23ee449e0fba01ba69a0d32012d005c51dc000904216f8313455516b21e92000c0078038⟩,
⟨221,0xdd56b1c1c20d806082e016e0b0054024410e07903801a40c0048,3,0x341c76c1395⟩,
⟨360,0x6f5c4ce0c103a01040700290100064014005,11,0x15702e10a0005a40e300cb035915545ac808d98d2⟩,
⟨384,0x1babd36e74049410007883841900c1058024410e0790300164040019,33,0x2e90e580dd478b864b028a2ba8d3489ee0cf234847d7947716f8313479c0aaa2d643d2408d800f272a3a647498d4c000219d033893cf31a46394d3f9a57⟩,
⟨384,0x1babd63e9b73a024a08003c41c20c1058024410e0790300164040019,24,0x22c23874cf505900b261d042d7072c099845340c00c4d1f702aa8b590f49272a3a6474980010ce819c4c729a7f⟩,
⟨221,0x1ac7d3709282000f107083041600a8048821c0f2020,21,0x8d3030023540b41a7f01ba0f105be0c4d1e705ac87a48003001e00e074c8d4c1d2200b80008ff6⟩,
⟨384,0x69b04ce0c105802a012207403001640820380100064014005,3,0x5a032d88d5⟩,
⟨46,0x69b849410007083041600a8048821c0f2020,48,0x1fcc3ea80998ee83334441888a927a33d4164c3a085ae0e5845349e190f131ca3484d3f88d334d23ee449e0fba01ba69a0d3201800ce219d07488d4c1d3200b89ca94771f7000041e2104216f8313455516b21e92000c0078038⟩,
⟨221,0x37adba9da76c8734411c08003c41d00e1068030416007903a8080022005,8,0x2cce0388b9d0f7d20ca3e248088bd7⟩,
⟨64,0x375226712504641e40f107083401820b005002000f20740390160028005,10,0x2005cc17f02da05be0c4d15545ac8cb718d0⟩,
⟨384,0x3753b2113389282320f207883841a00c105802800f20740390160028005,9,0xcae195201006268fb800024108b5918d2⟩,
⟨221,0x6eab4dc24a08003c41c20c105802a012007902c0080028005,40,0x3b826a44fa81f903000374c8698da31a06334c6904a32f5831e8d2b0d211ad6695cd349a7a11a66290d37100a34d824b0d3b0fb800022aa87a4800326c84d8cd341a6418f63134a3b8ff6⟩,
⟨384,0x34dc11805402601200580208080032005,4,0x34ae234c63d0142⟩,
⟨221,0x1a6e12504001c20c105802a012007902c0080032005,13,0xdd1f7269fcc69018034d0699063d9477189a0004821011b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨386,0x1a6e12504602000f207083601a00c906082c01500900438180070028,10,0x45701f603da51dc7dc000115543d2400788d3⟩,
⟨388,0xdd56b1f4dc24a08003841820b0054021c0f2020,44,0xb1a29242d709f514041cb044688ae29d21be005618da319a06082519a5634ae5eb04698d07314824b07d58fb91c523ee08210b7c189a2aa87a4800302363a647498d4c000219d033880dd005c003c01c1a76⟩,
⟨388,0x6eab4dc24a08003841820b0054021c0f2020,49,0xbda0a9e54bc2770ef5094617082e397ac1eec6958a8a8126127a0658495892834ae07c83328c7e11aa69786919a6434d00610d3d9a7e28ee3ee05be0c4d1e702aa8b590f490006046c9b18e991d26353074880dd005c00e00078001⟩,
⟨395,0x6eaf4dda6dcd104001e20e106403041700b705802a014009f04b0240100079030016409004101b8080032005,36,0x20da4c8855e046413ea0ad415d8099336237906d399da2fda5f6c70e152f1e2e53bc37c00ac34d219e4690811b1d326314c6f9515094669581b4012616f851dcc691a7f⟩,
⟨395,0x69b849410007883841820b0054021c0f2020,56,0x2a5c3f08b9d0be920cc37bc5638ea320da378c7191203314c611c77b01822f58062c7dc0f381d323a4c6a60e920ce819c4cc201f82a2a46740fb0aaa2d6469a0d3208d50b8e0498d2b88d302d03a4406e800100700f105be0c4d28ee6348d3f8184005c003c7a48003⟩,
⟨418,0x6f5f591a9bd3765d81e00e106883241820a804801d00ac05402080f80700320100050010005,21,0x3ff147a35d471481991fcc157004c89f50a1228006f18da600a65e9cbd28e1c318a64b0d3404a3⟩,
⟨46,0x34dc24a08003841820b0054021c0f2020,45,0xfc91f546220c401006030406885ba8fba03160da02e105c734d00498d2b1a6434ae2354469816832e06348d3f81840ce219d07488e931d320374017147700020f108210b7c189a2aa8b590f490006046c01c000f⟩,
⟨221,0x1a6c05402600b004101c0080032005,3,0x695c0969a5e⟩,
⟨221,0x69b84ce100078038417c0a8050026012208703c81a40c005802080c0040019,32,0x17ae1dd45b40caa15b04f0c2e385cc1a4214d40a51970321e6348469819434fe24f07dc9a6b34d0699006e83c416f82aa8b59011b001e69a47dd1042⟩,
⟨386,0x37579d011884001f00f007403841b00c905f02f01760b805b828013a09104382000c004101c00dc060020,24,0x2e326084a0f141c232e4940927921b234249e8d2119ea345e6850d0a9a131e6254043b099d4336c5a9487893c3⟩,
⟨386,0x6b1f4dc24a08003841820a8048821c0f2020,43,0x3f987d501331dd006089e190f1028a3484d2b88c511aa234cd3f893c1f723ee05be0f3815545ac80078cc034d23ee88210e991d26353033a067101ba4ee06608cb9147000b87a4800300023134a3b8038⟩,
⟨221,0x34dc24a08003841820a8048821c0f2020,27,0x3f84d3f8fe7127605a04a0893011aa6990d3401821d2203749dc147700020f105be0f490006003c01c0a38197233040170c4d⟩,
⟨386,0x34dd9a213389282320e106082e01640b1048021c10007902c00f8040019,45,0x119433a216849ab0f900b9841945ac0b6817a82f5c8ce89b40eea02dc5260b7c15545ac80078a3819824d909b1990d32dc63404960fab201469e8d36162e1f7269fcc691042000269a0d320c7b189a51dc2519a56⟩,
⟨388,0x37adac708003e01e20e106c832417c0bc05d82c814009004081f80c0041,21,0x14c72e56691ca519a14342668606480f3a2f645ec0d3b18ab34d869fcbd6172320d84d9065b1363⟩,
⟨384,0x34dc24a08003841820a804381e40b0020,70,0x5948cad2e865af0c0a9a4733a86850d099a181e503cc40c2172320d8038865b0ca917aa060801a835609465a945dc1a56119c695cbd6162e2c9e62ac4698fb934d824b07d598c231b462e4d3f9a681f60633cc6698cc31a469900c00c7b28ee00041e210421e702aa8b590f490006003c01c0a3819723304660002e189a4d909b180dd⟩,
⟨154,0xdd56b1f4dc24a08003c41c20c1054021c0f2020,65,0x19ea24984d586731065002e2f5042607750b8e1be009300c5321a6338c6118c33182631415d8de31dec02683ab80b706ac128cd2b0bb834c8695c46708d511a65eb0d37092c1a0e69d8a3b8fb807882df055516b21e92000c08d8038001e28e065c8cc0189a4d9006e8e991d2635300c000011fec593cb17002e⟩,
⟨183,0xdeb81fc09e03e01800bc04c011,3,0x10dc4cd8448⟩,
⟨386,0x2000f1070836019e0c105b827c10e060,2,0xbf68ef6⟩,
⟨388,0x6eaf4dc24a08003c41c20c1054021c0f2020,70,0x96c84233360006cd0c0ce61e624930bd60d211bc8060805b906d33d4220c7799356025625b042602e00eea0da02e385bf295e128c093014534ac07d8d2b88ce11aa234c0b4190f31be6348d3f94771f70698c1e20b7c15545ac87a480030236003c51c0cb91982330062680dd1d323a4c6a60e91000219d033881800070593cb17002e⟩,
⟨154,0x34dc24a08003c41c20c1054021c0f2020,58,0x96f94f62fd03c688328da817a80264211854f015a0aec2e104a31bca0bf80931a56030404f80b40382032c0d64d2b8bb703e4199446a9a5e34c869a004d0d0703083fd8a3b83c416f82aa8b590f490006046c01c000f147032e40170c4d26c8037474c8e931a983a440c00001⟩,
⟨360,0x267078030412007903a01a40820290100064014005,5,0x1a7f1faa05a04980b7c⟩,
⟨46,0x1a6e12504001c20c1054021c0f2020,65,0x135a2c64267c96f8880084625b0ce702bb0eea68606f185c71e623bdc3b101f605a4014c0958145321e637cc6918c505c069fc1ab0fb9094669a0d2b0d2134c8695c46a88d302d069a47dd009a0ce219d07488d4c1d263a640c000dd197228e0017011b007051dc00083c420842df06268aaa2d643d24001800f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨56,0x69bb3a222d11088743200f007083041780ba05c02c815a0a9048821c0f2069,28,0x2f184f8c86e12b227fc50f497c11152f60428c87f110622d64f0c6908d6934bc51dc7dc1395274243c0cf099ec2ae069a47dd1042⟩,
⟨154,0x1bd607c03c016009e04c02440d206002080dc032005,6,0x32d81f134c869a07dc9a7f⟩,
⟨56,0x1a6e12504001c20c1048821c0f2020,68,0xea041b42150fb908a8378cd3409501a462dd4396916b1d263a6429a814a32e0643cc7298d20134046c2d70613146c1cb0d2b80381f7445644bc8b3416621d94b5c8bfa2a5e68accee99c8338a6718ce399c4338642a4950920722a645548a490f027424e54a3b8fb8000241085be0c4d1e702aa80079216005c5ac87a48003⟩,
⟨154,0x6f5b753b21d37668c49410007883a01a00c906082f81700b7054828010e08003c81d00b0037,34,0x59c07501f20378c836165b2cb255583a096472af61ca8a9791fa34b62df06269a6e34f469b0adb98a434ec69fcd341a6434bc695c7e11683345c562490b15c8⟩,
⟨221,0x6f5b4dc24a08003c41c20c104381e4040018,61,0x197c31bc2f1c06487110baa53a404d0bd41ca43ef88328cb61c803a64b411224241a48ccd1719c43386562491b97ac1a4235acd349a7a314869b8d389a6c34ec69fc6268fb80002410879c0aaa001e4858b590f4900064d909b195c8005c128c3091a5834b600e0d341a6434bc695c3099477⟩,
⟨360,0xd64669035211c08003c81e20e8070830417a0b002a8080030005,12,0x1b4c05d8b3205d52e3653bc5ed1a6434bc695c3099477⟩,
⟨384,0x6eab4dc24a08003c41c20c104381e4040018,60,0x30e456f0c430da620bc05d86548ca817aa17541d894e92a5e05a07201683244848349199a2e3388670cadb9589246e5eb06908d6b34d269e8c521a6e34e269b0d3b0c4d1f700004d2c1a5b1e702aa800792162d643d24001936426c600e0ae4002e34d06990d2f1a570c2651dcc6f80dd⟩,
⟨360,0x6c8b591a6e12508642000f207883841820a004382000f205802b00c4040018,39,0x5a05019209202e213c5b401921ca438a42ee85e4140028087dc000134b0696c5be0c4d1e70003c01c15c8005c69a0d321a5e34ae184ca3b98df03002930cb800dd2d642aa87a48003⟩,
⟨179,0x6f5f7579a412504001e20e106082c00f20750248060022005,11,0x2ccb9d1066202251dc6268fb81ef0354c6aa8001⟩,
⟨360,0xd3709282000f207883841820a004382000f205802b0124040018,44,0x17b4481c3ba8b1f17f02da00b40f6e15a02d9c7dc104216f8313455516b21e92000cd341a6434bc695c309990f32e069e86b593631ef0354c6aa80010166060006e84a30c2451dc01c15c8005c003cd2c1a5b⟩,
⟨388,0x6eac4940e106082dc1600a9050021c102079,9,0x12072e7441b48330ca9195031347dc0001⟩,
⟨179,0x34dc24a08003c81e20e1060828010e07902c0124040018,23,0x2c0c5b4016801662df06268aaa001e128c3091a5834b651dc01c197001ba06100c015c8005c5ac87a48003⟩,
⟨360,0x1babda86c8f34811c08003c41c20c105c02a410e07903a8104030011,5,0x4b01efc41987c49011⟩,
⟨179,0x1a6e12504001e20e1064030414008703c8160040018,50,0x90055c29de2f6842692071ef02c7c5ac0b6802d069d4d371a691a4202ccd3d8ffd14982d9c7dc104216f8313479c0aaa001e128c3091a5834b600e0d341a6431be65c006e81840300572001716b21e92000c7d79a5e34ae184ca3b8001⟩,
⟨360,0x6f5f757a6e08003c81c20c105b82c01520a0048021c10007903901800b2056024010407c03c01b8090040018,11,0x17cc41c05dd149217903ba947734b0696c5be190f⟩,
⟨395,0x34dc24a08003c41c20c806082fc14008703c80f4040018,44,0x15e0561406a16150e545ae4a8a8fb81e702aa890b16b21e92000cae4002e03003a64a7785d5019469a46908d4c0002697805984a30c2400e000798df01ba6960d2d8a00133e253c4b60c4d34ae184ca3b8b9b⟩,
⟨360,0x1a6e12504001fa0f107083201820a004381e4040018,61,0x12d725e2502078e15852412685ccd6198c338a6778ced99dc2a5e062c0b4084d1efc12c079c121603083a64d370e7734f63ff48058faf159641b490394ef0baa0328d348d211a986978d2b86130166128c3090038001e637c06e9a5834b651dcae40fb8000200b8b590180189a2aa87a48003⟩,
⟨179,0xd3709282000f107083201820a004381e4040018,48,0x1794391c5d905f30bc82b1c5ea076e20cc05a0565906d240e53bc2ea80ca1cee402cd348d211d2235300598c4d1f700004555000f09461848d2c1a5b00706978d2b861328ee637cc87997d01ba06100c015c8005c5ac87a48003⟩,
⟨360,0x6eaf4dd9d112505e02000f207883841920c105c02dc1520a004381e40b0037,21,0x106d2aac2c74b23957b18ea54bc8331224241a31347dc0001242c5720bd619c333886774ce31237⟩,
⟨360,0x6f5f757a6e12504001e20e106483041700b7054828010e07902c00dc030011,44,0x1c5e3a8c0c98bc317a821345818fac20cc31a463b0183314860b4c23981e02d029305b39a5834b641085be0c4d001e69a0d321a5e34ae184ca3b98df32e065f40c20fbe2d0468b8ac492161f700004ae417ac⟩,
⟨179,0x69b849410007883841820a004381e4040018,35,0x5e14bc018801e6248f892612331d3205a0b411a2e343067b4cf295892f5802cc7dc00011e702aa890b16b21e92000cae4002e09461848d2c1a5b28ee00e006e8180⟩,
⟨360,0x6f5f537a6e066027813009003c81a409203801b80c0040014,7,0x36987bc03841aa63554d2d83c4⟩,
⟨395,0xd4e847019803c0100074018005,3,0x2486d39a69⟩,
⟨179,0x34dc24a08003c41c20c104381e4040018,51,0x4834c5219c3030648dc690818b02d059dc911906d20cc025c6548ca817aa179009005d507621778a74950f197802cc0c018df01ba69a0d321a5e0946695c309061328ee3ee00009a5834b62df06268aaa001e4858b590f49000600e0ae4002e⟩,
⟨221,0xdbe6740230100078830416e0a9050026012008704001f40f205b01f00ec06e020,8,0xd222ea435487140ddc2eb45dc15c8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨221,0xdeb69b049410007883841900c1054828012008703c8180040019,45,0x152f1fa453bc056850101ba19ecd361065315469a02518d040b8e34906919a561d263a648ce95150eae04980a51a5718f607c83329a5e28ee00045be0c4d1e702aa890b16b21e924d907fb15c80236003cd3b1a7f⟩,
⟨221,0x6f5849410007883841900c1054828012008703c8180040019,12,0x29434847d800dd00022aa87a4800f34d269b8d3b1a7f⟩,
⟨360,0x69b049410007883841920c1054824010e060,21,0x1233283e3a648ce951518f607c8a3b8c4d1e702aa80079589242c57207dc0001338648dcb590f49⟩,
⟨64,0x6f5b4dc24a08003c41c20c1050021c0f2020,44,0x18f4010004d0e52196c3900912120d1df062908051a6c34d01a0cd3201683388670c91b97ac01ba51dc6268fb80002410879c0aaa242c5ac87a4800326c84d8c01c0ff62b9000b808d80b3001e69c4d3b1a7f⟩,
⟨154,0x66eb2ee0b704f0260100079039016008203c01b8080028005,7,0x1d04087872a0b8a0630d2b0b7c⟩,
⟨64,0x37ada6e12504001e20e1060821c0f2020,43,0x43c2e60bf805ca02e41ab04a3013440445ea100a20ca32d8d3401fd0d0669900f9150f19760100d3f94770002696c1e2104216f8313479c0aaa2d643d24001936426c600e07fb15c8005c046c059800f⟩,
⟨154,0x3755a6c125050023811808003c41c20c1054828012008703c8180040019,35,0x19082808bb80ddc02b033d9a6c0b8e128cd34012634ac348c749919d2a2a695c0b40c7b03e46978a3b800116f8313490b16b21fec572008d814a001e2aa87a49a76⟩,
⟨154,0x6eab4dc24a08003c41c20c1050021c0f2020,38,0xc611fc2b6e670c2519a57314848dc05c8c7a34d034843419a64013469a4d371a7628ee696c5be0c4d1e705ac801c0ff62b9000b8c6f990f0294634802000b3001e2aa87a48003⟩,
⟨221,0x19a212504702000fd07883841b00c806082a414009f0438180040011,33,0x180927de5480a91157c28105608b3b8f35241268b0d0b99e2338a507ccee99de33b86768a97812b2e7431347dc00011e70003c90b15c82a2a4674b590f49⟩,
⟨200,0xdebeeaf4d824a08003c41c20c1054828012008703c8180040019,49,0x14ef2a5e1be0cee80c8338c6860904918d109e2ee02ae050117a80b8083300dd06d017082e384a3024c69587490e911d324674a8a9a5702d031ec0f91a5e28ee3ee00008b7c189a3ce055512160236003cc6918df03085720b590f49⟩,
⟨360,0x34dc24a08c04001d00c105b82c01520a004c024010e05801c00dc040019,15,0x6774ce311fb254206301ba84a334ae011405c8c7a189a696c0079216⟩,
⟨221,0x6f5f7579d012504001e20e106c03201820a9050024010e079030016c040014,26,0x903906d29de2b1c37c1066015803742e384a3024c69580fb1a5728ee3ee00008b7c189a2aa8b590f49001e5720c6918df⟩,
⟨384,0x1bd7dd5eb1f53ba6ece889282000f207883841b00c1054828013e08703c81d80c005b,42,0x82b97342ffa2b2457790662b0443d46f78ac715964824864922f20da68b0d2119c53362379091119df33ba676ccee19da030447eca8a8c4d1f7000048210f38155466100c215c82d643d24d371a69⟩,
⟨386,0x1babcdd65dc49417e08f04702300e106082dc1600a9050027810e07902d80dc040019,23,0x481ca77906d0dee1d0c1eb006f0b24164016907410b8a1ca8d2b14771f700004d2c0b7c189a046c0078184⟩,
⟨221,0x69b849410007883841900c1050021c0f2020,79,0x3654b3597e82cee5fb42118da71bc8006c05f00b719c4253c7bf096c109848a03ba812b0a00419855e0ac720da481ca7785c70b7e1be039502d2015802d81ab04a30304060006e9a7b1ffa69b87561a690cf23ebc6909a5b07883ce008d98df31ca643ccc2014a001e0610d341a640190026874c8e9202d0634802000b32b9000e001716b215543d240018b7c189a3ee0a3b8001⟩,
⟨154,0x34dc24a08003c41c20c1050021c0f2020,40,0x234250786628d16305a611ccf699e515e0670c91f0eea2b1248dcbd610f701ba3a640b400c8013451dc7dc000116f8313479c12162d6400e0ae4002e0294634802000b3001e2aa87a48003⟩,
⟨200,0x66e823009e04c02400b003801b8080032005,3,0x128c0c600b9⟩,
⟨144,0x1bd7cdd09281c20c8060828412007901b8080032005,21,0xc0094615803ac80a100de3ab004806790236637ca7481f21d220320a8798d216f83134a3b8001⟩,
⟨64,0x1a6e12504001e20e1060821c0f2020,35,0x468495b941f246667b4ce19589246e5eb087b80901d320320a878cbc0134634802000b32b9051dc7dc000134b62df06268f381554003c90b002e2d643d240018038⟩,
⟨144,0x6eaf645a9c08003a01c20d906082dc1600a9050024010e08003c81800b004801c00dc040018,26,0x76401301dd25b048368b1d16d0394872017a9001e43dcc6f997034fe562490b0d2134e26290d341a6434bc695c3099477⟩,
⟨144,0xd3709282000e106082c014008703c8160040018,64,0x1ca438a42b005dd00e801e02f202b5085a034c22800991bc63698bd397a51c383ba004807410e5447f0c5219dd16c86718ce18184254256247dc0b7c189a3ce0555000f242c5ac87a4800309461848d2c1a5b007043dc6908d6934d23ee801718c531ca69fc7dc9a6834c86978d2b861328ee41080008040⟩,
⟨154,0xce883c01c20d905f02f01760b2050027c1000790348160070037,16,0x29445434a5e0b0a2a445ed05b20d211ad269a47dd0fb934d06990d2f1042⟩,
⟨154,0x364224a08003c01c20d906082f81780bb05702b01520a004f821c0f206002c0080030011,30,0x25710661fc43f986550ca819420268bd48b7c189a2aa86908d6934d23ee8c6f9a7f1f7269a0d321a5e34ae184ca3b904200025a94b590f49⟩,
⟨179,0x34dc24a08003f41c20c1050027c10e08003c8160040018,40,0x17ae2da03ba8b1d025817685be0aaa1e922520c87997034fe3ee4d341a6434bc41080008a3801345710d2b86132b5e56c46600cc101203134251861234b0696ca3b804026c600e00170003⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨179,0x1a6e12504001c20c1050027c10e08003c8160040018,25,0xbf80eea31d45ea106601662df06268f490006643ccb81a7f1f7269a0d321a5e34ae184ca3b90420002010051c0090⟩,
⟨154,0xd3709282000e1060828013e08703c8160040018,29,0x5d8195232a065080b301345ac87a4800312904d8c02004a30c246960d2d8038147033046600c4d2b6256bcae2009034ae184ca3b802e⟩,
⟨179,0x1a6e12504001e00e105e02ec14009e04c024011008704001e40d206002c00c0040018,48,0x29481b74774906d084c387005a0b1d0b9802a08330b68088a2f505eb875d13442d907dc0b7c2d64003c251861234b034846b49a691f746314c6f98e5321e65c0d3f8fb934d06990d2f1a5720841d043951a5b0c262aa87a48c4d⟩,
⟨144,0x69b8494100070830414008703c8160040018,35,0x17648330fe21fcc32a86548ca8194202cc04d15c4198028e00480c4d000625209b1803821ee34846b49a691f7400b87dc9a6834c86978d2b861328ee41080008040⟩,
⟨154,0xcd2092823810007e83841b00c906082c01520a00438180030011,27,0x5c50c2296b92e683cd4a979207242402d0b9d1477189a3ce00079a1834806918ac499dd338c4a8490b16b21e923ee000090f7⟩,
⟨179,0x34dc26712504001e00e106082a412008703c8164062018,20,0x13da40247f305e40a12313455504a30c246960d2d8fb934d06990d2f1a570c2651dc8210001⟩,
⟨154,0x1babd3709282000e106c03241820b005482801200870400180060018,28,0x134447f05ea19dd20cc6718ce1809a254231347dc00011e702aa890b16b21e92695c30984a30c246960d2d947721ee637cc879a7f⟩,
⟨221,0x92846017e08003f41e80e106e03601780a004001fc0ec060,10,0x57790571da05cd079a9a46343031345550f49⟩,
⟨300,0xd3709282000fd070830414009f04381e4040018,59,0x502094f13df339066c006e94af0baa1c243ba92120258176805a0fb816f83ce0555000f12904858b5904a30c246960d2d90f731be643ccc21a7f1d2433046600c4d2b8802680598f491d263a640480fb934d069906909a5e1ad269a47dd00402084000401c000334ae184ca3b802e⟩,
⟨300,0x69b8494100070830414009f04381e4040018,50,0x79604ad1b4c0fc842481d501f202604ad07752a4a2f503b7906602582df06268aaa001e2520251861234b0696cc6f990f34fe02680598f491d263a640480fb934d069906909a5e1ad2695c309947734d23ee80201042000200e00170003⟩,
⟨144,0x34dc24a08003841820a004381e4040018,60,0x24a04adcc35962133d4574cd0b1a14342a68607988e1c016802a0833044517a81d744d1072a025856bc04d00b31d263a640480fb816f8313455516b21e92000c00784a30c246960d2d803821ee34846b49a691f7400b8c6298df321e69fc7dc9a6834c86978d2b861328ee41080008040⟩,
⟨144,0x1a6e12504001c20c104381e4040018,63,0x378c06997a71c383be8aa218a41d9041987f300c933866930d230caa195032845ea85e40baa1ca8950958907621778a74950f197832e404818df318a69fc7dc90f734d03484d320d6934bc128cd2b86120c2651dc6268fb834b0696c555000f242c00b8b590f4900064d8c01c1a691f7401008210001⟩,
⟨154,0xd3609282000f207403241820be05c02c01520a6050027c12c087,10,0x88813182c905c6ca77952f338656dc95090f7⟩,
⟨179,0x19a2133846013009004001d00e205002080f00700320100050010005,11,0xb00c6100a13218153c0fd05c7024c14242519a56⟩,
⟨300,0xcbb024010007f03e01cc0e206402800f806002f0160080010005,12,0x132257c16009e031846580caa998132fe2fbc4cf04a3⟩,
⟨304,0x6b182200e806c032414c096048022010e05001800bc040008,16,0x1bca09f46d4044808c8026416102c00024003c2519a5634ae6978d321a68⟩,
⟨173,0x375424a08003c01c20c1054828012008703c8180040019,67,0x3bcc8361065025863145ea0130110a25b005980ad17702360ad795b10134149428483680b8e128c529012634ac3ff07488e99233a54543ab9a5734f443dc63d81f20cca6978d310f791a4669907bb0f951f0635686509a6834f63f547dc9a7e28ee3ee0000904216f8313479c0aaa12904858b590f4926c84d8c08d800f⟩,
⟨138,0x6eaf58fa6c12503c01c20c105b82c01520a004381e40b20370188080032011,25,0x120720da53bc55e06f80cf602287f3009d0a0214245000fb816f83134c6f814d31a469fc00781841d220004d2b9a5e⟩,
⟨138,0x24a08003c01c20c806082f81600a9050024010e0790300164040019,45,0x158224120374ce299df33b841b4a9792072a0253bc170014501140da0251812634ac695cd341a5e1a462dd4a3b8fb816f8313479c011b32e066100a5014d31a469fc0078aaa030802b4b590f491d323a480008671⟩,
⟨138,0x69b849410007083041600a004f821c0f2020,53,0xfe6040407e8d340da629de2f68d2b9a642f4a54bc8fe009a1de86774a0f99b1338c670cd0c12a12b1243dc045119d2a2a3ce090b0fba2084637cc87814d001e061074c816831a469fc0568040012000e001716b215543d240018b7c189a3ee00009477⟩,
⟨154,0xdd5ea6f37597712504001e00e106483041600a9050027810e0790300164040019,43,0x41b43a492071bc62f68bd385681dd03e947d500781fcc1d04169067b0e5417140c11a5628ee2df06268aaa1f74410808d800f31a4637cc72998434fe061074c8e9234d043dcac492162d643d247dc0001⟩,
⟨179,0x1babd916b1f3a226712504001c20c1054824010e07902c80ec06e031,2,0x80489ed⟩,
⟨179,0x1babd63e9bb3a226712504001e00e106082a412008703c8164062011,6,0x598fe60a0014246268aaa⟩,
⟨138,0x34dc24a08003841820b0050021c0f2020,50,0x798950100a60b800a280b30e5402d81ab04a301346860ac49a681a4269900fb01f2011419c474c8168030851dc7dc1a5b07882df062692162d6469a47dd10420002046cc62814a029a6348d3f80ad008000e0017000f15543d240018090⟩,
⟨154,0x13385e028011804001e40b00410180080032014,6,0x5eb8b680a70173029a8b7c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨154,0xdeb899c1820790348160082030010006402800a,13,0x55c1f5a2f5404d05c2071414d45be0aaa2d646348c879970⟩,
⟨360,0xdd589282000f007083201820b105702b014009f048021c0f206002c80a0040019,48,0x1320b006c00e1c1dec378c05b906d110a3bcc4b602e00eea0da02e385bf094605140931a5634ae6978d310d2316ea51dc5be16b21f74410808d98c5321e65c00a5014d31a469fc0078aaa1e9228e06608c4d1d323a4c0008671⟩,
⟨384,0x37afa6ece882dc10007402080f00700370180080028005,6,0x2ae0197149625683ba990f⟩,
⟨386,0x69bb2ee24a08003841820a004f821c0f2020,55,0x502094f13df339066c006e906d1de64848a8094af20cc1bdc5ea070903005710d2b9a561f706960d2d8b7c1e702aa890b16b2330833046600e991d263a4474910f702d0026851c1a7f0236003c7a483c400023134ad795b1011402b4048004000702520001802e⟩,
⟨221,0x6eaf34424a08003f41e80e106c030417c0bc05702b01520a004f822010e08003b01800ac0540180080032011,24,0x27be5020a57929e2c286720cd800dd20da3bcc095814528ee31347dc00011e70003c90b16b21e92637ccc21a7f⟩,
⟨221,0x34dc24a08003841820a004f821c0f2020,70,0xd211a142e683cd4bf197232a4a36988368099016e0aec6f18ef600a6699044215c434bc695c06e896c0eea48482e385bf05c00b481ab04a3030443dc0b40fb834c62df04a412162d643ee882118c5321e0534c690aaa19823300ad895af1d323a4c7490671013428e00451a7f015a010001c002e0236003c7a48003078800046268090⟩,
⟨360,0x3757ac7cdd65dc49410007e83c01c20bc05702b014009e04c01e40d206002c80f80640300178080038019,37,0x106d17de52707d21a181fcc635479a867b0d461b747680429084c10ac43604562a02165439509ab0b8a69585be16b231ca6414cc20e991d241d887498c4d15543d24c879a7f⟩,
⟨138,0x1a6e12504001c20c1050021c0f2020,74,0x92812b730d467a8a0f95d3342a684cd0c0f3102561734395005305a402d81ab04a302d041984420bd317a81c244b60a5121ee69a00c00d2134c807d80f900dd1d223a4c74c809a2b5e56c46600cc1147002280a518df31a46314d3f80ad28ee3ee0d319a5b07882df06268f381554252090b002e2d643d24001803834d23ee802010420002046c048000f⟩,
⟨46,0x1a6e12504001c20c104381e4062020,39,0x19ec7f303d713e811f405484a3013a02cc5001a582d6400b808d98df03f03a4406418d234fe3ee4d341a6403e44108020150f0114024001c000f15543d240018b7c189a696ca3b8001⟩,
⟨46,0xd3709282000e1060821c0f2020,30,0xa281da005c19c474980c8029a643cc691a7f1f7269a0d3201f229d2543c0450090008000e000794770002696c8210b7c189a2aa87a48003⟩,
⟨56,0x3755a6e13384001f00c105c028010c069,17,0x8b42a523ee44a11a76211c4244ce399de212069a0d32109434ae6958d2a9092⟩,
⟨64,0x34dc24a08003841820a805002440f2020,39,0x3b207988bcc1d32284050013b8054c4f0c1c6093c06b23ed445a0c4d1f700f1055516b20c0451dcd09908c34d0699084a1a5734ac695484918d234fe00e00170f381e92000c8210001⟩,
⟨64,0x1a6e12504001c20c105002440f2020,8,0x27420d3c0200fb800023d24001802e⟩,
⟨138,0x1bd7d37099c1500900430104040019,4,0x718284445a03c4⟩,
⟨144,0xdd5e9bb2ee2670f0067031810007083241820bb05882a414008003a01800820380100064022005,26,0x98212d91e3452bca8086f70e121ca81700180016c046cd2c1a5b2d64695cd2b0e99054c0d5855503c431a469fc51c0cc0⟩,
⟨56,0xd3709282000e106082800f2020,52,0x295e4d2c4d1057c0b0e16041690296000002405ba95c32b90330051c034f01143a4474982a606ac12880201970321e6348d3f80381f7000041e21a5834b641085be0c4d1e702aa87a48003211c42503011477331666acd09908c34ac6954849002e⟩,
⟨64,0x1a6ece8847823804101f00c404001f00e8058028011,5,0x426080e1a901e80500⟩,
⟨3,0x69b849410007083040f2020,53,0x108920d832d865489ab00805eb07dc990d31b46380d3f8fb031a06334c6618d205a41d041ab06f70af81ca82e284a229d2543c9ca8cb9007069ccd359a5734d06958d321a550c044250849002e15543d240018b7c208451dc6268fb800020f10d2c1a5b⟩,
⟨46,0x6eab4dd9d108003841820a0048821c0f0069,18,0x9dc1019128a348448f08d334d269e8af0170734dc69b081b9a7634d669a0d321a5e⟩,
⟨56,0xdd5e9b82000f907b03c41d00e1060828012208703080ec0700370120080030014,26,0xa9783cb2cae108cb0a968322024564d1619df333468e0d1d1704202a1580d2c1a5b34ae184ca3b9a7f279e4ee05dc1707⟩,
⟨64,0x2000fd07c83d81e20e807082f01740b805b02c01500a004e8250122087,12,0x27ce5a90ab51a3634744bd4b8210fa315c599ca8093cf⟩,
⟨138,0xdd5e9b82000f607883841900c105b02a014009104382000e4069030815807c03b01c00dc040018,32,0x1a42245cd348e291c6e2904833004029de047c09005870b0800e0b838fb51f706960d2d9a6834c86978d3f819611a6695c3099477001e4ee05dc0a49⟩,
⟨138,0x69b84cc24a08003c41c20c1054028012208701b80c4040018,29,0x10182e0e40e02f0808a0b96405c2cb085310aa292459a8f49320a69fc0170003120e4ee05010a1010c0000446989f7189a695c3099477⟩,
⟨144,0x6eaf34824a08003e41e40f107083041740b7050027c1380910438184040018,11,0x5ad02ef9319227451dc7dc00012d6a5454885919d⟩,
⟨144,0x37579a412504001f20f207883841820ba05b828013e0910438184040018,12,0x229e5bc4ced152f228c53bc04815151f7000049dc16b5⟩,
⟨154,0xd91669029011e08e045821c0e1064027013006101f00f0076036017008003e01800a0040010005,18,0x2d603451c12097c0520e810a8a1a901e8012e0baa00486909a6934dc6978d2b8613⟩,
⟨169,0x6eac1f20f707903c41da0b704001c80cc06403080f807601f,5,0x187e20cc3da03a296d7⟩,
⟨169,0xdd5ec884941f808003e41e20e106082dc14009d04881c80cc06403080ec06201f,13,0xe99140660c4054938729de28085080c4d2e063ee000096b5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨144,0xd3709282000f107083201820a8050024410e06101b00c4040018,46,0x4d012001521ca804818c73174245848989141a4269a48049a6e243a5c0c5390fb51f706960d2d800f0a6669a0d321a5e31be6394c8f9a7f005c000c5010a0006e2000447108d3177027dc62696b5154a695c3099477⟩,
⟨138,0x34dc26612504001e20e106082a014009104380c4040018,18,0x81c05e5203043c404816b5154a02284fb8c4d1e9200b8d2b861328ee000c00093b8⟩,
⟨144,0x1babd6469b84940f9078838418209c04881840700370180080030005,22,0x4f895a07b01df483313c01b4c05f809005d5189a3ee00009a5834b66990d2f1a570c2651dcc6f9a7f⟩,
⟨56,0x3591a6e12504001fa0f907883841820a004f824410e072030812406e0300148080030014,37,0x94f007000f42ed8da61ebe3da09e0150c2cce54047dc13cf27703dd4d341a6434bc0c3003c98f834fe06587b68914122653bc0480907189a00b8d2b861328ee000c000800f⟩,
⟨154,0x3757a6ece884001f80f107083041700b6058029814009f04e82380c204101c00dc060020,12,0x2cba4ca4cee961529ca54bca928bf417f41dbc3be94ef⟩,
⟨56,0xd37099849410007883841900c1054028013e09104380dc040018,53,0x12040080603c2ed858722766094c0c8f5f1ed000e0a8616672a0202688858fb8279e4ee059a970710fa0c2803c819631f069fc804921d1eea244c48a0d2134d269a0d321a5e29de02404f48fb50114241c4698c4d005c695c3099477000600047a4800f⟩,
⟨56,0x69b84cc24a08003c41c20c806082a014009104380dc040018,52,0x2e086224d1c0f682d0a62b8b3395010e781df45ea87410eba1ca801c14ef0120402490e830c1eea01e448989141a4269a44f497071f6a3ee0d2d8f4934d06990d2f18f8321e69fc01700030002241c626819611a6695c3099477001e4f3c9dc008a⟩,
⟨64,0x6eac32210007903c41d00e1066832416009102080dc060020,10,0xc43076f30d04ebcb371683345a6664cca93cf⟩,
⟨144,0xdd5ec8b37410007883a01c20c90580280138098048821c0c204101b80c0040018,22,0x2ee0ec0221604bc8831101008036980bf05d534b0003cc6f990f34fe69b8c521a6834c86978d2b8613⟩,
⟨64,0xdd5e9bb3a219108003e01e20e8070832416009104381e00c204101c00dc060020,22,0x4ad01d50efa4198c3f10332d0436988bd9a2d00806668ccc800f34fe4f3cd3718a4207069a0d321a5e⟩,
⟨64,0x1a6e12504001f00f107083241820a0048821c0c203801b80c0040018,46,0x2008f8219c43df4b3395011b6a1df421687411b561ca86f18da622161190211916022804418880804029de0240d3d1a6e206a40e06268fb834b669acd341a6434bc6394c961a7f005c695c3099477000600049e793b8⟩,
⟨56,0x34dc26612504001e20e106082a014009104380dc040018,14,0x80c1707008000e00018f49120e234cd2b861328ee31349dc008a⟩,
⟨64,0xdd5e9bb3a224a08003c41c20c806082a012208703080d8060020,43,0x599c7b40f5e2dae5d80b63877d12b821a84b3099404da63b41850f6a201201e44898914243a3484b819a6914e427a47da8fb800020048d341a6434bc63e0d3f8907189a0658469800f279e4ee0b5a8aa5⟩,
⟨140,0x1babda76b2334810007883a01c20dc06d832416e0b005002701300910438184082030014808003e018,25,0x16c824a03e40ccb831521fc01bc211873c01181c2409005d534d669a0d321a5e34ae184cc7c1a7f120e065800793cf⟩,
⟨144,0xda76b2049411c08003f41e40f107683841920c105e02dc140091043818406c018,16,0x1518444888796a52d7244182f9138c2fd031347dc0001279e4ee0b5a90f1⟩,
⟨56,0x1a6e13309282000f107083041500a0048821c040018,54,0xbf30da620660754c43094f2a5c1cf039b874617f42f503be906601204e1ca77808c2f683d780279a7a314869b881a90380e5440608a680402d6a2a9401c008a27703ee0d2c1a5b001e3d24d341a6434bc637cd3f802e0006000448388d334ae184ca3b8c4d⟩,
⟨64,0x1a6ece889282000f007083041500a0048821c0f0031,35,0x2ec88368bcf1f04622483310151efa3f74bb018312df25bd49c797b91f966290b838fe21fcc3f444fb88f71420280051c0c4d1f7069acd341a6434bc00b800088d3⟩,
⟨79,0x1a6ece883201820a804381a4090030,5,0x1a6913d234847da9a5e⟩,
⟨138,0x33a20f807801e00d2029,6,0x7e8893334d669a0d321a5e⟩,
⟨140,0x6eac49410007c83841920c1058028012206101c00dc060020,15,0x6768a9796fa17f41dbc3be973c2ec05be49c78c4d1f700004b8397b9⟩,
⟨144,0x3645ac708003f41f20e807083241820bc050024410e078,20,0x2efa61a0c079250249e493093d19eb2a7a68e0d1a9a43342a5d80c57102d21e24f0cbdc98a4⟩,
⟨140,0x3645ac8d3709282000f907083241820a0048821c0c203801b80c0040018,42,0xccd125921cc04bcbf00ec82a7c54948858da60e540754b7b874112b41dbc3be9066012062907dc1a5834b6003cd341a6434bc637cd3f90f127865c1cbdc8cc0011800b8d2b861328ee000c0008c4d⟩,
⟨154,0xd9183e41e00c1054021c0d2029,3,0x401849c921e⟩,
⟨56,0xd37099849410007083041500a0048821c040018,61,0x3cc0dba04802ea8423262a446092c919d22161ca839e16da15085a949d9152f17f42f503be90660120591c85219df33a866d8ccd0899154a0230c52009a13d25c1c04513c321e2013c020091a0070241c4698c4d1f706960d2d800f1e9269a0d321a5e31be69fc0171a570c2651dc0018001⟩,
⟨64,0x1a6ecd189282000f107083041520a0048821c0c2020,74,0x21b894f140025b00f50e291efa16ec2e086d630f42fa45f50c9b2c9441b4b8e0bb8085810b42150ab50e9e58447e10464154a1ca885211582d0644108b4114c279e3134d2d800f31ca6610d3f802e34f46890d1599c51bc642a4d370bfa2a5e6774ce310a73318671086418a42070670c8b515da34d669a0d321a5e1f70000481a95e00006695c9d090f0⟩,
⟨79,0x1a6e0c804701a00c10580280130091044021c0e2041018808003e018,5,0x5d713e82838d2b8613⟩,
⟨140,0x3757a6e133088443a1c808003c81d00dc06a03401920c105f82a414009e04c024411a08704001840b004101b80c0040018,13,0x14e80efa17705738ab534b66348c879a7f274266b0d210bfa⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨46,0x69b84cc24a08003841820a0048821c040018,73,0x17c9294e4be0b8c0f4f2c3a5ae4a960aa50118013c36e97b42f603d7c7af0e99085843f88a893c308c81d3c3ab8c961a42344c38f8fd11ace01005fd0de32a5e429c85499dd33d86630d1d99ee219069a4ce319c73388670cc521a6e22d440d481c10f027425780aed003831ca637cd3f802e34d669a0d321a5e34ae184ca3b8c4d1f7000040018f49⟩,
⟨56,0xdd5674049410007c83c41c20c806082a0140091043818406e031014808003200a,44,0x263c54bca89161422b06668bad96eb2de23ad488585cd1c521cb05dc0e9905a40d041c1014c12a004b43328d2111be238848e83591f700004329011b279e4ee0d2b9a68041251dc626800f2e0e69a4d371a76⟩,
⟨64,0x369dac8d4de68849421108e04001fa0f907903c41c20c1050024410e06102c0124028008,26,0xb759834333443f0880150108461be000c019a02fc083c6948da627805ce86268fb80002003c9e793b834d669a0b83991c⟩,
⟨79,0x6d3b591a9bd37668832217c08e04001e40f107403401820bc05c02a014009f04881f40c204101e00a0040005,18,0x62e0f7d1b4c4ba00c79663119c545ca89152f33bc6668ccc9996332a4ee0d359a68⟩,
⟨140,0x6eab5379a210886402380f107082c014009104381f40c20580248080028008,18,0xc019a041e34a46d311400df00f602119101001e69acd371a7634f469b0d34191c⟩,
⟨144,0xd916a6f34423010e84702000f107403401820bd0580184082005,9,0xda602fc598c37c171b29de69b8c521a68⟩,
⟨169,0x41213605b02000fa072036018408203c01b807c03a019,6,0x5298627178e1c2c38b1978⟩,
⟨56,0x1baad3767404cc24a08003c41c20c806082a014009104380dc062020,73,0x6a30d98166412f845508ae109c05485ae0e58013c0480fbe2d0468b4ccd1999332a02308328040090463f0cbc18da31a662e4c7018ff31d8633cc6698cc31a40cb85e0066a1a42235401c0b351f7000041e200120a66046c0170ff6279e4ee0d2b8a0214002840d39900a31485c1c81b800334d669e8d361a68041251dc7a48c4d001e69a4d371a76⟩,
⟨79,0x6eab58fa6ccd103c41c20c1054024410e07802080d8040019,8,0x1d3229900968aa928ee003c3290ff6⟩,
⟨56,0xdd569bb3a026612504001e20e106403041500a0048821c062020,60,0x2c7c5874b41152f012068b4cef0f7d33346664ccb1995022c0230521906509040100c7e18da319e6334c6618d2112e05a4197066a123a3484027803834d269e8b8398a434dc69b081b9a761f70000400185330ca4046c0170ff6279e4ee0d2b8a0034e669acd34020928ee3d24626800f⟩,
⟨64,0x7c01fa0f1074038419a0b0,2,0xb3b9863⟩,
⟨79,0x69bc0e205a02c0124022005,4,0x55a01c8043051a⟩,
⟨140,0x1a6e04801c4062029,4,0x145631344798948⟩,
⟨144,0x37afa6ece881c40d005001d00a4040011,17,0x98129e003c8491a55059a115862682c20578133819418f8318a0d5c1e204ef⟩,
⟨169,0x353a0c9063821c0e206f,6,0x6f90f8f1bc869a49271250⟩,
⟨173,0x8003fc1e20e806802dc15e0a9,7,0x488c8489a2e2d065948b2e95b2⟩,
⟨179,0x1fa0cd05682a4132091,34,0xb98186a29a852b0c23937226da52a4baa92d124d44448ad2936c253a4a7c9719a4425c84240cd799a925ca6710ccb139b273858ec97c15702c7058d0960146f⟩,
⟨200,0x34de10107883040c2029,63,0x15c1ba887d21b6564000799ea212268acd149a2e2ce45fd0bc897eb1b12369cbdf0dc11a443e307c78f771a963e707df0eba0dac3a645af101716e61a706268ebf19062aa8492090820222c6c49f906620da3fe8cbe997031f069fcd3b1a75314c69b8d341a69200e6994d33176b2d285da8bb61070⟩,
⟨221,0x37579d006082f40c2011,7,0x928007909234aa6958d2b8533⟩,
⟨299,0x6b244960f9078836c182061,6,0xd37121e2116611caf08f65⟩,
⟨301,0x1ac912584041e20c103c81840b4011,27,0x412c6c48da9045e003c4040de61be01efc700052715542c4471b8e801d7e40448369066329a69fcd3b1a6e2ecc5dacbb61070⟩,
⟨302,0x6082dc1600a9050026410e059,3,0x46c08e10e99⟩,
⟨325,0x6eaf58e0e106082a012208703c0184062028,2,0x4490f63⟩,
⟨46,0x34dc26612504001c20c1048821c040018,2,0x171395⟩,
⟨56,0xdd567404cc24a07883841900c1054024410e031,9,0x380fa83134d331a6934dc69d89ca9766⟩,
⟨360,0x124022009,36,0x254e3f4051c03b915a43d3426d96b215543d0cc308cb80c240ef4c531a6e34d25d546269a5534b0699cd3319c30d380f041e103c307880f001de036406b00d981b38375⟩,
⟨384,0x1baad3684001e20e106082dc14009103c01a406e029,15,0x2cb09c8138f2f723484d349a6e123a40dcd3b0fb834d669a0d3213b8⟩,
⟨386,0x364426712504001fa0f907883a01c20c105e0280122031,13,0x16d614066768c3f0e992a5e4ef8a9c9745189a5ad4b5913b8⟩,
⟨387,0x10007c83c81d00e106082f016e0b0050027c122087,9,0x183222a05ad0cd899df33b454bca8a96b5⟩,
⟨388,0x3757b22cdd668c4ce24a08003e41e20e106082f014009104380ec062029,31,0x280c73110170b3816d8714873e0e54060c0c9906603043ee07d096b2156a065800793b8320a69fc5010a00189a292455518a434d06990d2f1a57⟩,
⟨404,0x26712504001f20e106b034019a0c105f02e814009f04e024411c087,10,0xbf00eed2dcc4c648ce8fb81f423d90b5a96b2⟩,
⟨404,0x1b22d3709282000f907883841900c1050024410e03b01880a4040018,55,0x97c2db06a40e54065073b0da61c5201302a58193221817540901066198a591ca77973a030862e848b0d2134d24024d37001234b0696c2998ab534d069900cb000f279e6394d3f818034bc695c30994772d64000c5010a0011c431341b88fa117702924555002e⟩,
⟨404,0x34dc24a08003c41c20c806082a014009104380c4040018,16,0x1a4269a448b98a6200c48780ca0fb51f42697846989f7189a695c3099477⟩,
⟨418,0x4001c20c906082f016e0b0050027c122087,7,0x6774ccc152f220c545488596b5⟩,
⟨474,0x6c8b4dd9d108003f41e20e806803241820bf05e02e816e0a0048810406e031,10,0xd1696822722590874c96151406594459a13b8⟩,
⟨474,0x6df3645a6ece889282000fd07883841920c105e02e816e0a0048821c06e031,19,0x45ecc3699df2fd04efca9793be03b431347dc0fa12d6a69acd341a6434bc4ee09e798ab⟩,
⟨474,0xdd5edf3645a6ecd189282000f107083241820bc05b828012208701d80dc062029,29,0xa031cc4405c2ce05b61c521cf80c9906603b41ca80d10fa134b62ad4d341a6434bc695c0cb000f27706414d3f8a02140031345dc0a49⟩,
⟨476,0x1babcdd09282000c105e82dc1600a004c024411008701f00f00760380190090040018,18,0x76286980a8a1a90395055c21421754090106629de5ce80079a580c26637cd3f8bb8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨474,0x69bb34624a08003e01e20e106483041780b7050024410e07801d80dc062029,7,0x76881c103503006978d2b8fa1⟩,
⟨388,0x1a6e12504001e20e106082a014009104380c4040018,30,0x9c796d403085ee40ed01dc21e2065052489f7140028087dc1a5b156a31340cb000f277006004699a5e34ae184ca3b96b2155400b80018fa1⟩,
⟨404,0x26712504001fa0f907883a01c20c105e02c014009d,6,0xb5d152f2a025d14b5a96b2⟩,
⟨474,0x3757a6e12504001f20f107083041780a0048821c076030010007c036018,26,0xb0a914222ec6664cee99de2a581db80ca05d50d482ee06268fb81f426960d2d9a570c2651dc55516b2005c4ee0c879a7f⟩,
⟨404,0xdebeb2334826712504001fa0f907883a01c20c105e02801220490120060010005,11,0x1302ea8da603284f00d321a5e34ae184ca3b93b8⟩,
⟨404,0xdd5eb234dc24a08704001f20f207883841820bc050024410e04901f00c005c0270120080030008,41,0x5d5228005f0ccc8fbe1b4c67789df01d52a585b04833076e0328253c0ed025e0e54060c009000f189a3ee07d09a5834b614cc55516b52d646990d2f1a570c2651dc9dc18e5321e69fc2df802e⟩,
⟨404,0x1a6e12504001e20e106403041500a0048821c040018,49,0x760347041b88bb076e2c8e5ce8b9e0194317424588048bf2243c0c28180805006183dd41ad891312283484d3489e91f6a02187dc0ab5189a69a0d320196001e63e0c879a7f0300234cd2f1a570c2651dcb590aaa005c000c7d08184⟩,
⟨474,0x37af9a404e02600f007203801a409003b01c00c8060029010007c030005,12,0x62a34140378f8407a015702ea8120032c637cc7c0b9b⟩,
⟨474,0x37afa6e07e83e01e20e1064830416e0a0048821c0f006901d80e006e030014808003e018,29,0x117b30da6668bf4187e21464e1c0ed0a491770003c7dc1a5834b63fd89dc13cf1ae443c4c559035201240e0d341a6434bc695c3099477⟩,
⟨505,0xdebed3b4dd9d102080e806e0300148074010005,13,0x9f00423de44a7831506182ad4d359a6834c869780cb18f8⟩,
⟨509,0x2000fd07903c41d00e407083701920b00568280122087,14,0xbd810dc272267a8cf11a2d345668a497c168225ce59089e790f1⟩,
⟨474,0x34dc24a08003f41f00f107083241820bc050027012208701800a4040018,51,0x45eccef97e82a5e4ef8b5c961503fa267c4a7817c1f0440cc7be96671d900f5803781f90baa04800078fb834b05ad4d359a6834c84f3cc6f9a7a315640d40ed072a03444ee0d2d9a7f03006978d2b861328ee2ad462696b2155400b80018fa1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<103 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x8a01100218042007e00f801e803c007600e801c8037006c00d401a0033006400c4018002f005a00b0015802a005200a00138026004a009001180220042008000f801e003a007000d801a0032006000b8016002a0050009801200220040007800e001a0030005800a001200200038006000a00100010000 else (if page<2 then 0x10a021004180820102020003f807e00fa01f003d807a00f201e003b807600ea01d0039807200e201c0037806e00da01b0035806a00d201a0033806600ca0190031806200c2018002f805e00ba017002d805a00b2016002b805600aa0150029805200a204b002701f9009a0130025804a009201200238046 else 0x19a033006580ca0192031c06300c50188030c06100c1018002fc05f00bd017802ec05d00b9017002d805a80b4016402c405800af015c02b005580aa0150029c05300a50148028c05100a10140027c04f009d0138026c04c8098012e025804a80940126062c0490091011e0238046808b011202200438086)) else (if page<4 then 0x2180104085804f021404240840107020c041408201030204040408000ff01fc03f407e00fb01f403e407c00f701ec03d407a00f301e403c407800ef01dc03b407600eb01d403a407400e701cc039407200e301c4038407000df01bc037006d80da01b2036006b80d601aa035006980d201a2034006780ce else (if page<5 then 0x2a605480a88150029e05380a6814c029605280a48148028e05180a20143028405040a0013f027c04f409e013b027404e409c0137026c04d409a0132026204bc09501290250049c09301250248048c09101210240047c08f011d0238046c08d01190230045c08b01150228044c08901110220043c087010d else 0x33406640cc0197032c06540c98192032206400c7818e031a06300c501890310061c0c30185030205fc0bf017d02f805ec0bd017902f005dc0bb017502e805cc0b9017102e005bc0b7016d02d805ac0b5016902ce05980b2816402c605880b0816002be05780ae815c02b605680ac815802ae05580aa8154))) else (if page<9 then (if page<7 then 0x3ba076c0ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8038e07180e281c4038607080e081c0037e06f80de81bc037606e80dc81b8036e06d80da81b4036606c80d881b0035e06b80d681ac035606a80d481a8034e06980d281a4034606840d0019f033c06740ce019b else (if page<8 then 0x440087c10f021d0438086c10d02190430085c10b02150428084c10902110420083c107020d0418082c10502090410081c10302050408080c100820003fe07f80fe01fb03f407e00fb81f603ea07d00f981f203e207c00f781ee03da07b00f581ea03d207a00f381e603ca07900f181e203c207800ef81de else 0x4c2098012f825d04b8096c12d025904b0095c12b025504a8094c129025104a0093c127024d0498092c12502490490091c12302450488090c1210241048008fc11f023d047808ec11d0239047008dc11b0235046808cc1190231046008bc117022d045808ac11502290450089c11302250448088c1110221)) else (if page<10 then 0x5460a84150029f053c0a7414e029b05340a6414c0297052c0a5414a029305240a44148028f051c0a34146028b05140a241440287050c0a14142028305040a04140027f04fc09f413e027b04f409e413c027704ec09d413a027304e409c4137826e04da09b0135826a04d209a0133826604ca09901318262 else (if page<11 then 0x5c60b8817082e005bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4016782ce059a0b3051082cb05940b2416402c7058c0b1416202c305840b0416002bf057c0af415e02bb05740ae415c02b7056c0ad415a02b305640ac415802af055c0ab415602ab05540aa415402df054e0a9815282a4 else 0x6440c84190031f063c0c7418e031b06340c6418c0317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307060c0c14182013000a00c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f405e60bc817882f005de0bb817682ec05d60ba817482e805ce0b9817282e4)))) else (if page<18 then (if page<15 then (if page<13 then 0x6ca0d8c1b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d381a6834c06960d281a48348068e0d181a2834406860d081a08340067e0cf819e833c06760ce819c8338066e0cd819a833406660cc81988330065e0cb4196032b06540ca41940327064c0c941920323 else (if page<14 then 0x7540ea41d403a7074c0e941d203a307440e841d0039f073c0e741ce039b07340e641cc0397072c0e541ca039207220e401c70bc0071a0e301c5838a07120e201c38386070a0e0c1c1038006fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b8036f06dc0db4197036c06d60da41b40168 else 0x7e40fc41f803ef07dc0fb41f603eb07d40fa41f383e607ca0f901f183e207c20f801ef03dd07b80f6c1ed03d907b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd07980f281e483c8078e0f181e283c407860f081df83be077a0ef01dd83ba07700edc1db03b507680ecc1d903af075c0eb41d603ab)) else (if page<16 then 0x86810cc2190431086010bc217042d085810ac21504290850109c21304250848108c21104210840107c20f041d0838106c20d04190830105c20b04150828104c20904110820103c207040d0818102c20504090810101c203040508081008200840007fe0ff81fe83fc07f60fe41fc03f707ec0fd41fa03f3 else (if page<17 then 0x8ea11d0239847208e211c0237846e08da11b0235846a08d211a0233846608ca1190231846208c2118022f845e08ba117022d845a08b2116022b845608aa1150229845208a21140227844e089a1130225844a0890111c22304450888110c2210441088010fc21f043d087810ec21d0439087010dc21b0435 else 0x97212e025b84b6096a12d025984b2096212b025584aa095212a025384a6094a129025184a20942128024f849e093a127024d849a0932126024b8496092a1250249849209221240247848e091a1230245848a091212202438486090a121024184820902120023f847e08fa11f023d847a08f211e023b8476))) else (if page<21 then (if page<19 then 0x9ee13d827a84f409e613c827884f009de13b827684ec09d613a827484e809ce139827280b709c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d509a8134c26904d109a0133c2670090099a132c26504c90990131c1b504c6098a131026184c20982130025f84be097a12f025d84ba else (if page<20 then 0xa7214dc29b05350a6814cc29900dd0a6214c0297812d0a5c14b4296052b0a5414a029385260a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05150a26144828885100a1e1438286850c0a16142828485080a0e141828285040a061408280850009fe13f827e84fc09f613e827c84f8 else 0xaf415e42bc05770aec15d42ba05730ae415c42b8056f0adc15b42b6056b0ad415a42b405670acc15942b205630ac415842b0055f0abc15742ae055b0ab415642ac05570aac15542aa05530aa415442a8054f0a9c15342a6054b0a9415242a405470a8c15142a205430a8415042a0053f0a7c14f029d853a)) else (if page<23 then (if page<22 then 0xb7c16f42de05bb0b7416e42dc05b70b6c16d42da05b30b6416c42d805af0b5c16b42d605ab0b5416a42d405a70b4c16942d205a30b4416802cf859e0b3a166c2cd05980b2e16582ca85940b2416442c8058f0b1c16342c6058b0b1416242c405870b0c16142c205830b0416042c0057f0afc15f42be057b else 0xc08180c30106010c0017fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f50be817cc2f885f00bde17b82f685ec0bd617a82f485e80bce17982f205e30bc417800170194030817700ed01dc0bac17542ea05d30ba417442e805cf0b9c17342e605cb0b9417242e405c70b8c17142e205c30b8417042e005bf) else (if page<24 then 0xc8a191032186410c8018fc31f063d0c782d4c31d863a0c7218e031b86360c6a18d031906310c6018bc317062d0c5618a83148a070c50189c31306250c48188c31106210c40187c30f061d0c38186c30d06190c30185c30b06150c28184c30906110c20183c307060d0c18182c30506090c10181c3030605 else 0xd121a2034386860d081a0834086800cfe19f833e867c0cf619e833c86780cee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce199833286640cc6198833086600cbe197832e865b0cb4196432c06570cac195432a06530ca41944328064f0c9c1934326064a0c9219203238646))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then 0xd941b2436406c70d8c1b1436206c30d841b0436006bf0d7c1af435e06bb0d741ae435c06b70d6c1ad435a06b30d641ac435806af0d5c1ab435606ab0d541aa435406a70d4c1a9435206a30d441a84350069f0d3c1a7434e069b0d341a6434c06970d2c1a5434a06930d241a40347868e0d1a1a30345868a else (if page<27 then 0xe181c2c38507090e101c1c38307050e081c0c38107000dfe1bf837e86fc0df61be837c86f80dee1bd837a86f40de61bc837886f00dde1bb437606eb0dd41ba437406e70dcc1b9437206e30dc41b8437006df0dbc1b7436e06db0db41b6436c06d70dac1b5436a06d30da41b4436806cf0d9c1b3436606cb else 0xea21d403a7874e0e9a1d303a5874a0e921d203a387460e8a1d083a087400e7e1cf839e873c0e761ce439c07370e6c1cd439a07330e641cc4397872e0e5a1cb0395872a0e521ca039387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a0e321c6038b87160e2a1c4c38907110e201c3c387070d)) else (if page<29 then 0xf341e643cc07970f2c1e543ca07910f201e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c107800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487670ec81d8c3b107600ebe1d783ae075b0eb41d603ab87560eaa1d503a98752 else (if page<30 then 0xfb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd00061f303e587ca0f921f203e387c60f8a1f103e187c20f821f003df87be0f7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d187a20f3e1e783ce879c else 0x1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c40308051008200c401080110001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd))) else (if page<34 then (if page<32 then 0x10ba217042d885a10b2216042b885610aa2150429885210a22140427884e109a2130425884a1090211c42308451088210c4210841108020fc41f083d107820ec41d0839107020dc41b0835106820cc4190831106020bc417082d105820ac41508291050209c41308251048208c41108211040207c40f081d else (if page<33 then 0x1146228845088a0113e227844e889c1136226844c0897112c225444a014511222240445888a111222204438886110a221044188821102220043f887e10fa21f043d887a10f221e043b887610ea21d0439887210e221c0437886e10da21b0435886a10d221a0433886610ca2190431886210c2218042f885e else 0x11cc239447208e311c4238447008df11bc237446e08db11b4236446c08d711ac235446a08d311a4234446808cf119c233446608cb1194232446408c7118c231446208c31184230446008bf117c22f445e08bb117422e445c08b5116822cc45908b1116022bc45688ac115622a845488a8114e229845288a4)) else (if page<36 then (if page<35 then 0x1248248c49109211240247c48f091d1238246c48d09191230245c48b09151228244c48909111220243c487090d1218242c48509091210241c48309051208240c0c009021202240047f88fe11fa23f047d88fa11f223e004608f711ec23d447a08f311e423c447808ef11dc23b447608eb11d423a447408e7 else 0x12c425844b0095f12bc25744ae095b12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094b129425244a40947128c25144a20943013425084a08940127e24f849e893c127624e80450939127024dc49b0935126824cc4990931126024bc497092d125824ac4950928124e03204930925) else (if page<37 then 0x134626844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44be097b12f425e44bc097712ec25d44ba097312e425c44b8096f12dc25b44b6096b12d425a44b4096712cc25944b20963 else 0x13cc27944f209e213c227804ef89de13ba27704ed89da13b227604eb89d613aa27504e989d213a227404e789ce139a27304e589ca139227204e389c6138a27104e189c2138227004df89be137a26f04dd89ba137226e04db89b6136a26d04d989b2136226c04d789ad135826ac4d509a8134e26984d289a4)))) else (if page<44 then (if page<41 then (if page<39 then 0x145428a45140a27144c28945120a231440287c50f0a1d1438286c50d0a191430285c50b0a151428284c5090a111420283c5070a0d1418282c5050a09141028185028a04140628085008a0013fe27f84fe89fc13f627e84fc89f813ee27d84fa89f413e627c84f889f013de27b04f589ea13d227a04f389e3 else (if page<40 then 0x14d229a05338a6614ca298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a5114a0293c5270a4d1498292c5250a491490291c5230a451488290c5210a41148028fc51f0a3d147828ec51d0a39147028dc51b0a35030428d05198038146428c45180a2f145c28b45160a2b else 0x155c2ab45560aab15542aa45540aa7154c2a945520aa315442a845500a9f153c2a7454e0a9b15342a6454c0a97152c2a5454a0a9315242a445480a8f151c2a345458a8a15122a205438a86150a2a105418a82150029fc53f0a7d14f829ec53d0a7914f029dc53b0a7514e829cc5378a6e14da29b05358a6a)) else (if page<42 then 0x15f02bdc57b0af515e62bc85788aef15dc2bb45760aeb15d22b985728ae415c62b885708ae015be2b7856e8adc15b62b6456b8ad615aa2b505690ad115a02b3c5670acd15982b2c5650ac8158e2b185628ac415862b085600abf157c2af455e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf else (if page<43 then 0x16742ce459c0b37166c2cd459a0b3316642cc45980b2f165c2cb45960b2b16542ca45940b27164c2c945920b2316442c845900b1f163c2c7458d8b1a16322c5c58b0b1516282c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc57f0afd15f82bec57d0af9 else 0x16f82dec5bd0b7916f02ddc5bb0b7516e62dc85b88b7016de2db85b68b6c16d62da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b5816ae2d585aa8b5416a42d445a80b4f169c2d345a60b4b16942d245a40b47168c2d145a20b4316842d045a00b3f167c2cf459e0b3b))) else (if page<47 then (if page<45 then 0x17782eec5dd0bb917702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d else (if page<46 then 0x17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e58bca17922f205e38bc6178a2f105e18bc217822efc5df0bbd else 0x187c30f461e0c3b187430e461c0c37186c30d461a0c33186430c46180c2f185c30b46160c2b185430a46140c27184c30946120c23184430846100c1f183c307460e0c1b1834306460c0c17182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff)) else (if page<49 then (if page<48 then 0x190031fc63e8c7c18f631e863c8c7818ee31d863a8c7418e631c86388c7018de31b86368c6c18d631a86348c6818ce31986328c6418c631886308c6018be317862e8c5c18b6316862c8c5718ac315462a0c5318a431446280c4f189c31346260c4b189431246240c47188c31146220c43188431046200c3f else 0x1990331c6630cc5198833086608cc0197e32f865e8cbc197632e865c8cb8196e32d865a8cb4196632c86588cb0195e32b06558caa195232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a1932326064b8c96192a32506498c921922323c6450c891910321c6430c851908320c6410c81) else (if page<50 then 0x1a1434246840d071a0c34146818d021a02340067f0cfd19f833ec67d0cf919f033dc67b0cf519e833cc6790cf119e033bc6770ced19d833ac6750ce919d0339c6730ce519c8338c6710ce119c0337c66f0cdd19b8336c66d0cd919b0335c66b0cd519a8334c6690cd119a0333c6670ccd1998332c6650cc9 else 0x1a9435246a40d471a8c35146a20d431a8435046a00d3f1a7c34f469e0d3b1a7434e469c0d371a6c34d469a0d331a6434c46980d2f1a5c34b46960d2b1a5434a46940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a0d131a2434446880d0f1a1c34346860d0b)))))) else (if page<77 then (if page<64 then (if page<57 then (if page<54 then (if page<52 then 0x1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a86b48d671acc35946b20d631ac435846b00d5f1abc35746ae0d5b1ab435646ac0d571aac35546aa0d531aa435446a80d4f1a9c35346a60d4b else (if page<53 then 0x1b9637286e48dc81b8e37186e28dc41b8637086e08dc01b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4636886d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c else 0x1c1638287048e081c0e38187028e041c0638087008e001bfe37f86fe8dfc1bf637e86fc8df81bee37d86fa8df41be637c86f88df01bde37b86f68dec1bd637a86f48de81bce37986f28de41bc637886f08de01bbe37786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcc)) else (if page<55 then 0x1c9a39307258e4a1c9239207238e461c8a39107218e421c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e351c6838cc7190e311c6038bc7170e2d026638ac7150e291c50389c7130e251c48388c7110e211c40387c70f0e1c1c36386870c8e181c2e385870a8e141c2638487088e101c1e38387068e0c else (if page<56 then 0x1d1e3a387468e8c1d123a207438e861d0a3a107418e821d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e661cca39907318e621cc2398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e else 0x1d9e3b387668ecc1d963b287648ec81d8e3b187628ec41d863b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb41d663ac87588eb01d5e3ab87568eac1d563aa87540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e97025c3a5874a8e941d263a487488e90))) else (if page<60 then (if page<58 then 0x1e283c4c7890f111e203c3c7870f0d1e183c2c7850f091e103c1c7830f051e083c0c7810f011e003bfc77f0efd1df83bec77c8ef71dec3bd07798ef21de23bc07778eee1dda3bb07758eea1dd03b9c7730ee51dc83b8c7710ee11dc03b7c76f0edd1db83b6c76d0ed91dae3b5876a8ed41da63b487688ed0 else (if page<59 then 0x1eb404ac7ac8f581ea83d4c7a90f511ea03d387a68f4c1e963d287a48f481e8e3d187a28f441e863d087a08f401e7e3cf879e8f3c1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f241e463c887900f1e1e3a3c7078d8f1a1e323c6078b0f15 else 0x1f343e647cc0f971f2c3e547ca0f931f243e447c80f8f1f1c3e347c60f8b1f143e247c40f871f0c3e147c20f831f043e047c00f7f1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b)) else (if page<62 then (if page<61 then 0x1fba3f707ed8fda1fb23f607eb8fd61faa3f507e88fd01f9e3f387e68fca1f923f207e38fc61f8a3f107e18fc21f823f000548fbf1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf1f5c3eb47d60fab1f543ea47d40fa71f4c3e947d20fa31f4400047d08f9f1f3c3e747ce0f9b else 0x2040407c80f101d2038406c80d1017202c405480a101320244044808100f201c4034806100b201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f40fe71fcc3f947f20fe31fc43f847f00fdf) else (if page<63 then 0x20c0417c82f105d20b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d2098412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b1035206840cc8191031206040bc817102d205840ac81510292050409c81310252048408c8111021 else 0x21444284850109f213c427484e109b2134426484c1097212c425484a109321244244848108f211c4234846108b211442248441087210c421084190822102420083f907e20fa41f083d907a20f241e083b907520e841cc839107120e041bc837106d20d841ac835106920d0419c833106520c8418c8311061)))) else (if page<70 then (if page<67 then (if page<65 then 0x21c8438c87110e121c0437c86f10dd21b8436c86d10d921b0435c86b10d521a8434c86910d121a0433c86710cd2198432c86510c92190431c86310c52188430c86110c1218042fc85f10bd217842ec85d10b9217042dc85b10b5216842cc85910b1216042bc85710ad215642a885490a8214e429485210a3 else (if page<66 then 0x224e44988929124224644888909120223e447888e911c2236446888c1117222c445488a111322244444888110f221c4434886110b221444248841107220c441488191022202440087f90fe21fa43ec87d10f921f043dc87b10f521e843cc87910f121e043bc87710ed21d843ac87510e921d0439c87310e5 else 0x22de45b88b6916b22d445a48b3916622ca45908b1916222c245808af915e22ba45708ad915822ae45588aa915422a645488a89150229c45308a5914a2290451c0c181a2228a45108a191422282450089f913d227844e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128)) else (if page<68 then 0x236046bc8d711ad235846ac8d511a92350469c8d311a52348468c8d111a12340467c8cf119d2338466c8cd11992330465c8cb11952328464c8c911912320463c8c7118c231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b89170 else (if page<69 then 0x23e047bc8f711ed23d847ac8f511e923d0479c8f311e523c8478c8f111e123c0477c8ef11dd23b8476c8ed11d923b0475c8eb11d523a8474c8e911d123a0473c8e711cd2398472c8e511c92390471c8e311c52388470c8e111c1238046fc8df11bd237846ec8dd11b9237046dc8db11b5236846cc8d911b1 else 0x246e48d891a9234246648c89189230245e48b8916922c245648a89149228244e4898912922324444884910121f243c487090d921a2432486090b9216242a4850909921224224840907920e2418482c9051209240e4818902920424064808900920023fe47f88fe91f923f047dc8fb11f523e847cc8f911f1))) else (if page<73 then (if page<71 then 0x24f049dc93b127524e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c931126124c0497c92f125d24b8496c92d125924b0495c92b125524a8494c929125124a0493c927124d2498492c92512492490491c92312452488490c9211241248048fc91f123d247848ec91c9238 else (if page<72 then 0x25724ae095b92b6256a4ad095992b225624ac095792ae255a4ab095592aa25524aa095392a6254a4a9095192a225424a8094f929e253a4a6c94d129925304a5c94b129525284a4c949129125204a3c947128d25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d24f849ec93d1279 else 0x25f24be097b92f625ea4bd097992f225e24bc097792ee25da4bb097592ea25d24ba097392e625ca4b9097192e225c24b8096f92de25ba4b7096d92da25b24b6096b92d625aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba)) else (if page<75 then (if page<74 then 0x26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f263c4c7498d931a26324c6098b9316262a4c50989931226224c40987930e261a4c30985930a26124c209839306260a4c10981930226024c0097f92fe25fa4bf097d92fa else 0x26f24de09bb937601664dd49ba137326e44dc49b8136f26dc4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b) else (if page<76 then 0x277a4ef09dd93ba27724ee09db93b6276a4ed09d993b227624ec09d693ac27564ea89d493a8274e4e989d293a427464e889d093a0273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390271e4e389c5938a27124e209c39386270a4e109c1938227024e009bf937e26fa4df09bd937a else 0x27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c44f849f013df27bc4f749ee13db27b44f649ec13d727ac4f549ea13d327a44f449e813cf279c4f349e613cb27944f249e413c7278c4f149e213c327844f049e013be))))) else (if page<90 then (if page<83 then (if page<80 then (if page<78 then 0x287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff else (if page<79 then 0x28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f else 0x297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f)) else (if page<81 then 0x2a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7894f029de53b8a7694ec29d653a8a7494e829ce5398a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf else (if page<82 then 0x2a865508aa095402a7e54f8a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a542ca8515092a10541ca8315052a08540ca811501 else 0x2b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa31545))) else (if page<86 then (if page<84 then 0x2b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856cc05695b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac39586 else (if page<85 then 0x2c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c5 else 0x2c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f07652c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b039606)) else (if page<88 then (if page<87 then 0x2d065a08b4096802cfe59f8b3e967c2cf659e8b3c9678008059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb231645 else 0x2d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b411325ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b429684) else (if page<89 then 0x2e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c5 else 0x2e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c74b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b839706)))) else (if page<96 then (if page<93 then (if page<91 then 0x2f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba49748 else (if page<92 then 0x2f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917902f1e5e38bc6978c2f165e28bc49788 else 0x30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c9)) else (if page<94 then 0x30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a else (if page<95 then 0x31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a else 0x31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a))) else (if page<99 then (if page<97 then 0x32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca else (if page<98 then 0x32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a else 0x33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a)) else (if page<101 then (if page<100 then 0x33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a else 0x34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de33ba6770ced99da33b26760ceb99d633aa6750ce999d233a26740ce799ce339a6730ce599ca) else (if page<102 then 0x34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16342a6850d099a1234226840d079a0e341a6830d059a0a else 0xd3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 54, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6582) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6784, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank66506) j)) : ∀ i<6582, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
