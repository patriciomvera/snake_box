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
    let pair : Nat × Nat := if page<103 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x1c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c06022f8501eb04400c307f090107201f0c0303c0082418040301e32d2f32fb0208018620090809160c0303c00829130403019d5b2eab02bb552b4020080501c3041910040432de0266670205030708080a0401f630b61a1601901a160f11090601f630e601c0160a09070f0803019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d07040402e933c6710704040801020c0a031b02a201d920010f040b0803048632a9640a0c0614070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050303b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d060301b55b34ed1112130b0d080302bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c030905011868601807090305073f01050c0137a401020402040300,574) else (if page<2 then (0x33d973450107071f0702049d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f0702019d31a801e802080707090f09031c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e070301cf140d030531b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf051c010e11300b0236d7032404282506023484671040392f060333c609073048070a070b0d120e0c0304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a40200704028f01cc31d21d192a06082f2011100c0331e610010309020d14120e01030c180e0203b1030809270503018901e0019d3390070307070c0903070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d03150702018732e718686018070908072e130c02028d432eac02eb064238080f111f0b03019c31e128561107020f0821071103050e00,593) else (0x34e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c03040301e11c02041c0e1b010205033a03d61a02010c060201fc030309040201c11628030332c202e901bd022605032eef02b33d0183201f0603049d2ef003ac022a38031e0803028f2d33c60c0401a10604378a09200304180d04081d0b060301b632f5306e3a0504019f2138030433b101b7071921050401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803378a010603c0010603bc042510040331863b040801991c0c070301c13b03030402ae0201e01a020109030c0901049d31d920201155030117100b0b0101c020100f04030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f10040336a04338040117070c080208010231c604172107018806033c01031c01030c01032f8502b301e11e080408070136e6052b1421050203db2fb103a310542018070201bb061a2404033381500190030533ad01cf111c03110602110e050c140b0d070231880180043d3b080c070230a40482120e15050333ad01cf111c03090807021b02bb1601b119100f070330fa01b60c36070901060809030a09080305039b3a080715030507080106050200,515))) else (if page<4 then (0x32f7080f41073f490702018733cf58080b090201053f0a022d2f33f1026319060433fe17020501a70a0707020f060334b30198020535b219010e040301e0100b0404032d32cf01806022050433d1700c060138060232d10180700c0606060301d709100f0533060231863b0410018c050333ef0f020634e24f01190f083007025b01f72f8502b301801f192808032f8502b3018040202706023192743b1804042ffd01f90f09100f060432c51b03cd0214100807191f0a0236e605300f040336eb2b11031c050233fb300801c7040301af0848030301cf210b042005035a33de205137050434a601b730030401c027020431e121380718081807035b019d329b7c040401f83291473f040401b5019d32d8073811060301b5019d32df38030e060308130908040332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040402a338284f41050501c03008030401c1300707040336f22d0b04180502018732ff38019f09110e0821090331861f1c0401a11c0603019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a1708032f8502bb01c106191006036001900f091820010f080302bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050333ac101001a1040501c0011f030501c10619030502e9019d32d11f110f07030710010e0c02019f1c44030334e8200204019f300c240c0c050700,557) else (if page<5 then (0x1b22317030401c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a2003040187339d021c124e041b070a190b04019f30020501b718020533b101be11030501c00f1217040336de24190a12050302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f180106060204872f8503ea0c38050336f60c142404032d3488716c020a070c0803028e34e80722180304070237820c2c0202050236ff201803030114070102a5328804082f202907022f9002f8041f14240f1a080231884f350704311b2108130a0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f08092208020601900a060107010612210a02318a01800858180a0602328a5d030117010207080201db100e01020304070201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090201b434bd0265020c360705048631d978010205073302010301230d0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201b901e0080f0508030930080a02623707071a1a02040121020f0c010201f72f8502b32060018707023193681840570c050700,596) else (0x2d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e13080236da28020603a024020636fa081904060e1f0701318604374504082f202109022d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060331850185241802021c0401170a02019d5b30e672020c2f180f0a0a0302eb33ec03300c0a07100802318a018040200f05035c02fd31d9780f19170a0e0903328a260e0c171107091b090136de180c0c2c050236e313090314050301bb140c240402000636eb3c0204038c0c350c03100602038c044106090c0602038c0441060e07060236da250335040303ad0403082d050301c708111c04033191247428251a0a070808030b0201bb061a22040301bb061f1d0218060133d160100309062f070236de241a03140916070101c0201c0304039538040612030315080131b8019f181804033001cf12120c30060201e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b0090718081117080236d70711112e05032d33fb01b7030533fb420273040533f930018601300504182018030301c00120030410570a4f270a0e070334b3774903042d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f10701061014050700,536)))) else (if page<9 then (if page<7 then (0x1cb31a93030206711070231f320700804024331d9021c1f061a0a072b0a0101805b150c030917070201b333c50f110f38042c080336e6240c14040236da301d0328050103ad30ce3017100801a0070201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f0702019d2f8602d3370709212027090331b8018037030432f003e70718040401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c050334e8070a072005021f01402830050332f003a641071424060304872ee903f6102005032f8502b301804017050331b80180400116050301b72808180402029059019d31e170030c21070f110b0230a302a34d4b2830060334970807110f050201c11e02042e33e77c0417050401ef010701bd2001b61a080712070301b5019d32b926013007030e090230a402f10179300503019d30f12030501f08191f062b0b0331d601ea6901af040402a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030432fd28580827050433df01f8020501c01f020501885b34ed0208070811080330fc019008292f050402850804032d050403860d010219060707052d33b1280201c60f2404110904048631d97b0507370208080302e9019d32e0091b0c07020107070b0202a301af301a040331a93001873a04042d33f901df12080624070101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213320050800,597) else (if page<8 then (0x1e12d34cc1c09050333d1220278040f060236de010503941d07030336da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c010304040202349511020240050136e3080403040333d9770d060121060203a4180403113f06012ebb02a7287c0408100f30090233d23037030301cc31b850121806082f080331e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a0180083817050232b206083809020c070201f92f8502b301804f050333d4371803032f8502b30180400f083c0701432d32900a1e37210702328908182f2108103b08012ebb02a728018008100f3005370a0104872f8602e940412806022fac028c183f1811401808330a0131b87a060859050201f92f8503b337040303db31d45b09082f2a07023293441b12040233ce06084f040333ce010631b87a0640170a060231b86f0b0e1f3109070204872f8602e940040431b837202069013207012e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a93030081878080230b71b02ff4c0601080938090201f730cf0180103137060230a402cd0184010809182008022f853f02fc03053192740c2f1805032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f32067112b050600,560) else (0x4d0e25020502020f03100a02338c048a020f07050407050e0a011001d0100e010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120c030201de020e020d0504080210260201c601090608030d0f0b1024020206110031c204052801c3050104872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e1042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c070132f326020c670953070102b343020402db1b3d41040201b632fc20401822060232df02db1642281906022602b31842040402f63d380952050101b42d5a2f338c08403d06510a01338e08085428050202ba33bd145324050236da180409035006012e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090133a31812025a18040849090136da15020433af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336e31309030805022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012806022d34b2042054111f070236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f1015033818070202e833f21c070403028e33d1019c0211050201b52d33d004019405042d31d101f807113057090f44050b00,592))) else (if page<10 then (0x1c0201801060f020808000e0103060240030102a301c11e19072206013e01030e0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d06013801020801023e01031e01030e020803010401011e0102300103101002020e02020133fe1903050741060231a93001801030080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0c0335b10a130507300f0201070a0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c0380601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111050102d7502806010504061210060b00,463) else (if page<11 then (0x339e4906018022050501c020020501c11f18030432c402eb7c3f1110060402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a10080e0220190b04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c06015b019d2f8603a32f3f060330e002cb20510f0729070230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150505019d30e16001900f091f0f0a100a0336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d1003050302eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a060201895b30fc02cd1e064218031c073a0708090f010a290609060516070201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f28082104045b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f080332f70187170305348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080231a2183f0a072a2e170a1e0a033001a70907180821070401c0011f18040401c021020507070a10170a1707080301c01722060f02080700,597) else (0x33ae2901882718050331bc03f02e11040435ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a70e23030501af30020607051c0f081106044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027030608018720110405180703020c0807070333d47a4a030401b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb0180402010060233b628100f23100608013720010f0d02019d31911871373f0a0707090a0235ab021c29371807060b15040e0c04019d2eea02a718670180040d0805192603020c050502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d01328a183f0a071102150801019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060201895b30fc02cd041a60031c090f290c0333d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e001170102041107012d32eb018e2f3b077f0807050d0f0c0101b22c040e050e060201c0201807040301e0180304030e060131bc03ee112c040f06045a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060334a9780a021c172107042d33af01bb251807050c080900,610))))) else (if page<18 then (if page<15 then (if page<13 then (0x30100202100808030101c0201008070501400103200206030120100f0184040501328c010531b101051008473f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070101e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d050232f701940f0c050c30070136d70711020c020807122f0a0135a30e0119040536d70f0a0f08071907025c2d34a9780f09100807080a07280d01348701bf02080720060201e1170106051b0602029033cb7c072105052d33a95001a80711100f110f0a02039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c030040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b032d33a95001a807210f20080333ae29773818051c080800,511) else (if page<14 then (0x3d7010403d2010403cf010403cb01040c027203040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f080101af121e120e051a07013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e3380710050201b7181217040301c0012e030432f004b7020536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f06012f8602b27709404406024330df7a064f1101170c090201c12e0907040301e0010e090106050a080133ef0f190f191f060234a601af112718050333fe3a020401c0270a030401b70930010e050334a601af1127110504019d31a901af08092e0a0718090201f00807030213060235901d04387f0702180f090201b70c1e1e0807060131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad02040847050218084003012d31f11302b4110f121806080a5e0c03400103041c0240203e021e080101cb2fa1018801b63a0107019708025f01031030020220200202380810030140020e03013808090300,499) else (0x36da0106038f0c41030436da113c030403982b11030436eb010603ad010603a5010603a00106039d01060398300c0309180601542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060130e11c02d2019f031a1c03040d0a0133fa0920030533fa1a0807051b150702048931e1045c41050304872d31b604702d06032d30db1f1c04019c21070331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050401d101f93f0a0710060401eb021804140403070301e11b010204033501f901e0030702fb5e020702ae01aa1c0218021a0201090a0201fc03030608050101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090101c020100f03020c070036c6010134e3010133b0010132bd010130010122010101801d020110010101fc03040e040101e01e01090b0501040101020b02002ef002d13207230204081f17024e0c0132dc50301f280502038320181f160a080702019f2f8503b32721073f070103860d0102023330070131f3120e78040201f9010d010918160a080231f320710726050103df010403da0c02220a0500,483))) else (if page<16 then (0x3a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010907022f864503c7041a010306080201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf7e026b06170702027e6010020d0603018060100c03050302bd60120a02010907022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c030306380701048631d908420234060c2513220b0134b02403641009020405170a0236e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b410309180c0800,467) else (if page<17 then (0x31e110019903022eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f09040231cc200f091a6a060301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e02400301018001032001031001030208020201f00f043804014001021001020220020108010201bd4101180401201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702451731e202087d290702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100e020f04000180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6300e0109180e0700,420) else (0x2f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902120e0a18040302060202040408030101bd12111f0905060101bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4002020382200b02137906012f8501bb01af141d280602318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac02f06a03022eac03ad022b040203ad020c1f6105012eef02ea404604022eef03aa083e4b050101e0100f03023c060101e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a27050132ae01801f08194808200801038a10086f0c050301c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd09681804023381107613040201c0300f030301c0350204020a02290a09060201c03f03020418060134e7030840301f11070131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b04032ef002ca2028180713070403bb0a68030301c0201f03020c06011731c2202066200b100800,515)))) else (if page<21 then (if page<19 then (0x4330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e0908050259019d31a9357a3f02080709020206020201c0300b030304041803012fe13001c0030c09180f0910085f1009170f0136d830020636f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090232bd61020c09085a061f0504380c0232bb7010124e1f09013709020180600718051329070202ff2d2eac02cf0c10601f07201a0b026e2f8502bb6858050402a132200717014f20080302a5328604480f09081008026001900f091f1a0f070233fe21020536ef180f18040302e9019d32e0091816110703309f01a90f300a0e090f080132dc01af180f0a11060240010320020e030132d05c643e0d0501338b394744040201c708300321050201c00f3003061b0602019d31913001900f28080a1a090230df03d10408070c060236eb3c03090705022004020202a5328a480f0504081003090202e933c618103f0a0605379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172808110800,512) else (if page<20 then (0x60019b042216210707024028170505180605080101be1d021c010207070201c02018070302140700368f0101018001012ed41c038a5060050103db328f045c50050104892fd901c91f0c05070f1a19270b0202eb2fda1b5101fc0254070502eb2fda1b02cd0202523709084f0b0130fe02ca10304818074908011b02d1018903031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03012c5b32ff01cf08090e1108025b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080132ac245b20081949070231f06f1009170a26070133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e05032c015a33c902018308090e11191f110d00,481) else (0x40415030001872d0187019e2d5b2fce01af490722730c0132ef01020c2120101a12140803410d01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d4010503a10105039637020432fc7d033404045e019101f807050c2c070407061b1c040401c304021804050336d703091820010314080236e3390301130502039535030404040395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a090507025e04038c0736040f0203100a0132ac245c5f081a070107100a020c3303020202020608040c3303020406020c040c0a010711070903110c1b080201bb06020601c0011f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080301e00b0218041405070333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070131860180041b221a0522080201c0201c0303060601028e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090231a76977201005025e04018d01f807112a02040f0503080d0201e32d34c70711480705140900,538))) else (if page<23 then (if page<22 then (0x1c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070201804d022f04044001883601051c1e060418600b05018040380601051c07014201b60711012906010e090232f11b03d2123007071308010180403807040301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040336fc1d030417050336fc010701be1d030912050301bd12110f0f0109070101c0201e030403aa1d030912010504080132f901b221030334e807221807031607000180010131d21603071007080a0802041c02720401600101080102044002012801012401011e0101100101380802013288018302023c04150300,434) else (0x308a01c02018031606022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f807020512060103020c30070133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f060233d6084f07091906012f85028b43250b370e083f0306080c0230fa5f2020213f0a0718090130a303a317086110060130881c02ca1f2030060430a402ca0f10190719080f0a670b0230a402ca0f102019080f0a56110b0230fa01a20204183f0a0710090230a402ca030507101808051c040b0a570709100203f12ef002ca3f040607100807090149020103060e0408140131e120018503023288010431db047c030231df40037a040340107302040501329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020238082003010180010340010308041c030104c010170300,521)) else (if page<24 then (0x34a2202001801018060102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f31040201872d31bc03a6483818070210010230a402db01c0030335bc03072a040330fe03d24108040301c01f120707050232c401e70a08061006010830481f07120f070132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f0303202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f110703107040071812071008022f8602a3101c018b1d2b0907090101804f260a05130602028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d011907002f851a02d0091b01a506012f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c040230a3038a02022505022eef03902303022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a201004022f8501b301c01709220579080131fb18087104012f8501b301c0173970180700,516) else (0x232cf01f807110e06025a33d77908100741070134af1301870302028e2f32f5306f050233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c03015b30fc02f1423e01053b080101f80106121e0502348101042f33d4019a03032001030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040233ef0708090720060234c2087803030851271f040232f70187161a0402590e20030302ea33bc1f310718060234b377221628050132be0e0377392706012ef003a33737040232ac01b0103f030202210801329118020333ae0612030333b80e6f0302400102082002012f8602b201c10e111f0601348818103060050334ab08701f2a050201ff050d1e12050201a0070a0720050331b2018d0208291d060330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e190300,452)))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then (0x1fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801018040201c030501403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c0202030102b001c00204018040201e04024331dc020431df40020431bc207d030301c0201c0303200c020e02011b070004b1010101c0201c030181050136dd1c02011130060134d4350321040136dd010503920105038f0105038b3c030918050131b2018d0208291d0a1706090101bd0a160a18050201c007160a1701051a080033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb04110748190600,447) else (if page<27 then (0x2e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f0701028b01c718201113060131ce01bd0a4651121107011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f1468040230e203ee11074205020180601f060b310602338f6030072a0502038d0242030436d8023f03041806022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b027105022ef002ca2047080a690702019d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101fc0309191f21060140201b0300,470) else (0x20838030120010302100202040c020208083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d23070201fe0109052211060201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020201ff02160626050301061e1d030418070136da221d030913060132ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f0303202002030132bd6f20044d1f093808020180601f090906290702019d319101804048050401c03f06030810011f080032b201023287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01e01050438060101e01f020501fe0105040830060102ff31c2290807090f0a3f2a0a0133ac067d1f040102eb1b021c041f030914090101c03f020501fe0105040810060134b1100f0301039023084f20031e07000180010134e801031c0440030103f0010204023e030134d66b04073905012001030408380301200103041002020808301d0400,478))) else (if page<29 then (0x35f7630c10061d030a11090132e102c908018841050202e933c610121e38060230a102bb01802f18050330e60180430419050235af3c473804032d34e347030530060301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f30040402a532860408400f09070334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030634a5047720040601c31c2003052d35ad018b0918030c030609030180403f05040401807f020601c03f020634a306087837050602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c5738200a070335aa08380180040534a3060878370505070301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230cd0199100f300a0e090801308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030102043c03012008381f0400,551) else (if page<30 then (0x33862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c0202080810030113381070040233840847090847190721090002e9019d329118101860070130a402ca1f204859060132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f401107203909015f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f09013709010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101b543319742021c3007032d33e960220e0706020180601f0a080629070132d903fe0f030d06030909260a01018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c070135f760031c06031a070335f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a018008391f0502432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e050517200800,586) else (0x31c3302047040232b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020430a402f043030428082f030231e40718050c2d060203b101041028020231f0054a0a040340031518030726070203c401032540020120043c03010180080202040438030120100202020e0202040c0202080830030131d702f21e7a04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502432fdf01b7090f1101170708500b02712dfe03bb030332b20e020332860104329c020c03032eef03b30204329c060204328801050204084f04022f8602ca20291e080a070332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f030320202003010701090e02170181070202b1261903050c03140a030c09080803019d309101c046030770070234e70b07691f210600,393)))) else (if page<34 then (if page<32 then (0x806020301030c21200127060036e1050a180623060136e1010603a20106039e010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e010108040321019b05022d34a107111020018f07023c010238080202040425030033a74f0d071031060136da0c09030434e04d0190030536e3010603a40106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060202cd3e050330050401b70a260a0e050231c2027701051c1d1108035c2d31ba01ef5001a8071130080a0301af12020501b70a300707050235aa1237030434c90f053408010605080101c0300807030224070001c03f0307040302ca4302043f03010607018f06010180010102d0182a0678050132fd40080b020c060232b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01018b01c018271805042704141809670601270414180a66210700,462) else (if page<33 then (0x32911868030201b433c30c04590502019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa1076030232a302046d13050133b209710303370920510612060130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0101e433e62019170a0f1730090a0130e101c829060802021d080431fe01c828010e090315160a080b0132cf30100183040233977902026f32aa205906050132d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e010917060210010230080202020802013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f05027032a0043b0408500414090230100202300e0202380802023801030801f702051a08270602270a00,421) else (0x36a03707142e05035b019d31a9382830302e0307070b014330e570503807051b1424120b02400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e70502041607056c0a0133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080132ec3f0604170f0267080130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090134aa0731192105023288380401050203190c015f0b0133c6225e0301348819210f50050131fa104148040101e15b7131f01008081031070809400d0101f008020506020703023c06012eac038a10563305015a33a026182f1029070101cb30a901c0032e303f07022d5901f731e9070702212f010a0c04250e0201f0080721040201f00f02050609020501f80703021c20060132fa310a1307045819080132fd407118280500,512))) else (if page<36 then (if page<35 then (0x33ef0106018732cf01f80711050433cf08701008070731080134af020c6407070218080235a307070c0e2f060135a30721012e05012d35b8020301e334de020334860103358c010433d70187020332a013029d0f2103130a47090310010335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee0830040233d41f180303308803ee081020050235aa08091017050233cf0801800f180818070135a301020c082b02130801319c435f0302400102081002015c2d33a90180780a023c080201b632f134480721060333cb04086a061018200f09015c2d33f82b0204780742090202bd32ed0f10200a170f190f320b02018d01f90608090e2307022d33a901f80721050301f807120f040334d231780e0e0c21070235a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130a402a3604f49050230e203e7070841050230a402a301af301905022d34a30711101a070529024f080c023492370742040336d70106038d0712300707290700,485) else (0x45328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e3584080187040233a75f020234aa092f19211e060235b2721d030235d3010334d0010333f6010334b301045d34b1020433d701040377020301b633a54f10040231d908780f040234b3010433cf087e030335aa070903022d35b0020334d8010333fe010331d90187020334dd018202030134a93057040308010335b1010434a901860108040233a102913058040301e334ce090740050110010308023e030110010308043c030132ee103060040232ac018047183805012ef003bb0a0d1e32290700,411)) else (if page<37 then (0x319001a20e103f0505070234a7010901882d34a3027c07080918180107300d00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a200602070132d7780870081004171d012f0b003390010232d301024332d102024332cf0180030101f00e010938050101f00f020401fe01091820050132be02087d040231d76b3f030232c2132c030232c2142b0c0401338a01044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a501802c0400,380) else (0x339f1d1040110f09070201f00f03020438060132ac018047183105015b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c0780843041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f040234a5021b682117060201ff030607040401ff030904110f060230e601802f14040811070103db31d260063720050c080101f730e1019f0838110f092e0a0a012f86028a019f08191f29070232f37c0708091818070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607020180403f03020408070131f32071030232840f280742050235aa080801b0040335ad023c7f04034330b701a2021c050431907f2008190504432fdf58682001170711080a0430b85868170a1e1101073f0a03018041023c040331cf20200a0707220f3709030e0901090e0f0a07300900,590))))) else (if page<44 then (if page<41 then (if page<39 then (0x18181f0302019d018831b0030431fa17101018050233c6221540040110043c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a030203d9010502bc019d31e1486705022fa002ba35030205175f080235ba48184f040230a303a322030333c6180a4504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f03031030020231f201d429020c0c24070201bb440908101b060234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050101800103400808030134a2202048380a0631080031bb0304080903110c0801900a0131c2310f0189040131f3120e78040133d0381921570501018858338e1040115007012d592d32ab018f100849080401862d32ab018f1040110f0938300b00,445) else (if page<40 then (0x319802b8112a070e06040e2a070502072107037501af113106080e1308031e2005050707090a0e01510b0101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0131f006030f2907392a080133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a100a030302040105020a060a090305040105020a060109560a02071127030205070722470a023e01b70a07070907120e1110180a0d01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040436f8010503ad04020436fa021d030336fc100d030905012d33eb018d02200e3b07080201804f20030501805f10090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f68050131bb1d02ca030408090720051c0f600d012ee902e73f18090712070202b70216181226060303da2eea1c02d910190719170a560b0133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a303902b030330a303a3181f40310600,519) else (0x1f8030413020a02041c0902018933a901f807110718070333a90188700709180f11080235ab027c07110d1d030301370b0004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f07020a01b63f030601070a060a0a0231b601f509060c070960080131b601c03828015f060102b2232005110603070a560a0102e70707070310060302cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c038020630ca02bd0e0208070b0601052b0b024201b60711111f01111f0902018701a60f08200a07070a180a0201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f070710050302b803152a040501cb38071704043c01071e21070704053f070304090712070201b7182603057a01b71b230a050401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b7064208260251360800,567))) else (if page<42 then (0x1ff050d0f0f0502338649781f0a0e12070132f95506570402338c42061f3805022d33a3019d180b070710010e0a080e300e025b01870233c90185080927080232f30183081020050201fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d060201ff0e0a0c040333ef01021f02011a070234a20f31482105032d33a901ff080404348821780e011906035c2d33a901807818060434a24048030535a3010633ab01072d33a901f807110504019907070a040433ab01ff020633d801857a080910060334a57e07130e050333cd01831809040301e332cf018078180e0217080234a50185180a160502018d01f801060809121508023485018006731e0c14070235aa1818030333e76007190611060335a307020535a406210f040301ff081a0e080a0601400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e04035d2d34a02020410f161d0902420180360710020f1a080201fe01110d0a19060201fe011117081107070135aa1030481e1d0205080135901b027c0e050435a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e070204010201fe01061b031d0304080130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c0600206348818103069050333d401f80711102001370800,534) else (if page<43 then (0x3f17130cd3c1818103f0909015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a070180090140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b30f0840040334b3171030194906012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030135ad020183030335aa1030030435aa202048040335ad018104113105010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134a2103069040234ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b072106022d35a4060819050201fb04080910050208105a06200806025b33cf0f2020292607035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a040401f807070a070702041d090135aa2020483005022d33a901f80721050333d4730711100f12370800,500) else (0x38080201018002060301040101019d31de7a3f0139060032c63007290710210a4e090131bf0450280a3e060131f501880f084019070938090131f501882848071031070135af7c07030e050201f80703020c050231d9780d030301f807060b30050101cb30d90180302028070513290a0133a748071f040233ef07031504035a34c9020633ef0106018732cf01f80711070722080130a102b301800838050201f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030435af7c07030435a30106110403339e3111710e050301f80705030401ff03020c040301ff060b0303018831bd1b02ce2c08381808090a0333ab01f8070a0710060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a307080b0e050201ff030e030d05022d5b32b301ff0918203007090535a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07110e02200a0131b801800839040201f807050c040335802d0183030501fb04080911050234a24048030401f9020421040318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073005020199071020040233ef071f030301e332cf7a027c07110e110902019d07031e040301ff03110d040334b201800870100f07020f110a0132a4200180410f0f050c380900,533)))) else (if page<47 then (if page<45 then (0x348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206014c0311110b01020909090101fe011110031a0607016a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b070235a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101807c03030301807e020401fc02012120050131ba081870091816070132ca02022013050131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e0370918085106070102bf32f07c010c0233043a090001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020030101ff0c1014140501329b0e67030202f03310570402404008390400,497) else (if page<46 then (0x1ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010102043c030103f001020404380301040c02020808300301019d329b096c040230a103a20266040240400202023e023f040001fe01050408050201fe010c053005015b32c8018e2226280106030d2b0b0135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c11070134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005015b31d902c901880339060138010132df02ce0183030e2b0601404002023c040201018001034002023d040034a2202047010203033509012f33ff0184067203030e080235af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc0303011d050201fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900,516) else (0x503042d3034018c0c0309030b11080908026e12012ed44202a50f4805023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b08022ed402e70f410704650701030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b07050401fd0f3005020218070201c03f030e04035d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b126190a040426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040207029d071f19071a070330f301f92620040501993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906124e0801019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a07091809031f05020a0f070a110e0901470c01019d2fd502023801c003041f021e020711263a100132a7102831040101ff0302040830060110070220071107120e10290b012ed44302b34828202107010110071108032d07041f090f08030e1f0a2720400b00,612))) else (if page<49 then (if page<48 then (0x34d00105018732cf01ff11070719070134cc0c0c0c040235af7d0c120818060133d40104318a018008380402318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c030534881d018303045c32fc0185730705042d33a901f9030533d801857406040435ab027e0511050333d77106090805032d33a901f8070a0710070201990711020e050233cd7c0715040334a77c07070e0c17070101fb0411030301ff05030911050234b3010501e332cf018602772101160801318a0180082f040334cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070135af01891203035d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f0c060102ea0408090d0b0303092110440c022d32ab335301ff0513095710250b0c0133ef071f030333d10197071104022f8502b3018040040334a506780e040434a70183071a040301ff0503190f050201f90611110e08060134b21001800303104828101807060133ef0711101106410700048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df200302040870400800,503) else (0x38a0180020140027e03014004020202027c0301400878030140100202020e0202040c020231a937290707090602080870030140200202021e0202041c0202081802021010600301202858030132f93d180657050101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810493f06015b34b60864023e060103105f04040202023c030134a30e6f08040202060202040438030135d806185f0937060135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d35aa0302033006012f33ff018a7503010d2b080103d931d95047040235d80677030331cd02830816401a200702021e0202041c0202318a018008170403081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f3039070201b630a102db2750191f070101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f06022e33fb08100659111619410a00,446)) else (if page<50 then (0x3384403703032f338c092807090f0a1509034031060228050135e2202f090721060101f008020506020703021c06013393014039090f060133964045030201e0180703040612060103020c070132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800404030110100202100e0202180802022d328402a7080642570703180103080103020602470400018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a463208022001020801020410020160200202700103101002027c0408030133f006021d11050210100202100c020218010308080202180103080103040404030101d127020301e010080403050120020245040007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700,397) else (0x33d1010401e333cf019e030333d413018603035b34ce020433e7671f030335bf010434e801045b34e60204348e010433cf0197020434da3037070110060101f801061111050201f80712060a050220010308020e03013680361c0d04012001030804020233e9630c19030c06011b02cc02018c04031b02d10189030331d86b01ff063b072807031b03cc020c04031b03d109200402081802021b02d1019903031b03cc021c0403101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e40080131a701e00e0a37120602338e092807090f0a070201b5338c290807090f03073f0a0132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a480800,417))))))) else (if page<77 then (if page<64 then (if page<57 then (if page<54 then (if page<52 then (0x3201ae0b070d031009160a02083b0d0132ad181b03cd02300601181b03d1030218038666030230b71b02ea1057050230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e03022d31bb01e01f0603083052024c0b0001800101181b02d1018d22050104010202100201602004030101f00c030301701002020c0202030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020331d90801870302019d31d9503f04025b01b333c6030434aa50221d040235d301032d35a8020333f6010331e17710030232f50878030335b250300f040233cf06027e040335aa0104038c010432fd284f0709050235db01032d35b0020333fe010333cf010432f50187020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820060110010308021e030110010308041c030134b177070207051b070130fc02d813483f050234f901032f33d47a030302eb254220040210100202180810490400,424) else (if page<53 then (0x1c01030c040180030110027e0301200103100878030120010310400202083840030101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f410116200802601c020210100202700103100c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070132ad1802e5083875060101db150c03031d060301e7090c0309171c070231fa0201de100216270703031107150309081f0c450a012d31cf4001a01c0606181c090202b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c300a025b33c7030c090c0606030c1124400d0102c4040c020d0405330803090f09020a03041907180a3b4c0d00,485) else (0x180010320020e0301018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101f30d0304020801090c1f0203480d016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e0601380a070201f00e01054102390701020c090a0f0247380801018633a3200807110807220f2a0b0101f00e0109184e060003b20102039a010202fd01804d0300,408))) else (if page<55 then (0x1c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f302018003012f33e60810311f250701038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d0302349901850202349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c025b319702c80711073110010e230b02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a00e510300,420) else (if page<56 then (0x60200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d001045b34ce020433f6010433d47a18070159060032e102c9107821050134a22068041d050101f807030e1005012ef01b018801a70f31181020180a0201ff030509070958070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722070106022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c57380408550700,383) else (0x404180301080810030103f1172ed902ea1f025e025f090001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b06026020020234cc0103041c0403012001032eea03e7051902025d070035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e050131d940103604012eef1a02e120100f09012c090102022003011801012eac03a3102716050135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f07010a07070907122e070108021e03010804020202021c030108100202020e0202040c10030130a40383303708590600,423)))) else (if page<60 then (if page<58 then (0x1e01f060b040401ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a090201f91f06031a1e010936090101e007180c040501e01f0903082d0f070208090706400208310801011e09080f2106051f03020c121e0109082e0a0101a91f060b33112c070132b101be2317071106021f0302043807030e2809015b33c7180a0202030a04200a033818020301020b0a07090807120707220c020711070c050711181909021f050c03071f0908010e0a1807034201ac0a07090807080a07070901180e0201021c091a10020c0102160b0231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f08031f05010b0f0a180e0803011e0a0737080a070201c10e020f0306100a0717010f090d0202b00e010907090f070502b00e0a0709080729180903011e05020b150a10050a0901270d0134c20103135a26030118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0130fc02d31868040233950161030201e333ed01035e18060134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060135ca67070108090601045a20030335ca6e0c020460060001805f0200,601) else (if page<59 then (0x80870030130fe02d208161a60060108380202103040030101b534a5047720050102021c030135ab027b08040202060202040418030102e9019d329118370502280102020e0202040c02020808106104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e00127040430070201e01f03060b2d060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e028030602b00e1109040430070302b00e1103060b060402b00e1109010a2d070302b00e011009040b29013f0a010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060302b00e011009020d070401e01f090b042906030f02a10e030905070208220e030c0231e901e0280831023d07010401dc041b0304020434043c0b0101e01f060338053b600800,495) else (0x33d90180020234a90878080905010801020e020803010e010208080202060267030001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01010801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c0402018833d7018003035d34b10c740a0264070031c2019802010386010202ea0180020120027e030102027c03012008020202060202040478030120100202020e0202040c70610400,344))) else (if page<62 then (if page<61 then (0x34af020a0274050131c21f0169040130ff01f001132319013f08013591010335b1010433ce10020334b1094003025d34b8202039050135ba60020201e333de401920050134a9087803025b34ba71030235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c0301040408030133d40240160402020e026f04000180010104020e03010408080301040c046d040033d1010301e333cf08018704010180010102bd32fd020301e32b33a408285f0601019d31d93003032e01e033ac28203f0601019d32890f2030050133d70277030233a7010332d451020332fa2b4f10040108020e03010804020202020c030101e333cf0187030233cf050182030232fa2b5703020808020231d602d30828071039070302d12f8502d3080f08402107090235aa0104039407010804011004020202020469040002e92059030102e9203a1f68050001b733d4018c0301018001012d34a1070701090718110829200c0106021003010c670200,428) else (0x35c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e1008013395201110120f78070001800101020602770400018001012f3583067508050104020603012d31f502f0040609151b0802040102023e3c02040204070108020275040035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040101f72f8501b301cf1118072608010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180700500,409)) else (if page<63 then (0x338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da20401705011b01b201bf110f0a100f0a0d7a0b000180010101e133ad0f04085c06011c03c9020232e1038b3e030232e1018a01c00f58081008080102020479040035b00102358701022d358502022f3583020234ab0102018934a902025b5b33cf030203ac31d90180030101b633cf067a040133cf12026c040101e333e60701035e060101895a33de0303015a33d6030431e00820030230fc02ea07011051060131a202a5030418180849080101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090131a202ac1818080a3f07015c2d5a33ca0c040527070307380c0134a60a031817090c3408012d34ba0203018934af094031780600,499) else (0x1b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e1221040402290705091308070302cb0f09180f09180f03060a020b0c2f0703041d040101870a0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e022032070135aa01020c0918202a08012eef039d022604012eef02da40080402010202350b0423070101c0300807040201c0010538060121040102cb26190908101a07013f05050711050328170a0710010613080101c020180711050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f0b080101c020100f040201c0201e0109050101c020100f040201c02018030301c030020401e01008070305010e012120071a07020186090001800181020031d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237217c0a00,490))))) else (if page<70 then (if page<67 then (if page<65 then (0x2d2f2d31ff01e010060501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f01990711100f11300802010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020632fb0108018801b60207019f0a3003050289010730a901087901c0020701b12e020807050301f10703042105020804030d090204251c09020a350505070709011709022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c00137030401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a03041a0501040611030408030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f0807083008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f090810060401c00f120f0f0503019d30c101c00f070a10030c090101870c00,533) else (if page<66 then (0x9100f110810060402e120070907050302ca20410304100f39030412200703040b1d100106050302ca49020501d70a1a04040302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a090633050301e0031b0102070603038902081a0403050a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af181910040422070818090f060332fa29080a0e10080703200b0507030503070801019f1031030501c020020501af121f030501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a07410101870900,441) else (0x1b709310e040301c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007036001900f091820030d08030f05230305190f20030401913f0a03050707310307050504060e03042d34c0020807090f1907090f070201c31a020501bd0a160a180503019f1038030401af1120030501102908070a0603019f1e2a030501c0200717040407070a072005081f180805050710070401a8202307070709010e0902028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f3005030702dc0205018d0401cb0424050331d0281703071e060301af121f0304180217030409100f08110504281703070717060302ac22370304080f041d040402d9082003050708090729081007080a01870b00,483))) else (if page<68 then (0x1d80a02063801073f0307030606070709040301c033020401b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e05042101fd020903130220051701060c0201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a070703029d08081512020902010301210c0201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e010906010908025b32e001cf013306080703060102070d02060204110404050304030e1f060302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c020020505051008071118070401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e06021b01a201af080a100f0704081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f180a01870800,514) else (if page<69 then (0x2a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602029e1e0a0e121e06021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e050302d40e2a07050906032d32fb01c038040402c9070829040432a101df19030401c031020502d9210205073012030501cd01db02060e10019f3b070707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f02051008010612050402b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c9010602bd01061001b038030502cd010601e901061001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12070709071201870900,419) else (0x1b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302b00e010907090f070402bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c110304030c0c092004080703070402a5030701c107073b04040a0e02080712060401f2010701c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070134aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e230602080d100f2005030117020807081807035b32e001d03304020f07032d32f901df030501af30020501f0030c0907090f070502ab1802080a0e0208071907031f090101c0300807051d0601170720050406070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f010417011807010c10030503042c070232f002070509110703130a130b025b329001cf0711070e030f03090b025b32a9019d2008100b1e0804019f1e23031b010216080101c020020501d7091e010513060101a31e0204040d110e301201870700,491)))) else (if page<73 then (if page<71 then (0x30881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a060301bb019609111f020f10010e0a02018d0401bc04120a04100b0902308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060134a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b07012d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e120e2201870800,543) else (if page<72 then (0x1cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102b13f030e0703060702182703020c07050418090101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906045b02d02eac2302d005052f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050302c9010601bf1001b0102f050402b401071001b0102807090711080102c9102f030501a201b20e310e050502c42807030d050301c038020418070804290504029c3f030e100706031f1a0303091504030e0901380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b03350901880900,537) else (0x20200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c0303063807010402a606022e02052e0801030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b24040d0501019f1c41030401c020020501c11f1c0309050201c0201f030401db2103030608060101c020100f040301cf1810080302018c07000201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c03011030020220100202380810030140040c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050120040401890400328101d10f1003050741080102b201060401d10b100f033e01880800,417))) else (if page<75 then (if page<74 then (0x201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001cf0e21040501b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e1605051f03020408121e070402ca0711101a011d0704019f1e2a17010906022d02bf043a04052d02bc07033705051902f302072d02df041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004030c044003012001031001030408020202063803012101ff0418051b02030e210a014001021001020420020101c00b10081c050108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e03010206080301043c04018d0400,439) else (0x1018020230bc02be12030732fa0a0806020f2007032f8502f32708040330200410040201fb04030d040240010320010301c0201908040202d92117030302d908180810050301bf1001c0171805041001b01028070907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050102a70c102010050f070202a70c103003020c030d090101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030120010310043c03014001021001020220020101c01f110f051d06010818020101fe01091b040240010320010302040c0301040408030102e23e0202202002018f0400,471)) else (if page<76 then (0x32cd40020220200202018731fa020301f72eac038a03032f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020402dc070920040101f0030c091b1d1f070140010310021e030140010310041c030101ff090310251b0601319802c927030308040321031806022fd81b4f01fd020903090c20130b0201e130be02e80f020f06027901e702080e0502400103019d31f62a0303100103019d32970908040233c907181819050331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100305029107090f04042f8502e3100305071910080201c03f0505080f06020e2908030213090f080140010320020e0301050407200a1a0602030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f30030223060202d9170a1e0801910600,424) else (0x2d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040202cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d12903032001031008020202060202040438030104080907140c300701050407200302042701910900,416)))))) else (if page<90 then (if page<83 then (if page<80 then (if page<78 then (0x2be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f03020401980700200102080102024002011030020103c010020133b518080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a38060201bd061d031b0503241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e030402d61d02010912010504090102b70318071105030f02ab041404060b032d090201b70c1d180403100f1907030607070202cb2817032104030196080060010108010204400201103002012801012401011e01011001013808020140010304020603013c0102380802020404020102c4093309040202c841020302dd38040301950500,409) else (if page<79 then (0x20e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060120010201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a2003022018020202a8021e1d0a0e0308080102bc1d020301e107070119050301e107111038050202bd10080729050201e1030c1504030d28080202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d9210e030302d928020402b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d7101811072901980700,470) else (0x1b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b6010602b3010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070102b20241050902120701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c0301338e180202338e0612030231f302b007071811060220010308010301b53393020402af1801103001990600,381))) else (if page<81 then (0x1fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c060102b41c03080927060140010204200201100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c03211d041b070260019c0328280d03070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101b001bb20030201e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511019b0500,426) else (if page<82 then (0x4004020202021c030140100202020e0202040c1001a1040001e01f03020408300701018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e2005050710070121171803024e01fd3f051305025b01f62eea370c641801a80f30090f0c021a02b118270404018b01c31c2011070901a008001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02030102cf031d031b01019f070001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440019d0400,473) else (0x1b70930030401b70a2f0b040301a6070034fb01015001010801020440020102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202c03d020302cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090102b81138030301c0012f010707060201c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c03011c02f1020220080202040438030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e01a10400,373)))) else (if page<86 then (if page<84 then (0x19d3290020402e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f041908020289180705140502328801cb0806012f060301e130be02e8030401cf29110303080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a0707070901010e09181908060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e0202380103080802023801030806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e040434a30e01050616180807090201cf2e020802050301a60800,426) else (if page<85 then (0x18901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e06012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090502437c01b7092702070f080102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e0201291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402bb010402ac37090801a90500,423) else (0x1c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a17101010060102e3010402e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b101084001a90500,398))) else (if page<88 then (if page<87 then (0x1f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a0b060206080a0f0820060101f00f0504191f060101f00f03061b050201f3010601f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c09070c0805030c091305030c0602040809100b040811080132ef0f050718040c0d0801030c0903090c140702030c090304141107025b34a1030c0c090c070d0c0a0101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c01ae0400,486) else (0x1ff11010609170a0701083802023e010302a607031502190208080101fe0105011b05030501050c070320070201fe01061c021d060201fe01051c0719060201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917060302b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202041c02020818200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb30070904010206080301020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109182001b00900,437)) else (if page<89 then (0x2501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a0a01b70700,496) else (0x1010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc03180414050201fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f85010201f72eac0390030102024003010401030220020201fc03110b0620060102f520080e04013c0402010402020101fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b90200,488))))) else (if page<96 then (if page<93 then (if page<91 then (0x4100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c010701f808090e0217060101fc0311130414060101ff04081014050201ff0c1c080c050131d101f80708171108070101f50a161a0601c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c2001bf0400,375) else (if page<92 then (0x2d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac0718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e0208030110100202100e020218010308080202080602030101e01002043201c607210208060101c7090001b001e0100e01050401c6080010010208010204200201200102081001c50300,323) else (0x2ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c03011c02f10202200802020206020204040801d1040001f00f0302041806016b01e01f0302040801d008000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb0400,360))) else (if page<94 then (0x432eac02f00301020220030118010101fc030c0c0a05011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120040202020204030133d018020302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f80601111001d60600080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b004031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af18040201d40500,338) else (if page<95 then (0x6021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e10202338901022d358b020334b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef02f001db0400,332) else (0x1f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d02000288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e90400,304)))) else (if page<99 then (if page<97 then (0x1c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe02970200,280) else (if page<98 then (0x1ab010101a7010101a302e1020001ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c702c10200,280) else (0x1a4010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f10200019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af02e10200,280))) else (if page<101 then (if page<100 then (0x6b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019a01010195010101910101018e038f020001a40101019c01010197010101940101018f038d020001a803890200,271) else (0x3f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f03b10200,219)) else (if page<102 then (0x2501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014403dd0200,216) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012903ff0200,243)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6582 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6582, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1433,0x1a6e12504001fa0f807883841920c105e028012208701800a4040018,26,0xafa946c20006454c6810cb1f245c78bda12cd0b323c74782876f2be257b82ce999e33346650cc685ce27704be8988104c⟩,
⟨1433,0xd3709282000f807883841920c105e028012208701800a4040018,37,0x11f820dc5b0c82f97a3319e6480bde191532286448980146b28d257f438b0599179c3c74af892fa26206114cda889d332857b851d859d1e0a4130bf08f940ede66342e713b8⟩,
⟨6582,0x6eaf4dd9d1078830417a0b7050024411008702080dc060020,14,0x85c11a82b304588832871618785608a1795702ce44be8c2299b5⟩,
⟨1433,0xd3709282000f107083041500a0048821c040018,23,0x2ac496992d42de01664cdb104c0b38166c44e92fa179c3c74782876f147657b82ce999410d866342e713b8⟩,
⟨1433,0x69b849410007083041500a0048821c040018,32,0x324265b88fe8e96232c5d1474b994b1cca3e10b78130420984598bed08df11aa16644360f1d1e0a1dbc76495f12bdc1674ccf199a332866342e713b8⟩,
⟨1435,0x7c032010007883a01c20b00568280122087,2,0x8561310⟩,
⟨1433,0x34dc24a08003841820a0048821c040018,61,0x14d01dea41b853b0c882b0c3cb066e059b0dfc1b70aab9453157251b0968996132266568c5d18fe31f663f0c7d18f91aae3f30cda8f6a334866c08f39153200a3e587cb8f9422c042a485392e52a3617042cc99a1333c6668af899942bdc28eccc6859d0b9c4ee05e70f1d1e0a6638cc8876f⟩,
⟨1436,0xdebe9b01820b603c01c80e0069024010407003701880a4048014,10,0x63d0efb1dd21fd429289e010042668444183b⟩,
⟨1437,0x34dc24a07c03841900c105b02a00f00700348080032005,42,0x28a0ee9121215e82bd8ede11da0b9c179070d0b3837fc157812f066805ec2fa886e192c07380aa1845305c6020cda99b01f2c3e547b519a1333c07a075895ee27700200087060b179c667ccd20f97⟩,
⟨1525,0x1ac7d3604001fa0f807883b41820bc05b82a0140091047021c0f0031,10,0xc89926a25a256308b10f92139c5ed0abe92fa⟩,
⟨1525,0x33a026612504001f00f107083201820b7054028012208703c00c4040019,39,0x2cc07158fc50bea3c8c966942f0d58144459708ed0c5c37e064b087810f604bc0aa083030366054c04199e336a07a04e40eb127703c74782810e001a6634ccf99a41f2e269c4cc0bce⟩,
⟨6582,0x37540f806402a00f0069,5,0x199e1930668466d8f96⟩,
⟨6583,0x674049411808003e01e20e106082f016e0a0048821c0c003701880a4040019,32,0x2f7a5d5cadf90a313566588cb298e7322a644cc88146c1cda514c832058e0dbc38281578359025e0cd00400f1d1e0a0438006860b179c4be898815f1⟩,
⟨6584,0xdd5ec8b3a026712504001f00f107083201820bc05b82a014009104380c4040019,50,0x79415bf16d465886b199131f98355ca360e6d1cc6514c832058d0b1c1b7870502af058a367030f015102660cd4ccf0c96333421b8cdb93b801003c74782810e001a182c97d1310331a667ccd215f1301062e8cda89a713342f3851d8ec9⟩,
⟨6585,0x37579d013389282000f1070830416e0a004e024410e07d01f00a4040019,33,0xb691e5039007e615bf1d3439b4cb2194e20c816342c706d80dbc38281578359025e0cd00400f1d1e0a0438006860b179c4be89881808317466d451d8ec9⟩,
⟨1287,0x69bb3a024a08003e01e20e106403041500a0048821c062020,44,0x10440f8c32f03a60a0e367030f01510266667849e0c963334219c43719b90d583f14b2a942f2ae059c8cdc0a3b0bea26604cd13b8179c0438cc6999f33483e5c2ce8f570b320034c041815336a66d83b78f05⟩,
⟨1525,0x4cc24a08003e01e20e106403041780b7054028012208703c00c0040019,51,0x55f4aab95be28d8658cc8a18cf319841681f70fc50032302062c8ee71dd23b786ff8df805e404bc19a017b336021b87ca99a1192c66780aa01e81d624ee00400f1d021c00343058bce25f44c40ccf99a41f2e57c4c04182e316666d4cdb0f05⟩,
⟨1525,0x33a024a08003e01e20e106403041780b7054028012208703c00c0040019,45,0xe911d186534c8a99140e2c51b0736945320c8163836f0e0a055e0b143120133066a667864b199a10dc0d887648a3b0bea4ee0040010e001a182c5e712fa26206634cd3999f33483e5caf89808308a66d4cdb0f05⟩,
⟨6584,0x1babd4e66881900c105e82a00c20410180080032005,29,0x2b205ce0abc179086e0a0c18ac03483e2192c1b201af0725075c0550040010e0c16662ccc61808302a60b8cda8b5b1f8a59c8356142f⟩,
⟨1287,0x34dd9d012504001f00f107083201820a8050024410e020,35,0x657c85c15bf22c45660433871606c428ec75899b818785954ab816720bea141cc2299b5336c1674040000d179c3c7478285991eae4be8988198d333e66907cb876f⟩,
⟨1525,0xd9067401e20e106482d81600a805002601220870308104040019,24,0x31a0417c86690641b481b78705031d06b204b80978334147421b830e999a333c5f78cd099a601000438006860b⟩,
⟨6584,0x37af9d012503e01e20e1064830416c0a0048821c0f005901b80c4052019,30,0x712903c0c5c5f68c68199e20be6668302859c1e3a3c147ab92fa26203e5c673104c303614b80bd810e001a26603058bce1c1437e875895ee⟩,
⟨6584,0x6f5f4859d012504001f00f107083241820b6050024410e07801880a4040019,30,0xaa710ac200263408668e250c5c5f68ccf199a147423a0cdc196325aa3828097887810f600345e70f1d1e0a4be89880f9720983ac4af71808⟩,
⟨6584,0x34859d012504001f00f107083241820b6054028012208703c00c4040019,13,0x199e333420c043719b8336a3e582fa8eb12bdc4be85e713b8⟩,
⟨6585,0xdd5e7403f810007883bc1da0e106482c0140098048821c10006102f010406e0300138080032017,23,0x5e78b6998cb1f825ed0129905f129c1c8439286050af60040006860b26206634826181b308a66d42c7081f⟩,
⟨6585,0x1babce804001f00f1070832416c0b0050026012208703c01a40c204101800a4040019,41,0x105b07dc634000c90cd18b2389463d062e2fb43da8ccf199a147466e4adf95be32c665ec96a8dfa1bfe382817382af05e404bc19a017b01003c74087000d0c163d5c9880f9719cc6020c1719b5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨6586,0x1babce809282000f207883841920c1050024410e05801b80c0040019,29,0x10cb2f3c56ccbda07162b7c499ccb198e731a0633cc65905f20c816380e904fc27703c74782810e001a182c5e712fa26206020c2299b5⟩,
⟨1525,0x34dd9d012504001f00f1070830416c0a8050024410e020,31,0x6340866905f1c4a18143170dfa1c1466e8bed199e333420d043719b93370606ccda8f960bea3ac4af713b8179c3c14ccc859925f43e5c3b78507⟩,
⟨6584,0x674049411808003e01e20e106082e816e0a0048822010e03701880a4040019,13,0x142f1ffc66dc36f0ec906b22ae8040010e001a182c5e712fa⟩,
⟨6585,0x1b20ce809282000f807883841920c105b82a014009104380c4040019,35,0x2738856100131a043346d2031d1d6228eccdc196325aa382859d812e025e0cd0444086e0c3a6668ccf17de334266989dc0080001a3c74782860b179c4be8988104c⟩,
⟨6583,0x33a024a08c04001f00f1070830416e0a0048822010e03701880a4040019,5,0x19b72caa3b24cdc0aba⟩,
⟨6584,0x33a011e07903c41c20d806482c014009104381840b603b,5,0x18d020be43345970e25⟩,
⟨6584,0xdd5e9b33a01c007883841b00c906082dc14009104381e00dc06102f01700ac04101c00d8062029010005c028008,33,0x9f516d40bf47e61469285e1ab028502452ffa62786ca8d983370321c444001025f4663467309a713346054c0d98ba0a5c05ec0068998063a4ee0c0419b5⟩,
⟨6583,0x37579d012504001f00f107083241820b7050024410e07801880a4040019,46,0xafa8a1e2a9a41ac8561001236a63408668e250c5c5f68ccf199a337037e86fc0eb1147666dc79415bf32c6642496a92d40b1c3828157812e025e0cd00400f1d1e0a0438006860b179c4be89880f97209857c4c0419b5⟩,
⟨6584,0xce8092842a11c08c04001c20c906082dc1600a0048821c0b003c01d00dc040019,15,0x1ab0a17839e213815bc03481d209f801409dc010e001a182c5e7198d⟩,
⟨6583,0x19d012504001f00f107083241820b7054028012208703c00c4040019,41,0xe9a32983900c908605216646d4c680e581c1466e051d8eb1089820c0bed1834333c6220c44999a108a21b8cdb981b302a6020cda8f96337226605e70f1d1e0a13e87ab92fa26203e5c673104c⟩,
⟨6584,0xd36099c1c20b00488164082030014808003200a,3,0x18501b10ec9⟩,
⟨6585,0xd90674049410007883841920c105b828012208701800a4040019,42,0xafa8a1e2aa041ac8561001236a63408668da4063a3ac455d19b832c6642496a92d40b1c3828157812e009c1874ccd199e2fbc6684cd313b81e3a3c14087060b179c4be8988104c2be20cd0040000d⟩,
⟨6585,0x19d012504001f00f107083241820b7050024410e07801800a4040019,39,0x55f4aa687252bea56305bd95be143c658cc8492d525a8207c2c70e0a1d622ae817382af00a604b0c171808336a3e58cdc833402f64ee00400f1d1e0a0438006860b179c4be898815f1⟩,
⟨6586,0x37579d012504782000f207883841920c105b828012208701b80c0040019,19,0x3a68ca60e403242181485991b531a039607050ec933742ae85e70f1d1e0a4be8988104c⟩,
⟨6587,0x3757b4ed646a6f3440f1070830416e09103481840b00550220104032005,16,0xa603ba468d0ee22e3c5ed09668fc50d5814e80928f1d021c6684ccf19b5⟩,
⟨6587,0x3757b4ed916a6f3a024a10a847023010007883841920c105b82801220870308160040019,32,0x212c0f3cc6810b10d584334b7583a61c4a3660cdd81270dbc42701d7007600d201409dc0f1d1e0a0438006860b179c4be8cc699a430c03da8bed199e⟩,
⟨1287,0x1a6ece809282000f807883841820a8050024410e020,50,0xafa8a1e10ce41ac83410ac200246d4c6810cd32c6642471292d525a818b870519bb1d6228eccdd19b01f2c5f687ca99a130346050c03999e31106224ccd084510dc66e4cdb95f10bea413067305071f2e3c74782876f0b323d5c97d1310⟩,
⟨1525,0x4620ef06082fc15809f,3,0x5538ac91455⟩,
⟨6583,0x6eab3a024a08003e41e20d00640304140098048821c0d206101b80a4040019,38,0x931946c0bea42b0c6815bf2c5058acb4990641c4a1b786ce058e1c140d6418e82af025c013830e8c96333e5f68cd208b833583c74087060b25f45904ccf01e8179c0cd0040000d⟩,
⟨6585,0x1ac907c8304150087,3,0x459cbee19a4⟩,
⟨1436,0x6f5f4d80c105b01e00e0069024010407003701880a4048014,3,0x14b82ce0998⟩,
⟨6586,0x35399d012504001f20f107083201820b6050024410e07801b80a4040019,31,0x242438e88ed0af61c34173859c192c37fc17482af02a804bcc22982e301066d4cdb93b81e0a04383058bce1eae4c4075895ee02f60cd0040000d⟩,
⟨6586,0xd4e69bb3a024a08003e41e20e1064030416c0a0048821c052020,17,0x8b8336a3258c040a3a039c66e8782876f0b3266780f40eb12bdc00349dc0bce⟩,
⟨6587,0x43a1f808003f41f20f207883bc1da0b8,4,0x2f5e58fcbda17e4⟩,
⟨6588,0x37adba9ce8085041819108003e41e40f107403401820b0050018408203801b80c0040005,26,0x4b03b802f81a581c00fcb125c1bc452507110e422d547e219bb1e4656fcadf1963322865b4c6798cd31960200b209843⟩,
⟨6589,0x10a08300fa06c03081040700370180080018005,9,0x3b802f80e004970a4a0e422d540401843⟩,
⟨6589,0xdeb6b2353621410888301f20f10768384182091034818409204101c00dc06002000a0030010005,17,0x160fde07b87710d1a2f684c047e219bd1e463c74cd499a133606688cda999e⟩,
⟨6590,0xdeb6ea73a01c00a004702000c105c02c014007d0308104070037018008002800c,6,0x34b0fcb0de20e9c3888721⟩,
⟨6586,0x34dd9d012504001e20e1064030416c0a8050024410e020,55,0x3b0cb4d96982fc83f10cdf197832da6454cb0196132c856f8cde83ee20b666f0bed09c83358610cc0819b530086018c0298033010055019a8c96106821b8cdd19a9334266780f40eb12bdc4ee00400f1d1e0a0438006860b0b322f3897d13102c82667ccdc8507⟩,
⟨6583,0x37559d012504001f20f107083201820b7050024410e07801b80a4040019,34,0xbeb909d28e83dd8931945320c814844cc06de0b06163830a19b81c140d64157804e0c3a2274cdb8aba27703c74782810e0c162f3897d131002f60cd0040000d⟩,
⟨3971,0x1baad6383f41f20f107683a01b00c105b82c0140078,6,0xafa94761f066684cd819a2⟩,
⟨6584,0xcd1085438010006082e01600a004001e00e4070034817009004101e00c005202000a0030010005,11,0x2deca3602dc285e31e83560c59074a005cc09817b⟩,
⟨6584,0x6d3b6439a20e006d82000f906082dc1600a004001e00e4070034817009004101e00c005202000c805c018005,12,0x16f60b3038e982c308666e0087060b2c8205ec19a0080⟩,
⟨6583,0x37559d012504001f20f107083201820b7054028012208703c00a4040019,54,0xaa815f525a251b05ad99b807dc42b082d9693322a6428c680e252be036706ff8df81c140c74157812e009c187464b19b011705f687b599a2334266780f409c81d6228eccdb83342770020078e8f05021c00343058bce1eae4be8988198d2c82667ccdc99ac⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨6584,0xdeb6ea73a024a0c885002000f907903c41c20c105b828012208703080e0060020,29,0x16142ce83f2ca3606fa16f61c847e206de33764290adf95be2ed457c0cb1991432da639cc6818cf319a632c5e70f1d1e0a4be89881641⟩,
⟨4865,0x369dac8d4d88442000fd07c83c41c20dc06082440d204900a0030010005,13,0x160fde07b87710d1a2b444c04b390f1d25f44c40cd0999e⟩,
⟨6588,0x6f5b755ac8d4de6884221900a6052823810007c83c41c20d906082dc14009104381e00d20610248080028008,25,0x3ce03dc34b868d0f23212c4b3435603a71f884c047128f911d865d6c0068f1d1ebe3daccd819a2333c0fb882d92fa⟩,
⟨3971,0x1baad6383f41f20f107403601a00c105b82c0140078,3,0x569c7c197e4⟩,
⟨2504,0x37559d012504001f20f107083201820b7054028012208703c0184040019,49,0x142f28d81ab05bd83a70e423f107c199152be066f01f7105b3370610cc2e981030ac6018c029803300460204e401541d923c74782810e0c162f3897d1310331a590419a8c96333e66e4040000d2fb466b07af8f6b333c666843719b7⟩,
⟨6584,0x19d012504602000f907903841820b7058028012208701b8080032008,18,0x84e926328a6419036f058e1c140b0c15782be27703c74782810e001a182c5e7198d⟩,
⟨6588,0x36442670c884001f20e806c83041780b70580280082031,4,0x2ee451d44cd8e0a⟩,
⟨1785,0xdeb6ea769db22d3767404ce24a0c885f82000f907883841b60d906082dc1500a0048821c062028,33,0xef50df258487bc0fcb10ce58fcb0a16552ae059d0cde06de2148658ccb698e7319e6334c658f1d1e0a4be8b2099b933425f68ccf199a10dc269c4cd0bce⟩,
⟨2507,0x1b2213389282000fd07c83c41d00e10608280122031,2,0x4e59672⟩,
⟨6588,0x6d3b645ac8d4de74049411908003e41e20e106082f016e0a0048821c0b004901b80c403200c,35,0x583f601ee0ab2346840d856f2e383bd498006de157c584855c8f78213a266c78e8f05021c182c97d1641066a020000699a12fb46678c0298353004269c4cd0bce⟩,
⟨1635,0x6eab4dd9d012504001e20e106c830416e0a8050024410e06002480c4050020,81,0x7001f96159c9af0efb3214212c62e0573188a31643318d1a1b38413400d86920d841b10800916212780e6c1d508670d585954a179570296a59d0af199bc07dc416c37c8e251c9c5d6c7050bce0ede0438988198d33726684cd819a231686024c0118103006621c2260f573064601427d0fc413963c747829808337028ec75897da33580cd4040000d0a0e4be82cc8f5f1ed66678ccd086e⟩,
⟨1785,0x2000f907903c41d00e106c030416e0a0048821c0c0037,22,0xa17924728d84954aab8e99215856f8ca6996232de65b8cb60ab120b66454c6298d02be04be89881641⟩,
⟨2507,0x6f5b7521910a004001f20f207883a01c20d006082dc1600a002080dc060020,16,0x2ce85850a348fcb0e223f10cdd95bf2b7c658cc8a196d319e6334c659641⟩,
⟨3141,0x369dac8d4d88442000fd07c83c41c20db06082440d204900a0030010005,2,0xbbc1301⟩,
⟨4865,0x7042000ff07c83841b60d005f02dc140060,7,0x3a70afc994d32fa6450c88177a⟩,
⟨1635,0x3755a6ece809282000f107083201820a8050024410e020,57,0x10c632dc219cb1f16552ae059d0a3613012bfa58547e587111f8831141f7105b1396198c727175b0df2610cc031805301066e051d8eb1139066c07af97da1ed6668819a999e192c666843719b7335802005e70f1d1e0a1dbc0870599001a4be89881641333e66e428399ba⟩,
⟨2504,0x37579d012504001f20f107083201820b7054028012208703c0184040019,42,0xaa815f525a251b01d710ac07dc5a4c82d8e25322a63406ce15f022ce3218705031d025c04bc19a086e192c66780aa01e82770020078e8f05021c00343058bce25f44c40cc69641333e66e4c0419b5⟩,
⟨2507,0xd4e66882300c805402600b003801b8080032005,4,0x192c21b8099816e⟩,
⟨1635,0x1a6ece809282000f107083201820a8050024410e020,44,0x2ce251b092a905b2ab0655c74c90ac31a0569cb17162c2c565a4cb0697d62f7c5ed8bbe86f91c14272c51d8eb113906020cda866333744ee00068f1d1e0a1dbc3058599179c4be8988198d2c82667ccdc8507⟩,
⟨1287,0xd37674049410007883841820a8050024410e020,17,0x17a22f7a56fcb1e96f22c36658c96992d52de0198cb2085071e3a3c1497d1310⟩,
⟨1635,0x19d107c03c41c20c9060828012208703c01b80d206102c8090032008,34,0x76a8c6e18b2102c00c842e07dc46d482d98d0219a38943170dfa1af4043800697e11f284130c3419b51f2c6684ccf0d572162382897d0f1d33483e5cccd1994⟩,
⟨1635,0xd3709282000f807883841820a8050024410e020,44,0x12002488856100110f00ba4c68012c1476396075886631e5056fccb192d51c1404bcc171808336a4130bf08f961e343e505e70f1d1e0a66643b792fa262005ec19a086c010000342cc99a1333c6668cca0507⟩,
⟨2504,0x358e24a08003e41e20e1060828012208702480a4040019,17,0x6f92bdc28ec7588e0a02a804bcc0419b51db422e045708af001a2f3878e8f05⟩,
⟨1287,0x69b849410007883841820a8050024410e020,26,0xbd117bd2b7e58bcb1e96f232c64b4c96a96f0192c2720ccf99b92c82198cccf199a10d86650283931025f43c747828599⟩,
⟨1635,0xd9104601f00f006402a01300690308104032005,9,0x8d310dc3da864b199e02a807a0ccf8f1f⟩,
⟨2504,0x1bd713383e01e00c806081e00d20410148080032005,16,0x193022d8ccf0f5a33425f802970f351e922660096812c02f604383058f9a⟩,
⟨2504,0x12503e01e00c806082a01300780348080032005,13,0xc9619b821b84e40eb10cc66020cda99b6179c3e5cccf8f1f⟩,
⟨3141,0x37540f807802a00f0069,6,0x437199a11c266787cc8f1e⟩,
⟨3662,0x3645ac707c03c00d2029,2,0x4698f6a⟩,
⟨6583,0x33a011e08c04001e40e807083241600a0048821c0bc04101b80a4040019,25,0x141524b851e8a30103c3298639cc6818ce3196417c36f060506b241309820e0a025e1638157833401000438006860b⟩,
⟨6586,0xdeb86442000f207403601a00c906082dc1600a004b024410e04101b0090028008,24,0x20ae52b8b61955718780fb8bd10a1e0032465c8b28c5d23fa464cc8a1920320a633cc6698cc3196003482615f1⟩,
⟨6583,0x37afa6cce809282000f207083241820b0050024410e05e02e00a4040019,38,0x50f1558322a642891d992032461ab08fe83a520dc41ac1f7105f20b466e8af88a3a336e3c74782904c26086054c0d998d02f63828097858e055e0cd0040010e001a60203058bce⟩,
⟨2253,0x1b7e07983c00d2029,4,0x1e922334bf019b1⟩,
⟨6586,0x1bd7d36020008203a01c00dc060029012008002e008,8,0x12121c74476857b05d26114173982e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨6583,0x37afb7ed91674049410007c03c01c20c9060828012208703080a4040019,46,0x1f711a0003241b862e91fd23266484c6719081446578451d19ba103e2cec17392f5187230d84e799b7119a6668ccf0e4e0b1c37fc6fd0df71c140abc097833402f6020078e8f05021c00343058bce20984c10c04182e⟩,
⟨6586,0x1bd7d7b6b1f3a00e106f036c1ac0d406482c0140098048821c0c205802080dc040019,18,0x92e18e727e2632c356105f024a41906d101d2027066342c704fc0c1604380069808⟩,
⟨6588,0x6eaf591a9b12506442000fd07083041780b7058028013c09d04881840b005501c00c003e005,20,0x1a3450a8107122016b048ec37615572bea51a4a36191431c4636cc6798cc31962f38cda95f1⟩,
⟨6588,0x69bb3a024a08003e01c20d906082c01500a0048821c0c2020,57,0x75f1a52357468d07041aae48f0859105a33783f14356053a024a368809386de213820d0cdd03ae00ec01a402816eb2dce5ba47620e0a021c182c78f99a726086020c41998d1060304079a99a1333c666843719b7336a31144e40f05001a4ee07cd0f970b321dbc2838bce⟩,
⟨6586,0xdebebdb58f9d007903a01c20d806482c0140098048821c0c205802080dc040019,13,0x19ba28c05d74ba8903c31a0417c83201d2001a41309821808⟩,
⟨6589,0xdebebdb58f9d007c03c81d00e106c03241600a004c024410e06102080dc040019,11,0x634081e105f1c4a18143170dfa33744130982181b⟩,
⟨6590,0x6b1c3900f807403601a00cd064822010e078,5,0xf92232e5ac88fe9193⟩,
⟨6591,0x3757ac8d3767402000f807403841b00c906082dc1600a8050024410e08003c01840b005001c00a0040019,36,0x2bea219c91f146c20024168c8a98d0324666f868d0d290ebe1bf409386de21380eb80348050277004380068f9720984c10c041883336a6634ccf0d572162666843715f1⟩,
⟨6588,0x34dd9d012504001f00e106082c01500a0048821c0c2020,56,0x10ce48ecafa86ac143c0e94835906807dc400482f905a322a6428c68103c1c4a18b86fb99bf2be220d0cde8d5d1aae42c4cde0f1d021c182c78f99a720984c10c0a998d2fb4304079a99a1333c666843719b7336a31144e40f05001a4ee07cd0f970b321dbc2838bce⟩,
⟨5720,0x3757af6d63e7402000f007083781b80db06b03501920c105f02ec1580a0048821c0c205802080dc040019,31,0x5a68aae91ac2cb25960c670fc50d586560cbd98ea0a740494a25935b20c836880e90138209801d802813b8331a163827e060b021c0034c0419b5⟩,
⟨6589,0xdd5ebdb58f9d00c884001f00f207803a01b80db06b03501a00c906082f81780bb05c02dc14008804381840b004401c00d8040019,28,0x2d363f14b6216c30a745e886d11164024e47e051186da324065e08731905319c633cc6698cc3196163827e010e001a6020cda95e1⟩,
⟨6591,0x37afaf6d63e7403200dc06d83581a80d005f02f01760b805b828012208c044021c0c205802080d8040019,21,0x121f27ee1ab00928da231c4049cc8306de1446419083591a0331a163827e060b021c0034c0415e1⟩,
⟨5195,0x3e01bc0db06b02f81780bb05c02dc14009f04b023810e036,9,0x11642eae288ccb499091404512c8a495e1⟩,
⟨5097,0x34dd9d012504001f00e106c83041500a0048821c0c2020,70,0x67803c81a5234909f493e41a34596491e13f71f8a1ab029d01251b44049c36f144b246666fccde95e1106859602c7007600d213f002816eb2dce5ba47618ec41c143c74087060b1e3e669c826130430106188cc697da1e6a6684ccf199a10dc30d861c0c39179c2178cdb99b5188a2720782800d27703e687cb876f0a0e166497719bc⟩,
⟨6589,0x1ac7ce806442300f807903a01c20d8068032417c0bb0500260110087030810406e019,13,0x1d226b618b88780e2523fa40f0c9018e731a06334c65800d⟩,
⟨5720,0x3757af6d63e7402000f0070836c1920c105f02ec1580a0048821c0c205802080dc040019,15,0x1ab0a1e01252cb03688a30175d2ea2663409c01d2001a4ee0c0419b5⟩,
⟨5720,0x1babd7b6b1f3a024a08003c81e00e106c03241820be05d82b014009104382000c205801b80c0040019,25,0xa5a129c3f30838926731d840f0b2c10640b1c074827e13b81e3a3c14087000d0c162f38826130430106114cda998d⟩,
⟨6591,0xd7b6b1c33c19c06e02f81780bb050027c13a09104381840b2019,6,0x9a4063a264043b49f81071⟩,
⟨5720,0x34dd9d012504001f00e106082d81500a0048821c0c2020,73,0x4200ab40fd82b786de337e27a0a20071d0e4a24b841101ba1a3448f035603a531cc63b01f7103c23403894302862e1bf437dcb2c19bd10683c74087060b1e3e669c826130430106054c0d983b308a6634bed083018203cd4cd0999e333421b861c0c39179c2178977044e337813e8cdb99b5188a2720782800d27703e687cb876f0a0e1664ccc93e9⟩,
⟨5195,0x1f00e106d82f81780bb05c02dc14009f04b024410e036,4,0x28965180832175d⟩,
⟨5195,0x3757b22d63e7402000f8070836c17c0bc05d82e016e0a0048821c0c20580220104040019,29,0x13502cd84c80cbb98e127be59649fb943c1f8a1ab029d01251b38049c36f144b1c4a663455d0ec92bc2163827e060b021c0034c0419b5⟩,
⟨6589,0x1f60cf03e01ee0e6070830416e09f04b024411c087,3,0x5d5c8519267⟩,
⟨1875,0xdebec8b591a9bcd109f83ec1e008003e01ee0e607083681b00d6068028010007103701840b0056023008002800c,13,0x147a28705ca43560d57074c1d4c70997571b9a5d14c0a999e⟩,
⟨1875,0x3757b4ed916b235379d012504001f00e106c03241820be05e02ec1700b7050024410e0710308160040019,53,0xb6a0df41c087e6160b0ea6049c36f19bd3298659477c8c6e3242647877a91fd22c845948358f7814462858c8518ec2078512c2c7007600d213f002813b8330e3c74782810e001a182c8261304301062e8cda998d33425f68ccf0c10179c2ae876495e1⟩,
⟨945,0xd63e6884cc24a0cf06401f00d005f02ec16e0a004f824411008702c8158040019,9,0x3b10d780fb835611a020e243b08320bce⟩,
⟨5195,0x3757ac8d4d86402000f807403841b00c906082dc14e0a004e824410e08003c01c40a0030,26,0xb4d97b828803f1469b0f2332f025c0c8f8d1a1dea3e488fe91ac22c84594835904c26086264cda99a133603e54ccf0f97⟩,
⟨945,0x1a6ece809282000f807083041500a0048821c0c2020,77,0x6e80aa0208834201ba0796346803b006923580abc834058e1446512c356015f0dbc0ec4c8518ec31a040f0712862e1bf435e86fb862b0ea6578455d165827d2113842f0c39187030d8cde0c1033603cd441817da1f2a6684ccf199a10dc66dc7648f1d333213e8087060b179c3e5c7cd0f1f20984c104e40599001a4ee0c04181530366188cda8c450a0e1dbc782998d⟩,
⟨1875,0x1bd7dbf67404ce10007803841920a0048821c0d206001c00a4040019,19,0x417cc6810641cae1b784e78e0a06b22334096012f01003c74087000d20984c10c040a3b⟩,
⟨4252,0x9282000e1064830416e0b0050027c122087,7,0x4248c659655285e417c84e1064⟩,
⟨5097,0x3756100070836c1a00c105e02ec16e0a004f824410e06002080dc060020,6,0x38b17782292396cc2299b5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨5097,0x3757b22d63e9bb3a024a08003841920c1050024410e0710300160050020,35,0x30744a70fcc20e239b4c760ea21cba4fa442f0c38139e4270a2990640b1016380e904fc27703c74782810e001a182c2cc8bce26086020c2299b5331a28ecaf70eb1⟩,
⟨5195,0x674023c10007403841b00c9050024411e087030010406e019,9,0x194c1d34648472011fd0c0a41b88261304⟩,
⟨5720,0x668849419e08e02f81760b7050027c12208e043808002800c,6,0x1cd86ac0d2441c492d90ec⟩,
⟨4326,0x2000f807803a01c20db06c03401920be05e02ec1700b7050022010e060,7,0x439887811fd3240652cca48e97⟩,
⟨1715,0x1b21cd108c42800f807803681780b705702b013809804381e008203e01c00c004001f,9,0x13dd0e38307c35986bc129c1ab079a98e0⟩,
⟨6008,0x6b1c2000fd07c03a01c20d806803241820b7050027412c08e044021c0f0060,13,0x169b2d865ee08c98f9232f064807fa994a3296652474c9440⟩,
⟨6583,0x3757b2107e03e00e204101f00e0060020,6,0x5aa871d1f8a307cc2299b5⟩,
⟨945,0xd37674049410007c03841820a8050024410e020,61,0x192023fa652c8780e992ef05100cdb86b321cc1bc436f165807dc4bb842f0c391870273c8d0105f28964004c7618d01cae38289f48f352fb46684ccf199a10dc1d4caf70a3b1d623a801d8998d1e3a04383058bce1f2e3e6882613041390166400693b8302a606cc2299b5188a141c3b78f05⟩,
⟨945,0x69b849410007c03841820a8050024410e020,6,0x46a886c07623c143b78507⟩,
⟨1715,0x358e0f30780320150069,8,0x10dc3c3846a0f2f2fb43d9cbdb17be⟩,
⟨1715,0xf30780320150069,10,0x7a58edb116022b8457886e19306668ccf06b3⟩,
⟨4326,0x7c83c01c20c806082a010e069,2,0x3599166⟩,
⟨5097,0x6eab58e0f207801c80d2029,3,0x66c04710f5d⟩,
⟨5195,0x6eaf5edac70fc04001f20e806c03040c205c02d8164082019,15,0x3f305a217640c7430505aa8fc52eaa3dd8bb396982c665904c5999b5⟩,
⟨6008,0x1b22d63e74049410007c83c01c20c9060828012208703080a4040019,36,0x7dc468000c906e18ba47f48c9992131a065b8cb8144b1b3837dc18e812e025e6020cda93e92fb43da89dc0f1d1e0a04383058bce20984c10b78017b0668020000699a7⟩,
⟨6588,0x19107c83c81c80d80680324110087,4,0x232e5e788ff18cb⟩,
⟨6591,0x34d99d008c04001f20f207403841920b8058028012208701c00a4040019,19,0x28e8b088359323c1b788fe906420dc417ccde162f2ece4b4c040010e001a413098216f0⟩,
⟨6592,0x32210007c83c81b00d006482e0110087,4,0x2f6e5860cde18d0⟩,
⟨6593,0x8c02000f907903a01b00d006482e0110087,6,0xbd191972c5e47f4cb81923⟩,
⟨6594,0x674049419e0c804601a00be05d828012208804382000a803701800a4040019,24,0xaf60b9c38e83a000f81af01f706ac234041c483206de06b266340bd812e0b1c0abc0870334010000343058bce⟩,
⟨6591,0x1a6cce809282000f907903841920c1050024410e08002a00a4040019,35,0x58bccb79611324464788fe9165144628a8af08a3a33846428c7619c133804bd461c89cf337e3c74782964120984c10b78058e055e18740870334010000343058bce⟩,
⟨6008,0x1b22ce809282000f907803841920c1050024410e07803080a4040019,23,0x459464211f6337e37fc18e804e0c3a6668ccf177827703c74782860b179c5904673104c2de00cd0040000d⟩,
⟨6591,0x6eab645ac707903c00d2029,2,0x9f48f6a⟩,
⟨1875,0x6eab6459d0125067832010007903c01c20c9060828012208703000a4040019,33,0x3ee2cb04680c08906405721b7897a8c39139e0b1430a004e0c3a6668ccf19bf0ea666d09dc0f05021c182c5e7104c260866340bd833401000034af70eb1⟩,
⟨1875,0x1b22ce809282000f907903c01c20c9060828012208703000a4040019,21,0x9cf337004b0c0419b50ea663b0ce099c01e3a3c14b20904c26085bc019a0080001a28ecaf70eb1⟩,
⟨1875,0x674049410007c83c01c20c1054028012208703c00a4040019,11,0x667864a97da0ea657b8758977811be33988730f05⟩,
⟨5720,0x3755af6d6469bb3a019008003e41d00e106482e01600a805002601220870308104050019,28,0x300860600e9060510681bf4b0906de0c745ea4baa90642c2e58bcbb396331aae417c96990b1001a5bc0cd099b033446678ccd086e⟩,
⟨928,0xd916b1f3a024a0cf04601c20c105f02ec14009104382000c205801b80c0040019,33,0x94e14b40e807e58dc602421af0ba286ac28bc1a48838926624ce496c9ad90640b1c01a41b0013803a413f015f13b801000438006860b179c6634cd499a1⟩,
⟨6008,0x668849419e08e02f81760a004f825812208e043808002800c,5,0x39b0d581a48838925b⟩,
⟨6584,0xcd1092833c11c08003e41d00e106482f81760b8050027c12208e043808002800c,13,0x114b28c058b4cb79922323e64788fe90f02ef0413098216f0⟩,
⟨1010,0x34dd9d0125046416c0a804c0200074030014008003e019,19,0x1080411055a07e424244f406ca0e3a25382b786f10c162f38cc68834306a6008c219806⟩,
⟨1010,0x1a6ece8092823210007c83c81d00e106482f81760b805b02a0140098048821c10003a01800a0040019,17,0x3ee234066e083206de07e46040c01810e001a6634ce018ec33825bc0982104c⟩,
⟨6594,0x7242000f907403681b00b8,5,0x196f2c5a6488c8f991e⟩,
⟨928,0x6eab4dd9d012504001e40e106082d81500a0048821c0c2020,50,0xb5a863a2f5046588cb91fd232667087128d9c0c500e8009c03f210680034c7619c118203cc07b519a1333c666843709cf187221782271658334e459cce016f02608413087319b92c823c747828bce277013e83a983b10a0e16643b79999⟩,
⟨928,0x3755a6ece809282000f207083041500a0048821c0c2020,40,0x1446459487811fd324265b8b1797a82c242858af08aba0740217861c96581d924ee05e719b9333c666843707530b321dbcce019a722ce6428ce096f02608413087305072c820ec478e8f05⟩,
⟨1010,0x3645ac712504001f20e106803241820a0044021c0f0060,14,0x8cb11fd2e8a670874b994b1f0857b87328eb11e3a3c14b2096f0⟩,
⟨1102,0xdebebdb58f9d00c803c81d00e106c03241600a004c024410e06102080dc040019,5,0xdfa0c0a66e882f981b⟩,
⟨5720,0x19d0125067823811808003e41d00e106482f81760b8050026012208702c00dc040019,10,0xcdc106400d2074815f010e001a182c5e7198d⟩,
⟨1102,0x1a6ece809282000f207083041500a0048821c06e020,49,0xc5d079e3684866119307dc67088d00e250c0a36706fd06282cb0217861c844e02704ee00068bce33726700cd398ec33825bc0b208f1d30106054c0d9862336a0e801f91167333c666843707530b324c1082610e60a0e3c141d8876f⟩,
⟨5720,0xdd5e74049410007c83841920c105b82c01400910438184070030,13,0xb550dd858547e286de2ece5a6084e12d3179c3c7478296f0⟩,
⟨6584,0xe484001f20f707403601700b7,5,0x162f32de5844c91191e⟩,
⟨928,0xd37674049410007903841820a8050024410e020,35,0x288c8b290f023fa66e050b15e110bc30e4b2c0834089c20c01d003f2321467048b38f1d0c162f38b20904c26085bc08730f05333c666843707530762141c2cc876f⟩,
⟨1102,0x9282000f907983841920c10540280122087,26,0x8d616b826fe4bb8c8b919331a041b880392d332d86708b1291f62c7a5794bdb177d2ea84ee078e8f052c82413098216f0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨928,0x34dc24a08003841820a8050024410e020,41,0x3ee234000648370c5d23fa464cce10e251b3818a0097012f301066d4cdf83f2333c0cd00bd999a10d866501d019c022ce1138b78130420984398b2083b10a0e020078e8f050ede04382cc800d⟩,
⟨945,0x69bb3a024a07c032016c09e04c01e00b0005,14,0xe701d2301066d47cb19a1333c07a075895ee179c667ccd20f97⟩,
⟨1287,0x35919a207c03c01900ad04c024411a0690308104040005,9,0x19b5302a3c780ba999e03d01af0356123b⟩,
⟨1875,0x34dd9d012506402000e106803201820a0048821c0b0020,38,0x64b0cdc03a628ec75885070b36555c1d8946c20066584c8998c231f663f0c7d18f923ce41ac82d11b321424ee00068bce1e3a3c14a8a904b25ca667ccd20f972a360e803b7998d⟩,
⟨2096,0x1a6ece8092832010007083641900c1050024410e020,30,0x64b0cdc03a6514ca36191331f8479c8b010a72bdc28ec98817320ea638289dc000d179c3c74782951520964b94ccf99a41f2e546c1d0076f⟩,
⟨5720,0x35399d012508843e019008003c41c20d0064030417e0b0050024411e08703c0164050019,16,0x30341814c448a3a108a32586fd06221d6257b8aab90ac1eae2f3878e8f05⟩,
⟨1287,0x33a024a11083e01e00e1064030417e091047823410e0780308164040019,21,0x181b0c0a66d451d0dcb192c555cccf0dfa0c56188828381e8277000345e70f05333e66907cb998d⟩,
⟨1287,0x1a6ece8092832010007083401900c1050024410e020,42,0x78e0614336a606c3028e4014763a6875885072cb051b0801996132266534c6118fb31f863f4c7d18f923ce41ac3a9905a23662f3878e8f050b322394a8a904b25ca667ccd20f972a360e803b78830⟩,
⟨945,0x37afa6ed3667404940f806402d8130078030813c07c02c010007c032005,12,0x11da15442aa056f0c5c28e81d8999e03d02f38c0d8705⟩,
⟨945,0x1a6ece809282000f207083201820a0048821c0c2020,67,0x28909a510681ef048708cf86f724763f3055d155722a645801d88b7b0dac51b080186ac32266388c61190502d263f0c7d18f9317460540dd0c10192c42eccda8f3519b43da87ca8f1e334234686ab999e1d8007a076493b8001a2f382cc999f33483e5ca8d876f200a663498513100a0e408c82592e51e3a3c14a8a83a0⟩,
⟨1875,0x37540f807803200f0069,10,0x64c0cd6333c3d30cd68f1b1f30667ccd20f97⟩,
⟨945,0xd37674049410007903841900c1050024410e020,60,0x11da107858f03f60e381bf8cd08d57333c325864c0070058a606cc040fcc336a1d4c36f0916139a514caab8ab916f651b0c8998fe31f863e88f3915322c0429caf70a3b1d620ec49880507331a4ee0087000d0c1616645e7199f33483e5ca8d876f200a408c78e8f052a2a412c97283a0⟩,
⟨945,0x69b849410007903841900c1050024410e020,41,0x15ee1d62555c0aa10ac28d86020cb099132b0466d4c7d98fc31f440047cb10c026206684672199e192c66687ca19940762408c0068bce1e3a3c142cc951520964b94ccf99a41f2e546c1d0076f⟩,
⟨945,0x34dc24a08003841900c1050024410e020,33,0x101c214e1b78af702c51d620cd4c0401e819306634cda999e1f283e58bed17e12fbc5f5c1d893b801000438006860b0b322f3882592e51f2e546c1d0076f⟩,
⟨1287,0x21d0e407101e40ed07403501a00c90628234110087,3,0x40dcb619252⟩,
⟨2096,0x69b016c09e04c0160082005,2,0x51d01d3⟩,
⟨3286,0x6a6f3440f807803841ac0d406702f01700b0054829812208703c01a40c2058020808003e019,24,0xd58425c0928d1a1b4434a4093875f310660206ae8c10336a3cd478f19a10e08355cccf000d0c16669ccd20f97⟩,
⟨2096,0xcd109282000f207083241820a9050024410e078030808003e019,59,0x5a6cb2916c427ce4fb081b9700247648f8aab885a13f820c00e9999a19ac3b0c76213b8001a2f38472951b1c1442c88509068325065d8cbe17442dd2636c9681003318463e8adf050723f041b8c91991b31f2479c82c11722a2a5b9c852904b32c8530c835905e26084b9478e8f05⟩,
⟨2096,0x33a024a08003c81c20c906082a414009104381e0040019,40,0x1e3c6678cda999a3010074c0e90a3b1d6220c0adf050723f06590c91991b31f2530c8f386de20dc41ac850905820bc45c89dc000d179c5454a8d904b26083828b7390a51e3a3c14972998d⟩,
⟨2138,0x34d824a0c884001e60e806f03041520a004c0258122087,17,0x13f024b849848321020185e63ecc7390a9319a6330c658bce2a2a412c972977d⟩,
⟨2138,0x1a6c12506442000f307083641820a90500258122087,8,0x1d623b10af7085a21524ee078e8f05⟩,
⟨2138,0x1b2212504001e60e106483041520a0048821c040019,25,0x18f921c228ec8f38c2f14fa41ac850905f10b416382a7199a333c5f68bdf17b627702f388259304214a3c7478292e5⟩,
⟨3119,0x34dc24a08003841820b6050024410e020,61,0x142820003f14356053a024a36883688ec3027015bc7588a362bdc669c67316e92dce4b40ac1100122e45454cbe18e231f4479c62e91f83246530c835904b20dc417898204fc301066d47cb19a1333c6668cca083010b43e5c3b7951b0c162f38087000d0b32382885283b11e3a3c1497283a0⟩,
⟨928,0x1a6e12504001c20c1050024410e020,69,0xeb114762d8455b0efb26483b54b620ef1206e4cfc91f14aa20003f30aab95f522a630bcc5d0f2c336a42ac7cb0507334247e05bd8f6f1aae6678c91991b31fa63e8c7c92d033606668a6191e72b043e50cca106e20d6400482c10b2106041788b9085a2dce429498203b133483e5c972904b2a3654541d0059927703c74782876f⟩,
⟨945,0x1a6e12503e01c20c806082d81500780348080032005,4,0x1eae16744e413b8⟩,
⟨1433,0x1babd4e674038010007083201820b705802a01400900308104040005,17,0x4b09b2514c64b146928d8055027c006a0b9c4ee0236998c331a57c4c0419b5⟩,
⟨2096,0x37ada6e118087428011008704001e40f107403841a00cd05802a012006102080e006e0280100044010005,9,0x721006426347e20b3b2b645678cb212a9⟩,
⟨2138,0x1bd6d37668833811c08003e41e20e807083701b60d0066830417e0bc05802a014009f0480184050005,14,0x90f924827e208987e2169132f06580adf157510ce5154a2812a9⟩,
⟨3119,0x36f9b210f804001e20e8068033c19a0b0,4,0x2f545ca8ad615bf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1506,0xd646a6f4dd9d011884642000f907883a01c20dc06d834019a0c105e02d81600a805002400e406102080a0040005,42,0x2f1010813c012f425d898d0e422d547e2169132f065806178d5708f21b7842d0b7b28d84aa4954046d3318043830585ce331a4ee0b20983530046040c019843300c6688cda9808333c20d0c731915⟩,
⟨3286,0x66882320c105e82400c2005,8,0x44c3f10a17967225526020c081803⟩,
⟨176,0x6c8b591a6ece804001f20f207883841b20d0064030416c0b005402801200690308104040005,53,0x85a0dbc51b023c991031c2355c41815af0bc4335868d00b002fe66c041a19a209c0610cbfc185211626040bf799b51c4a3258c03180530066008c04174517f602b0761974f2eb6382878e92a800d411b4cc6060b0b9c6634b20999f1ed466780f413b8⟩,
⟨2096,0xd916b234dd9d008c04001f20f207883a01c20d806803201820b605802a01400900308104040005,40,0x122346814e957505b417d45bd95bf2b7c51b0a1796932c5658a024c017b1c4a13644370d9c192c35e86ff831d02a807380f38bfa016c01a8236998c0c161738cc69641333e66780f413b8⟩,
⟨2138,0x11804001f20f107403841b80d806802d81600a0,8,0x2bd65d9cadf947a32e065a8cb2194e⟩,
⟨1506,0x1baad646a6f4dd9d008c84001f20f107083601a00c105b02c01500a004801c80d20610248104040005,38,0x36f04790bea355caba8c2f2b7e56f8b49946c0bc4645442d00f31a34029041a017f117066c0cd10f1d25500438b20999e19ac6040c019852300a18882e713b809c011b4cc6198d⟩,
⟨1506,0xd646a6f4dd9d008c84001f20f107083601a00c105b02c01500a004801c80d20610248104040005,3,0x66d4c0405e2⟩,
⟨176,0x3645ac8d3767402000f907903c41c20d0064030416c0b005402801200690308104040005,13,0x5e2192c187441800b01e3a1738cc6999f1ed466780f413b8⟩,
⟨1506,0xd3665d8150090039014007002000a0030010005,6,0xbfb8081053a1364437046d⟩,
⟨176,0x34dd9d012504001e40e1064030416c0b0054028010e020,42,0xcd8017f3344614805219b5300a600cc04062202a832582f100911a345c486c800b01ed46678ccf81e822ce4398cdc8eb1076257b8782876f255001a8236998c07400438006860b0b9c66349dc0bce⟩,
⟨54,0xce866902000f807883a01c20d0064030416e0b005402801200780308104040005,32,0x1dea00d8179018302f656fccd804d910dc65887ca8c96322666780aa059903d001a8236998c0c161738cc693b8333e66907cb9808305c66d47cb12a8⟩,
⟨945,0x674334824a08003e01e40e106803201820b705802a014009003c01a4040005,44,0x28703a64746194d322a6450a36142f0d5802886ce061e333c514c64b199a0dbc12041628eb1006c38285fd00b6302a6020ccf99b5334827207cb0f971e3a4aa0035046d3318043830585ce331a4ee05e715f1⟩,
⟨2096,0x3645ac8ce804602000f907903c41d00e106803201820b705802a01400900308104040005,37,0x15502bea5630aba946c2b7c3468a17969301221260c8a8e250bc41364af80d9c192c35e8705031d02a82fe805b006a08da6630087060b0b9c6634af8999f1ed466780f413b8⟩,
⟨4700,0xdeb6ea76f9b21d2108243e010007883841a00cd05802a00d205002080d80500240100064022005,22,0x498852312443ba4acb0b5510543b88bd500781f8855d4b8e0f232b6456fcadf00801e3a043830599b0⟩,
⟨2096,0x3645ac8d3767402000f907903c41c20d0064030416e0b005402801200690308104040005,58,0x7bc0b23136c26343810c150dbc1c847e20fcb28a62decb48946928d865e0c8a996032c8497068d00a402fe66c027006221170668864b184330a462d0cda8cd60c3a6018c02980330046020418199e157407a07648f1d33324aa4954046d3318043830585ce331a4ee0af8999f⟩,
⟨4700,0x35359a4cd1099c1f20f2064030416e0b005402801300900348104040005,32,0x16aa14acc148fc41eba060ca3b19b00b00514ccda8e0a117205ec08c81d4090213645fd886e0c3a3260ccd0f1d25524aa0236998c021c182c2e70a3b⟩,
⟨4705,0x674049411808003e41e40e106082dc1600a0048021c06e020,25,0x10692a96498cb2a957032da51b055899152be0514c2c70e0a03b004645fd000d1e3a3c1430585ce331a4ee05e715f1⟩,
⟨5205,0x369db2110485200b004d0248050022005,3,0x5fc05204de⟩,
⟨1623,0xdeb6ea769db21ce808c041211e08d04001e20e106d834019a0b005001a40c004101b8064022005,27,0x195c4f0002d0ba6042462c87ef16aa51807200ee21f883a70b8e15b22b7c39fccb2194e1e3a01a8087060b1c4a03ccc08198d⟩,
⟨5720,0x34dc1c00cf04001c20db06082dc1600a8050027c10e028,9,0x8672ae043789ad946c28c043b0a2995f1⟩,
⟨5938,0x6f5b753b2213389282800f907883a01820bf05b82800b0020,10,0x3888fc41f96266cb3e8ab92bfa30f05e70a3b⟩,
⟨1623,0x1b22d4de9bb3a024a08c84001f20f107083641a00c105b82c01500a00438180092020,58,0xd8c4c053a24f04c6808f10ce04103561655285e55c0a3617322cb06454c7606571a3451547c8975b1c142f3878e876f25524aa0035046d33180e8008705ce331a4ee000695f1337228ec758981630126008c08180330a45fe0c029843300c22e078299b0334466d4c04199e⟩,
⟨945,0x34dd9d012504001e40e106803201820b0054028010e020,48,0x79a07b804884de1a3403cc71c0f231d3256f8ca6996232de65b855899152be0195c64b185d30201874c01926124b828ec7588830333e459c87319b9076200345e70f1d1e0a6638cc8876f0b9c4ee0236998c331a0e80af880b0⟩,
⟨1623,0x1b22cd104601980c805402601200610280104040005,16,0xbc402447b50c961a3466780aa01e800d411b4cc6010e0c161738ccf99a4⟩,
⟨2096,0x69bb3a024a07c03841a20c806082dc15009003c01a4040005,43,0xf204ea0ce9131a36704ad80910c3c313868d0d57333c3258ccd05830b10120451d8eb10cae04645fd00b630c46020bfd999f2e245c8ccda99a413903e587cb92a808da663030585ce331a4ee05e70d90⟩,
⟨1623,0x1b22d6466881980c805402601200610280104040005,21,0x145533601888cd10c9630a466d430e98053006602068d199e0cae07a0954046d331804382e7199f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨176,0x1a6ece809282000f207083201820b0054028010e020,64,0x18bc3be44ea8ce91094319431a07ef02fe1fb0cd8099a131a0290cd108b8053a3258bfc185230c666d40488f6a0c3a6010c0298033004602068d0d57333c498492e0a3b1d62195cb8917231eae667c8b390e6337220c06c803b101602f38782998e33221dbc954006a08da66301d0010e0b9c66349dc000d⟩,
⟨54,0x36fba6ece809282000f807883841900c105802a014009003901a4040005,22,0x240999a1d62667801b19b51eb620c02ce8f96179c3c74cc719910ede4aa02e713b808da6630cc68f57⟩,
⟨945,0x33a01c00d304001e60e106403041700b005402801200780308104040005,25,0x14d119083258705145002a8079c5fd146c301013e02cc99b52f5066780f405ce277011b4cc6198d2f6c5ef8ccf97dc⟩,
⟨1358,0x1a9acd266884ce0f306402a01300900348104040005,14,0xc198290b0022c42a704d910dc3260ccd046d3318182c2e70f67⟩,
⟨54,0xd37674049410007083201820b0054028010e020,47,0x498c836947428a6163870501d802322fe8c0419b52f5066782a715ee14763ac41d8991531f06428b109641006c1accbf095e52fae5f58bdf17b62ec65df47b380b0001a3c74782998e33221dbc1d0060b0b9c66349dc0bce⟩,
⟨176,0x669334424a07c03841900c105882a01200780348184040005,26,0x180183167421b864b0d7a02a82fe8c1718082ff6667ccda99a413903e587cb92a800d411b4cc6060b0b9c4ee05e709cf⟩,
⟨945,0x6c8b5919d008c04001f20e807083201780b805b02b81580a8050026012006102080c0040005,31,0x639890f962527e050d41f70e252aa0195c24c05e21b3832586bd0e0a063a05500f38bfa016c01a8236998c021c182c2e7198d333e3da8ccf01e8⟩,
⟨945,0xd916b234dd9d008003e41e20e106403041780b805b02b81580a805002400d206102080c0040005,50,0xcb1197a2e1e5a446ab8fc408263bd43908822064c00c8048009b1676027c14e86573360219c41a04e00c44668845c0c9630865fe0c2917ef336a1874c031805300460201d88f1d25524aa0035046d3318182c2e7198d333c07a09dc199f⟩,
⟨1433,0x1af6d4e66882300f907903a01c20c806082f81780b805b82b81580a805002400e406102080c0040005,30,0x31d160a244628a8af083ee31cc6428aa804980bc457c064b058e1af438280aa011917f401a8236998c021c182c2e7199e03d04ee055d0ec9⟩,
⟨945,0x1a6ece809282000f207083201820a8050021c0c2020,65,0x145b1404355c36f16120826104077a8822064c10b8048009b2bc22cec04f829d3360219c2700622334422e064b17f830a466d430e98053010166455d03b11ed4669cac51569333e459c87319b9016066780f40ec91e3a3c14cc719910ede4aa003505ce27700034236998c331a0e804e78c36187030e401b0bce⟩,
⟨1433,0x34dd9d012504001f00e106403041620a8048021c0c0020,47,0x208820980901aae0a7459d8e6307de328c7050867192c66680ec011917f40d8824098082ff6667cac51569336a669041809c81f2c3e5c0400f050ede4aa0cc5806a001a11b4cc6060b0b9c66349dc0bce139e28ecaf70eb1⟩,
⟨1437,0x34d99a413383e41e40f106082c415009804801a40920410130064022005,18,0x2958f5d16aa60a4cd80fc4336a060c45c817b09ba120443712a92550043830589cf⟩,
⟨1437,0x19a4cd109282000f907903c41c20da06082c41500a004f824010e06002c812404c020,35,0x5d14911945e2470450c74313f009306678ccd059d19460034236998c0c1617389dc09cf187030e48b398ec31cc6314ae515f02bdc3ac4b160c36179c382878e8f05⟩,
⟨1437,0x33a19a412504602000f907903841900c105882a014009004381e00c0020,48,0x1b8a31dc28f187216aa60acc160fc4030605ec26e848110dc32582ce935b2b9463b0af805830b00163870501d802322fe805b0f1d255211b4cc6010e001a182c2e7198d2770273c61b0c39179c28ecaf70eb121cc3c14ccf99b9⟩,
⟨1623,0x1bd613385002000f907883a01c20dc06d833c19a0c105d82c41400900300130082020,20,0x28144f78b0a8fcb0e2265f47e2194917b43a70b8117272552273c61c0c3914765c48af095ee⟩,
⟨2096,0xd37044015004f02480e80600280100044010005,6,0x41104130120027c14c04df⟩,
⟨945,0xd37674049410007903841900c1054028010e020,54,0x74c8ab81f22195c8c78d5710602cec43380f32e2422e068d199e0e763258ccd18432ff06040cda861d300c6014c0198080b3a5628ab4999f21cc66e42cc95ee14763ac41d88f1d1e0a6638cc8876f00d417389dc000d08da6630cc683a0139e30e401b0bce⟩,
⟨176,0x674334824a08003cc1c20c806082c415009004381e00c2020,34,0x50b01d803ce60209f819b526fe4f90ae5190a33445884ccf00b003d04ee00068f1d331a30d861c0c39179c5df4bb197d72fb05794bf0999f2fb855a43598f05⟩,
⟨54,0x69bb3a024a08003841900c1054028010e020,37,0x180803b066d49f819a226fe4f90ae5199e2c42153851d85991d6202c0ab486b32fc25794bec17632efa0ec461c8c38186c00d8cc693b8001a2f3878e8f05331c66443b783a0⟩,
⟨176,0x6eaf591a6ece884982000f107403841900c105802400cc06102080a4040005,40,0x1a0656ccad3072511ee50d4a17824b0b2c5c48210008f01200fb868d009f053a1cec2700351096c11b42e6815400200200ccd017b114401d0cc7199127703258ccf99942ff66020c1719b5⟩,
⟨487,0x1bd7cd1099c13009002080a404000a,5,0x4b606c411b42e7198c⟩,
⟨945,0x6eac4ce24a0e004001f20f107403841820bc0580280060020,8,0xe2e59f4a34946c179c590451d95ee⟩,
⟨1358,0x1babda807042000f907903c41c20cd06082dc1600a0034818009204101b80c0052020,15,0x4c0438b95f52ed25a4445a15f032f06454c88991232203c74b209712⟩,
⟨945,0x1b50d6469bb3a224a10204001f20f107083041600a004801a40c00490148080030005,43,0x38d805d851b0b2c044c7e2942f2ce40ec42a70d1a10280b7c16e873b06a212d823685cd01003c740bd88a2179c01d0cc7199127703b6845708af2ff66054c171845336a22e0ccf199a332828ecaf70eb1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨176,0x1b22d6469bb3a224a08003c41c20c806082c01500a004801a4040005,52,0x28d8645459114532be011b436e0d9c0c3c382825b099a134e26341ac812e025e0d8808703b103ce57b851d8eb101604ee00400f1d331c66444510bce2c823c68c0419b511703b38cd88f5e1db422b8457982311623da8ccf199a10d83258ccf9994⟩,
⟨945,0xd376744230110087026012006102481040740300138080010005,12,0x476108004f82aa005e138023685cd02a80040cc71991⟩,
⟨54,0x34dc24a08003841900c1054028010e020,70,0xcb119802e5c59e4b9616152e521c5c6ab8fca2e240a6067b8f231a340240075073b08da23c82e682e9025857b851d8eb107622cec0c195cc1872273c058188c2fe03b404588f6a305c6020bfd9167336a3b6845c08ae115e32587ab999f333c4398cdc8074114405ecccd0f1a10d8665001b13b8001a2f3878e8f0533326638cc883a0⟩,
⟨49,0xd366693344140094044015009804802000ac050020808002e005,18,0xc000245304c1b7c38680310060060c179017b09b221b8008006a08da663030585ce⟩,
⟨176,0x6f5c0d206501d80e006e014,3,0x149477487ef⟩,
⟨945,0x1bd713301e00e4070034812007c03b01c00dc050014,8,0xfea3bec40d08430160278055d183b⟩,
⟨1358,0x8640d206500a0030010005,3,0x6062c87ef⟩,
⟨1433,0x3757ac8d3766881e20e106483041600a805002400f007203481840b605602080c4040005,53,0x146b2e5857f47e60b651df23bec421854e1aae10481e903f70cce57c4122883407626004c448845096c26684c680101e3a3398764806a08da66300870f570452606cc5d0dfa333400c46ff8d7a17f40464c04060b0b9c6114c1717fb336a6638cc893b8⟩,
⟨1437,0x3645ac708003f41e20e807083701b40d806803341820b0050027411804c,8,0x2e4a3430a3d1963244a5c78ad98d02⟩,
⟨1623,0x34dd9d012504001f00f107083041600a8050021c0c2020,69,0xf76168845207e6063a28c6517893206de08322d505bd8fc50e4a16740798d1a01220fb8217029d07de16647128d9c1ed46678ccd00310b1c37fc6fb8d7a1c1405d808c8bfa063a2b44c599845305c6054c0417fb336a6690cd38f961f2e3c74782998e33221dbc954198b00d40034236998c0740182c2e7198d27702f38b718036⟩,
⟨2228,0x6eab643ac8d4d84001f20f107083241820b004381e00d205e02b01500a00310140050022008,33,0x40b07a4355c794054e2b5456fc1288ef510945a4c7810e2533603670bed0f6b334466b0008000d1e3a5b8cb2096f0333c6224c33184d311021146730f57⟩,
⟨2562,0x3757b22d6469bb3440f107083241820b0054028012007803481840ac05402080c4040005,8,0xb3236707b5199e33341364236998c⟩,
⟨1433,0x34dd9d012504001e20e106082c01500a00438184062020,37,0x5991b303d9c8b38a02116837e86bd0bfa063a2b44c03988831122114ccd04b609b23c143b792a819cc00d8035046d33180e80087000d0c161738cc693b8179c3d5ccdc8657⟩,
⟨2228,0xdd56b1f4d99a212504001f20f107083241820b0054028012008703081580a8020,48,0x243e5034763136424465ef48cb98e631c051b0adf8ef52c4a58acb4983ee1e0438942f119b01b385f687b599a21e3a3c14954006a021c5b8cb2096f0335835e85fd858e0232187430585ce179c00349dc142f0d581238236998c⟩,
⟨2744,0x1a6ccd266884100a804c02401000560280104040005,8,0x625fd8c1498400232187430585ce⟩,
⟨3034,0x6b1b4d99a212508242000f907403841b00d006082c01500a004e82400e405602a0140040005,26,0x90f940d31cc6380a36147a2c4a58acb160e251b2a50d468e009107dc1788035046d3318043830585ce27702f38b20942f⟩,
⟨2228,0x6eab4d99d0cd209282000f907883841920c105802a014009004381e00c2020,35,0xc4bfd1844305a622463d8f001dda2f6855c08b40d5837fc6bd0119063a2b442470bfb0c3a3c747828ce600d40034236998c0c161738cc693b8179c3d5cb7196f0⟩,
⟨1525,0x6bdb58e23108003e41de0ed074039c1c20c105f828013e09d04b01840b2019,7,0x488c926863a0bea4d70a1798e6⟩,
⟨1525,0x3645ac8d4de74023010007c83c41d00e707083241820b005002400cc06102080c0040005,43,0x944205984930c65fd420900c50dbc17d46ab8f2828d856a8adf95be285e5894b159693093038942c70dfa1af4367008c8bfa063a2b440080ce600d411b4cc6060b0b9c66349dc16e32c825bc0cd3999e⟩,
⟨1525,0x6eab3a19a412504001f20f107083241820b0054028012008703c0184060020,50,0x29207110e422d547e215a41a340244c2180141f966018c0198080bea56d862c8ee90fde3bd463d0f0233605f687b599a2333c666845a19ac1e3a3c1495492a819cc01a8236998c021c003430585ce331a4ee05e70f572dc65904cdc96f0⟩,
⟨1049,0x1a6ece809282000f107083041600a8050021c0c2020,55,0x4990a30162b0dbc51b020c8b7b0e4a50d4ad20d1a333402442170031053a0fbc2c70dff1af405d808c8bfa15a26114c17181530105fec11499b50bea1664b7819b92c82195cb718f1d1e0a6638cc8876f006c662c035000d08da66301d0060b0b9c66349dc0bce⟩,
⟨1433,0x37afa6e13302a00e206903281840a004101c00c0058028012008002800f,10,0x4f285210e362c78411042312aa3ba4c229899⟩,
⟨1433,0x69bb3a00f807803841920a804c024010e0780348184082020,59,0x64a8683991f1e46464c4b816b210863b882cc99b0286a3da87270f951a340134ccf199a00623828048809001300fb808c8bfa15a20da414e809f31326114c1718082ff630404cf84ec336a3cd478f8f961f2e020078e998e33224aa06730ec900d411b4cc6010e001a182c2e7198d⟩,
⟨1525,0x37ada6c07c83a01b00c1058028013009003f01f0082005,8,0x3a828e8a2b15fd28ec3f107e592a9⟩,
⟨49,0x1bd7d3666933440a804c02401000560280104040005,8,0x626114c1717fb0232187430585ce⟩,
⟨74,0x1a6cce866901f20f007083601820b005402801200690308104040005,36,0x9423b42fa8b5412122c78602852b1ec43d8076788c511863cdccda8031315c2ae06ff8df71af405ec56884d917f621b830e8f1d00d411b4cc6010e0c161738cc693b8⟩,
⟨1525,0x6bdb591a9b125067033410007c83a01ce0e106d02fc1780a004e82580c205900c804401a005,10,0x9fd121f26b850d431d0d1a244602441f7199e⟩,
⟨1525,0x6d3b5edac8d4de5d849419c0cd04001f20e106d02fc1780a004e825812006903301840b20500180080032005,13,0x17f7002a0a742fa8c590fde3b7877a8f1d255001a8236810e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1525,0xda76c8b591a9bce8092823010007c83841920c105802801200870388184060020,53,0xf2312f45a70a2018970e46008814e809132f03468cb611912c5e3b8877c8ee60bea2deca3618e631c058acb140e250b1c367008c8bfa063a2b4478e8f0525524aa0035000d2c825bc0cd397da182050bc24c04ec333c182c2e713b8179c11b4cc6198d⟩,
⟨1525,0x1baad37674049410007083041600a8050021c0c2020,60,0xa481c6c3868b1e1044108c4aa8ee91dc4464068d009101200260026829d013e610cbfc1896300c6014c0185f5337e66c060804ec2fb466884d50f3733583c749540ec900d411b4cc6010e0c161738cc6964133726678ccd004a2de0166401b076f277010641d0198e33223c145e7000d⟩,
⟨1623,0x3757ac7d3709982000f907803841b00c105e02c01500a004802000f006902f01580a804802080e006202000b8050022006,32,0x123c2d9c5948b3108243f301fb94690cce58ac41a02453120600471283b1310862246ce0f6a108a3d1c25b04bd09a226684c68f1d2c82606cc5d19b5⟩,
⟨2228,0x3645ac712504001f20e807083701b00d006082f01600a004e82300ac054,13,0x121f281a51b0c7318e028f458acb14162c1c4a3670bed1641⟩,
⟨74,0xd37674049410007083041600a8050021c0c2020,63,0x503490f947a31cc6380a3a162c32e05f5cbeb177d1f12459c45a14351a3402441f7029d009a195c6ff8dfa1af405d808c8bfa063a2b44c0a98082ff608a4cda85f5333c666802516f0337259042cc84190c160438035046d0b9c6630cc693b8002000345e70f1d1e0a6638cc8876f0740339801b0ec9⟩,
⟨1049,0x1a9bd3766882000f807883841920c105802a014009003c01c00d206102080a4040005,46,0x7e2859d181050d47738ee91a34206804883ee1c4a060c14e862e1bfe37dc6bd0e0a140411b40bb0be417f41d1c2e7198c1e3a33984510074331c66449dc19a41ed43e5cccf16e32ff66020c0a982e316666d47cb12a8⟩,
⟨1525,0xd90e9bb3a210007c03c41c20c906082f01600a004e823010007803481980b803c01d80e0048014,21,0x146b2b2c5630aa7922d288057c47e28a360a4c02c07748ef51daa3c74cda8f9633603e50b718b3b⟩,
⟨1623,0xd3767472ee0ff06082fc130017,5,0x586146c5158afe9991⟩,
⟨2562,0x1a6ece884001fe0f107403941c20c906082f81780ba05c02c014008c,6,0x917154f32225660a36146b⟩,
⟨2562,0x1b21d3767472ee10007c03841920c105e02c014009d04602000f006902f017007c03c01d80e0052026012005c028008,21,0x9e00fea28d8af88a020cae3b8817e8ef91df63b982fa93b81e3a2354cd80f94307666d47cb0b3b⟩,
⟨1297,0x1a6e12504001f00e106082c01500a00438184062020,59,0x48dcab315a932c66314c9119231dc4464c62c8c5d00320fb850106ab164414443170dfa1bee3828157812f021c17342368802096c26604cd09a7131a3c740bd88a2179c01d0006998e33224ee0ccf199a332866c07ca16e311aa3c14436004a006c6020c0a99b51f2c1dbc95403a0⟩,
⟨2562,0x37afb4ed37674418208003a01840b604101800a404e02000e8050010005,12,0x47e012038e85120d780040c0a984505e405ec451182e⟩,
⟨3034,0x1a6ece884a02000c105e02c01580a6050010407a030014806402e005,15,0x641cc890a2328d85784afa954f2be224f051b08ec0238242458f058e⟩,
⟨1525,0x1b21d3767472ee10007c03841920c105802800f006903081040600290138080010005,55,0xde4125057b101817d4290871d17b448b4a2006ab140459c87e28c0807dc18b86ff8df700320abc097810e0b9a4ee000800801e3a6638cc899b01f285b8c46a9808308a62cc179017b114460b8cda8f96103e3ba47738c59103423386730f6a1f2e6678ccd1994⟩,
⟨3173,0x6c8b58e10007e83c41d00e106683241820b0050027411804c,6,0x2ce96e92eba3408b719435⟩,
⟨3985,0x3757b22d3767442000f107403841920c1058028010007403601940c204402080e006002c013809004001800a0044010005,24,0x13cc23b00850b4f10182d507e2872518ca165868d008f01220fb800c93b8331c6644ccf199a33286690c5999b5⟩,
⟨3985,0x3757b22d3767442000f1074039c1c20c906082c014008003a01b00ca0610220104070030016009c04802000c0044010005,23,0x51acaf8972a146c355c47b8b7b053050bc38e8093022615187c893b8331c6644ccd199433485fecc2299b5⟩,
⟨3985,0x6eaf645a6ece8e5d82000f807883a01ce0e106483041600a004801d00d8065030811008203801800b004e0240100060010005,25,0xd1a18ca02441f70596053a02ec3910b5616e636187180f9127706638cc892a8333c6668cca19a42ff66054cda846d⟩,
⟨1049,0xd3709282000f807083041600a8050021c0c2020,76,0xdb84980caf86df18ca3408ad9971911d83f14210042e1c4a30201f70d1a07de16383170dff1bee35e800c80b1055e04bc0870f9101aa11b4cc585f518b23b9c7748ef510340bc80c18511083262ccc22982e30105fecb7199b0336a3da8cd208ce11aa3e507cb0f971e3a3c143b792a819cc00d80bd88a2179c01d0436000d331c66441d013b8333c6668cca004a⟩,
⟨1297,0xdd4ec8b591a6ece884602000f907883a01ce0e10648304160080036018408803b0148080032005,28,0x30c431087e20ce916543468abe95752a9e355cacb15aa2b7e56f8b498e251b3837dc3140d7a025c04bcccf199a33285bc059d96e3⟩,
⟨1525,0x3755ba9d90eb234dd9d108003e41e20e106483041600a004382000f0070034818407803b01c00a4040019,33,0xfc41f062d3c51b09e613c01470c5718033010144462c8ee71dd23bd463d0f0233605f68cd119ac1e3a3398b2096f00a5a0438ccf199a332805ec00696e3⟩,
⟨2858,0x6eaf4dd9d1cbb84001f20e106483041600a003c01a40ca05c02080ec0700310120080010005,40,0x2d3a3e9891215fd288065e4cb9969828ec59c83558f8407dc3f144f3015b146c00644ce05210a1202c062c8ee71dd23c74ccf199a33285bc04cc0b3b021c1734cc7199127706054c5999b5⟩,
⟨1318,0x3591a6ece889282000f907883841920c1058028010e06101d80c4052020,55,0x5660ac115bf28d86588c8a996e32e058cc7bb05261f8a51d832b82fd1df231e85950dfa1bee0abc0979808336a17d4b718f1d1e0a1dbc95492a819cc01d0b2096f0134e2668446052d021c173423684b607406638cc893b8333c6668cca08a213302f380bd800d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨1318,0xd3709282000e106082c01500a00438184062020,54,0x32b946c05fa3be4b158c7a164438945950d9c1bf437dc31402af025c04bcc0419b5135a237c293052d021c173423684b6111826604cd09a7131a3c74782876f19cc05ec4510bce00e821b0006998e33220e809dc199e33346650025164133725bc020c8036⟩,
⟨1525,0x334809804802000fe07403301040760300148080028005,15,0x60c125982a30442780c20983f0a281c745930b1e126200400bd88a2⟩,
⟨2858,0x37adba9d6469bb3a20f907883a01b00c906082c0100074030810407c03a01800a40400140088034010005,16,0x30540ba4c2085150e422d547e215a41a3423b00488090333466500bd88a2⟩,
⟨2858,0x6f5b591a6ece883e41e20e806c03241820b004c0240100074039018408804101f00e80600290100050022005,18,0x47604201212060c148871d30525fdcc20801401022ca8954817b114401d0cc71991⟩,
⟨2858,0x6f5b591a6ece883e41e20e806c03241820b004c024010007f03a01c80cc06102201040600290100050022005,13,0x183305208fc2918a5a16a82ca82fa8010331c66440bd88a2⟩,
⟨3173,0x6b2353797607f03e41e20e807083241820b004802000fe07203601980c204101e00ec0700300100030010006,19,0x1bacad20c071a3435f42738231053a5fe0bf79842308060fc38e8b2612624aa4b78046d⟩,
⟨3330,0x334814104c02400d803c01d00e00600290100044018005,13,0x4200522060c1bf97f830540edcc211841308002000bd8074⟩,
⟨3173,0x1bd6d6469bb3a397608003f81f20f107403841920c1058028012008003c01d00e406c033018408804101800a4040005,28,0x1f08644851b146c14b42dec38e8d0218ca50bc04981130a8c2ca87e580102552228803a198e33224ee0ccf199a33285904b78046d⟩,
⟨3985,0x37ae08003a01040760380180090040014,5,0x9e50e3a148458f1845⟩,
⟨4700,0x6f5f6f9b21d6469bb3a210007c83c41d00e7068032416008704001d00c204402080c00580290100050022008,20,0x231c657c51b172a185e0ba46ab88ec05543e4468d009100326668cca017b001a2288bfd982e⟩,
⟨3173,0xdd56b234dd9d1cbb09282000f907883841920c1058028010e08003080c0052020,48,0x2e5451ac6ab8b7b053050bc38e80930226151892e00d5308a5fec63288a2179c01d0006998e33224ee07748ee718b231e87b5876f19cc3d5cadb0ef51e045f68cd616411e3a3c1495419b033446678ccd19942de05b8c23683a0⟩,
⟨3173,0x6eab591a6ece8e5d849410007c83c41c20c906082c014008703080c0052020,36,0x122346814e95a42ff63ef47e58c151b0c3050632846d179c4aa403a000d331c66449dc15b61dea3c08bed19ac2c823c7478292a8074066c0cd1199e33346650b7816e3⟩,
⟨1301,0x334809804802000e804101f00f00740300148080032005,13,0x57a055e060cc02182a3082145428a071d02f6228803a010e⟩,
⟨4686,0x37adba9d3767472ee10007c83c41d00e106483041600a003c010407a03a,26,0x916924e2a9250a0cb5997931c65100b4c14761f1824f07e206ab11d82d5435e090916b66638cc8999e33346650b7816e3⟩,
⟨4686,0xdeb69bb3a397708003f81f20f107403841920c1058028012008003c01d00cc04101800a4040005,18,0xc19829047e148c52d0515249c17d47e58010255205ec451010e0b9a6638cc893b8⟩,
⟨2228,0x369db22d3767472ee24a08003e41e20e8070832418c0c1058028012008003a01980c204401800a4040005,45,0xec626c822d091197bd285e6398adf86ab2c505a4c5010e250b1c367031403ee03060abc097012f003260b8c04124e0ede05ec4510bce00e85904bed199e33346650adb0ef525505bc0b71810e0b9a6638cc893b8⟩,
⟨2228,0x3755ac8d37674449410007c83c41c20c906082c014008703080c0052020,39,0x60200978fcb1bfe305445a05cd18ca56d88cb8c591dd23bd463d0f0233605f687b599a233584ee00068bce1e3a3c14cc719910ede4aa495403a019cc6678ccd19942c825bc07ab96e3⟩,
⟨3173,0x6b1c1f20c1054021c0f007003481980c8048,4,0x22ce3da876d0c7a⟩,
⟨3782,0x3757ac8d3767441f20f107403601920c105802000e80610220104070030016009c04802000a0044010005,11,0x1c94ad2080c1a3423b00488f9100326668cca19b5⟩,
⟨3782,0xdd5eb234dd9d1cbb03e41e20e807083241820b00500240100074036018408804101c00c00580270120080010005,16,0x1f8a3020a3b0d7d16f60a7438e80930a8c3b18b7817fb308a62cccda846d⟩,
⟨3782,0xdd5eb234dd9d1cbb03e41e20e807083241820b005002400e806c032818408804101800a4040005,23,0x346804895a4053a3f146c30c141d8c0354236999a332805ec03a16f02ff6060cc1719b5331c66449dc08a2⟩,
⟨2228,0xd3709282000f107083041600a8050021c0c2020,55,0x2f6838e957d16f6569ca3b16722fc83f146040dff1bee0abc097810e0b9a3b1862c8ee71dd2319440f82f2030662ccc22982e301066d445a16e31eae3c74782876f19cc05ec4510bce00e821b0006998e33220e809dc199e3334665002519b92de0106401b0526⟩,
⟨3034,0xd3767472ec140088024010007803901a40cc06403081200820300138080010005,13,0x70d049623b02100090013e0a74c1184ec1d9e31e8008046d⟩,
⟨3782,0x6eaf591a6ece889282000f907403841920c10580280100074030811006002c014809c04001800a0044010005,36,0x244050a8cb618e331ba514cafa95582d3051d87c60a360e4a0ba440605961a3423b0047809107dc3e4400c93b8331c66443b7817b11442f38ccf199a33285bc0c1719b5⟩,
⟨3782,0x3757ac8d37674449410007c83841920c1058028012008003901a40c20300148080030005,35,0x3f1460414761afa2dec14e871d0126151876300d518b23b9c7748bda1e3a1dbc67316f02ff66114c59818305e460b8cda817b11442f3803a046d0b9a6638cc893b8⟩,
⟨3782,0x3757ac8d37674449410007c83c01c20c906082c014009003901a40c20300148080030005,41,0x121f27f44890c7198dd28ac0fb82cb169828ec02a0b390f8c1f980a7405d894c182a2d585b98d861c603b1823685cd1e3a1dbc95408a2179c01d0cc7199127706678ccd19942de05fecc0a99b5⟩,
⟨4686,0x6f5f4dd9d1cbb024010007803901a40cc0610280120082038018009c04802000b8050010005,12,0x11d83e442100ee901200fbc5ed029d08da662cbfd9845⟩,
⟨4700,0x24c06601f809c02e006,3,0x92c2bd880c⟩,
⟨4700,0xdd5e9bb3a397713303e41b00c1058028013008003c01c80d206603201840b604802080c0052027010006402e005,24,0x16ca3f304fa824d0cae047058f14760e361c9492e189b30463b3c63d00101e3a2288c171845317404b8c0419b5⟩,
⟨74,0x69b849410007083041600a8050021c0c2020,72,0x1f4c3ed8a14169d2880195c355947614043f147a18c081dce230c774925c249c65e0cb898e632d865acb14144b1c4a36706ff8df70c5035e8157812e025e043876302f2030662ccc171808336a66fc7b517da334e237c45a05262de066e4b208419333c01d0451017b333421b0cca004a1d924ee00068bce1e3a3c14cc719910ede0e806730036⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1049,0x19d008003c41c20c906082e016e0b0054028012007803801a40c004101b80c4040005,34,0x7c40e8932da6454c89146c285e1ab005d8db91b8c3828a298c7717f4076056898723028601cccf18883112666842284d9096c11b4cc6198d277033985230998⟩,
⟨1318,0x1b21d4de6eb34610007c03841a00c105b821c0f007203801a40c004801f00ec0700370148080032010,34,0x11b84082fe4355c4e989d630e2398c63b0c771df231b870506dc1b7631e8097012f06b214940581868301066d4cd20f961f2e0040040093113c005ec087000d⟩,
⟨1049,0xd3709282000f107083041600a8050021c062020,53,0x16bd2d705b0c8c99917338465b0adf0e991d2e2ac4cb0994b32243e1073296f00a4c14b408705cd331811b4ccf04b602f66668436199408325b8c9dc000d1e3a3c14cc719910ede4aa067300361d4057b85230a3b1d6201284c6899a1330267c1d00bce⟩,
⟨1318,0x36440f9079838416e048,3,0x667864a97da⟩,
⟨1049,0x69b849410007083041600a8050021c062020,52,0x28d82c88a298c760b0c1f6c157812e025e04382e68f6a08da667825b007402f66668c8a886c332857bc9308526301066d47a389aa1e6a10644f0099f133026684d3898d27700034cc719910ede4aa01d00ce6006c3a80af70a4614763ac40250bce⟩,
⟨2228,0x33a024a08003e01c20d006082c01500a0048021c0f00700300120060020,46,0xa360b5b322a02507460dbb1b8c0a6063b8d572fb461c8731999e31103828a29999a108a2fe80ec0ad10902079cc0417fb336a66907cb0f9701003c149540ea02bdc291851d8eb1179c01a82e713b8001a11b4cc6198d⟩,
⟨3782,0xce866904ce24a08003e41e20e106c03401820b0050024010e07802400c0052020,34,0x7e20b551f060aecccf0c7b031e6668c43982b0c3a60149308526335866d40f380801e3a3c1495495ee148c28ec5e70f5700d411b4cc6010e0b9c66349dc000d⟩,
⟨2228,0x19d0cd209282000f107083241820b0054028012008703c0180060020,30,0x38b17a828ec453cbdf17b628a649840ec1844300e6678c44999a108a21b876316f011684ee00068bce1e3a3c146730a3b2bdc3ac47ab96e3⟩,
⟨3782,0x1a6ece8899c49410007c03c41c20c906082e01600a004380c0052020,57,0xab9299451accaf972a2b54355c14c142f0126044c29091971dd23bc42368ef51034205040f85cd05ba063c0c18362308a60b8bfd99b0336a3da8bed19a41f283e587cb80801e3a3c143b792a819cc57b85230a3b179c3d5c0bd8074001a6638cc883a027706678ccd1994⟩,
⟨2228,0x69b849410007883841820b0054028010e020,37,0x16bd2d705b0c8c99917338465b0adf0e991d2e2ac4cb0994b32243e1073296f01d8c6678ccd086c332822d0b718f1d1e0a6638cc8876f074000d87500a3b2bdc3ac40250419⟩,
⟨1820,0xd37674049410007c03841820b0054028010e020,50,0x41104ac163c02407e6071c05303a3c6ab97da336e398c026999e0b001620705199a02322fe80ec0481025a6020bfd99b51e3e3cd47cb0f971e0a1dbc95400362bdc291851d8eb100942f3820c88b400d417389dc000d08da6630cc683a0⟩,
⟨3782,0xce8099c49410007c83c01c20c105802a01400900438120052020,18,0xccd199e0c3a66fc93099b50a4c079c46f8080001a2f387828a3b2bdc1738cc693b8⟩,
⟨3971,0x6eab591a9bce809283c010007c83c01c20c906082c01400900438180060020,39,0xa9c27406de1aae3468a2f118f01e65d1474d0e991d2e399402697f830206014c0192610a4c3cdccd60bce1e3a3c146730ea0147657b8758806a0b9c4ee0006846d33186634b78199e⟩,
⟨1820,0x69bb3a024a08003841820b0054028010e020,41,0x71628ec518ca298e9a03b00134c2298082ff666d47c1994b1f086678ccd086e1d8c5bc0cdc871c00d411b42e7198c331a4ee00068bce1e3a3c143b783a019cc00d851d95ee1d62012820c88b4⟩,
⟨74,0x34dc24a08003841820b0054028010e020,49,0x7172e9602a074d0e991cca013423685cd32d80d88c0a97fb156266d4ca59912337e3e1029316f03372667846f88d500e8666843619940e3822d020c95ee14763ac4750004a277002000068bce1e3a3c14cc719910ede0e806730036⟩,
⟨1049,0x1babd7b6b1f3a19a412504001e20e106683241820b1050024010e0780390184052020,58,0x31d119b28bc6480932129b03b03f1411b0c081f223b9c77484201034063c0c1801001003c747828ce618723d5cb719569021c60b8c5981761c1437dc6ff858e0130024014e806a085c0fbc6bd0bfa33165fec4e781193010182c2e713b801e611b4cc6000d302a66d4cc68bce⟩,
⟨1049,0x1a6ece809282000f807883841820a8050021c0c2020,55,0x4990a2d86de1aae031c209882508323da8079999e1a3466682170090012200c41f7829d0b1c37fc6bd0e0a02322fe8568981530105feccda99a4334e3e587cb9999331c66443b792a8139e30e402516e3006c662c035000d08da66301d0060b0b9c66349dc0bce⟩,
⟨1820,0xcf02f81760a004f827412c08e,2,0x92d93f0⟩,
⟨2228,0x1c80cf03a01b00d006482f81760a004f827412c087,5,0x11fd2092450838e13f0⟩,
⟨2280,0x348597608802ec16c090030814006c030010007c010005,5,0x8e80120031c14e846d⟩,
⟨3782,0xd6384001fa0f907883841920c10588274120078,3,0x4a6c7c61569⟩,
⟨3971,0x8881f40e403c01d00e006c0300148050010005,6,0x8489da05e05fd8bfa817b⟩,
⟨716,0x1bd6dd56b1f4859d012504602000f907883841920c1058828012008703c0184052020,55,0x60a8166037e012023a0063829d1f062d547e20ec603b01b7845a0b3b2b946428c76162833841260712858e1af4367008c8bfa15a20c740400f1d1e0a4aa495409cf186c30e4b71806a08da6630087060b0b9c66349dc0bce2de005ec0068f6b2fb466b0cd819a2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨716,0xdeb6eab58fa6ece809282000f107083041500a00438184052020,45,0x811047e2794390810916aa3f1076306ac017a060c62c8ee6308660ac17b8310300c6014c0182cc00203c14ccc998e33221dbc9548036139e0128035046d33180e80087060b0b9c66349dc0bce083205ec0068f6b⟩,
⟨716,0x6eab58fa6ece809282000f107083041500a00438184052020,62,0xec071c046c5728c760f912c50108021700d51dd238941f7881a0b1c36706ff8d7a031e060c0bb011915a20c74029982e302a6020bfd82cc2fb43daccd6001001003c74782998e33221dbc67309cf186c30e40250f57331601a8236998c0740043830585ce331a4ee05e716f0083200d80bd800d⟩,
⟨716,0x358fa6ece809282000f107083041500a00438184052020,37,0xc081dce3ba47e28c651d8c37fc6fb818f02ec014cc59982e302a6020cda82cc1e0a6638cc8876f19cc00d84e7804a1eae01a8006846d33180e8030585ce331a4ee05e70419⟩,
⟨716,0x1a6ece809282000f107083041500a00438184052020,59,0x3e0c15301d40dbc22d0c761625338438946ca8b4b16aa62b87e20ab8006216383560dff1bee35e808c8ad1063a554026e8b3a091c2fec30e999a333c0b3078e8f05331c664495489cf186c30e4b7195692b140128035046d33180e80087000d0c161738cc693b8179c5bc020c8036⟩,
⟨716,0xd37674049410007883841820a8050021c0c2020,56,0x28b649906ab86de082610b806380f307de0df468d058e1af40240048811917f40088bfd1814300e2cecc42988831126668433884510dc0b30b7819b908320200782876f19cc273c61c8f572dc600d8ab4958a0094662c035000d08da66301d0060b0b9c66349dc0bce⟩,
⟨1049,0xd37674049410007c03c41c20c1054028010e020,66,0x90f80f331cc3468746009107dc4fc06e302980d5831dc6ab97da017061c8731999e1676621cc440e0a3334219c42281d8058a2fe8568848103ce6054c0417fb336a66907cb0f9701003c143b792a819cc273c61c0f572dc600d8ab4958a009401a8236998c07400438006860b0b9c66349dc0bce147657b875882cc⟩,
⟨2533,0xd916b1c49410007c83841a00c906082f81700b2050021c0f0060,17,0x135d2c144134828974507e43994c8516251d2e652c7c215ee1d623c7478296f0⟩,
⟨2533,0x358e24a08003e41c20d0064830417c0bc05c02b81580a8050021c0f0060,23,0x4d1c99413e4294c4dfcbec17d62f6c459c4f296252bc23a6474b954b32963e109dc0f1d1e0a57b875896f0⟩,
⟨716,0x69bb3a024a08003c41c20c1054028010e020,53,0x11440d583f2c050871130166044c2098ec1f880ae40bd82c52bde0750aa804dd16741204437061d192a6668ccf09e5083257b851d8eb10598182c087006a08da1738cc6198d277000343b792a9074033984e78c36187030e45e716e3006c55a4ac5004a⟩,
⟨1049,0x69bb3a2140094020008203a01b80c0052027010006402e005,4,0xe3a15ec08e08a2⟩,
⟨2562,0x3757b4ed3767472ee0f807883841820b104801d00d806102080a4040005,39,0x57845118a360832641c94d86ab1f8a2808604058e0c5c37fc6fb82af025e04382e68c36187255a403a0b3b2b986678ccd199430106114c59881f030660b8cda998e33224ee045109cf⟩,
⟨2562,0x69bb3a224a08003e01e20e106483041620900438184052020,62,0x7e60b6a2c263de0a64971e1a3436186bf84e70e4a027c51b080c08400ba817488f21aae0354155046d1404465c7738ee91dea206840f818f030662e8c1717fb336066d47b519a41f283e587cb8f1d1e0a66643b792a819cc273c7ab817b11442f3803a000d331c66449dc0b3b2b986678ccd1994⟩,
⟨3221,0x3755ac7cdd65dc49411808003e41c20d006482f81760b8050026012008703c01c00d206101b80c0052020,35,0x1454774857b1034060c03e06bc0d5622d0c761625338438942c3058e1b3837fc31402af025c04bc0400f1d19cc22885e7007416765bc008705cd331c0034cd60f6b⟩,
⟨3221,0x37ada6ecbb89282000f107083041500a0043818406e020,52,0x1f881c8476308110d56147004b090911e40050174818318b2610cc1582f706206018c029803192a3c14ccc876f2552273c61b0c391eae5b8cae6017b11442f3803a0a0210d8012801b03a0021c1734cc71991277000347b599b5333c6668cca02cc⟩,
⟨3221,0x1bd6d3765dc49410007883841820a8050021c0c2020,46,0x97863a05ee5ad477891932f5066e0b09160a142c6428af795e1146c3254bed19a71ed666b0cda8f1d1e0a273c61b0c39179c5b8cae6017b00e80034ccf199a33285bc0501086c059801281d000360b9a6638cc893b8⟩,
⟨575,0xd3765dc49410007883841820a8050021c0c2020,54,0x76307250d565ea035e10e40e3a578411f8a361dd23bc420c8c650b1c37fc0c78183055e04bcc22982e3010325408705cd00203c74782876f19cc273c61c8f5702f622885e70074001a6638cc893b816765730ccf199a33285bc0501086c059801281d00036⟩,
⟨3221,0x197607082400e406102080c005202000e8050010005,10,0x6be829d01765fdcc088081011e1af0451046d⟩,
⟨3455,0x34dd9d104c024010006702080f006e0300148080022005,9,0x7905b8063c040017b114401d0cc71991⟩,
⟨3971,0xe406c01e00e006002d0148050022005,4,0x7700204048017b⟩,
⟨3980,0x6f5b4dd9d1cbb09282000f107083241820b1054024010e06101b8080030014,39,0x6108c15872105d223dc4790f831dce31946bf8c1416aa3f107630596192a3c14ccc876f255233984e78f5702f622885e70074001a6638cc893b8140421b02368f6b336a6678ccd1994⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨3330,0x37ada6ece889282000f107083241820b1054024010e06101b808002a011,40,0x2fde08c414f03b60de224b847b87211a043b9c6328d7f18283f107630093022615180080f050ede4aa467309cf1eae05ec4510bce00e80034cc7199127702cecae6199e33346650501086c⟩,
⟨3455,0x3755ac8d4de5d82000f9070832417009004381900a003801800a4040008,14,0x68d009123220a7477102f0255005ec006846d1ed666c0cd1199e⟩,
⟨3985,0x1af6d6388c42000f9074039c1c20c505f02f01760b8052028013e09604701840b2019,8,0x28024ca092d934d2eaa18e89ae18ec⟩,
⟨3782,0x37ada6e12504602000f107083041500a0043818406e020,71,0x1ab036e0ec61f223f105aa90490a2a47f447b919700f05298bd40ee71dd23bc46bf91932c4a6708712858e1bfe35e86ce034f01540abc05600b601003c74782876f255230d861c0c392dc655a44510b3b2b9866e4b780a02334e66b064a8f6b336a6678ccd199400e86638cc893b810d8273c5e7000d1f183408236823f0598012801b03a0⟩,
⟨3330,0x1bd6d3709282000f107083041500a0043818406e020,33,0x9011e400501748c5930560bdcc0298031d8c34085e70f05333200d84e7804a02f601d0436000d331c66449dc046d047e0e807b599b5333c6668cca02cc⟩,
⟨3330,0xdeb69b849410007883841820a8050021c0c2020,42,0x2738d1a1afe464477897a82c242858c8515ef2bc228d868119b02fb46688cd619b52550273c61b0c392b9822885e70074001a6638cc893b8333c6668cca19b9140421b0166004a006c11b411f83a0⟩,
⟨575,0x69b849410007883841820a8050021c0c2020,68,0x2e8a66b091187250b2c5a44678812f1a3465e4ca598e307dc35e8273918f1f080278148809f146c203021002e911e403547768c651aae063c0c182aa305c6020bfd8d0208da08fcb7819b914043c7478299990ede33984e78c381eae5b8c01b017b11442f3803a086c001a6638cc883a027702cecae6004a333c6668cca02cc⟩,
⟨575,0x34dc24a08003c41c20c1054028010e020,47,0x35423688f210341734174818306c460b8cda8f6a1f2c3e5c51d89e51d6208fcccf0074114405ecccd086c33280b30ac515692dc63d5c9dc0080001a3c14ccc998e33221dbc95403a019cc00d84e78c36187030e40250bce⟩,
⟨716,0x1bd6cd2668849410007c83c01c20c906082c41500900438184052020,55,0x55a894f9978320865b0b0c093c28805a60bf208ed1f88242458f0c050a5662b83560df7157012385fd8f621ec03770ccd0f5d1afe66c046188d1182013b04668f37336866d478e8f0525524aa04e78c3600d411b4cc6010e0c1617389dc0bce33725bc00bd800d⟩,
⟨49,0x19d0cd209282000f907803841920c105882a01400900438184052020,45,0xc51aae1b78b92945e2e8a466ca3d19c22c5838940798d9c1a340134ccf009133340a740188dff1af42b4418e8053302a6020bfd82cc11be3c7478289cf186c01a8006846d3318182c2e7198d27702f38cdc96f0⟩,
⟨716,0x37adac8d4de6882000f907083241820b804e824010e08003c01c40d206403080e0060028,33,0x169c28803f1069b0f2312e0625c011009132f03468cb611912c5e3b884218f1d25524aa0673006a0b9c4ee000696f01ed613b0236998c33606688cda999e⟩,
⟨2562,0x3645ac7ce804602000f9074039c1c20c905e02e01620a004e8260120087030810406e020,28,0x24704870c6298e623364d20a1c1625338418e8712935c0b1c36700ec011917f42b4418e806a001a11b4cc6060b0b9c6634b7819a7⟩,
⟨2562,0x3645ac7ce804001f20e807383841920bc05c02c4140098048021c0e206c030810406e020,24,0x6fc108c386809f12f4610cbfc189630086018c028a02182012604e7860b00f01738040000d09d811b4cc6198d⟩,
⟨716,0xdeb69bb3a024a08003841820a8050021c0c2020,58,0xbfc004d300a47f408c99210b1c2804cb70a26321457fc8b216122bde20d050111972f503b9c77882cc0930304027617da1e6e66b0cda8f1d139e30d861c0c3900d40034236998c0c161738cc699b92de06678ccd086e006216643b78f05179c4ee011f804a006c0e80cc71991⟩,
⟨2562,0xd6469bb3a014008c04001c20dc06c034017c0a8050026012008002080dc06002c014008001e005,17,0xd570826516c41112640e1a0760236998c333421b82c701190c161738cc6842e⟩,
⟨49,0x69bb3a024a08003841820a8050021c0c2020,64,0x142c6428b031625282c4d28a3d121c243e488cca598e31f0820d0501119001e63468048009107dc0a741f78dff1af405d808c8bfa009a6114c0a98082ff60b30ccf199a10dc00c4b7819b90b323c74782998e33221dbc01b09cf186c30e061c804a047e662c035000d08da66301d0060b0b9c66349dc0bce⟩,
⟨716,0x1baacd266884ce0f20780260120078034818009004101800a4040005,21,0x182b030661c42c00c77023237706e18bfb0c3a3d74ccd19b0333c2344cdf92a80c161738cd60f37⟩,
⟨2562,0x6d3b645a9bcd1067031810007c83a01ca0e106482f81780b805b82c414009f04c02581200870388180082020,23,0x4da4b05145e232c5d14911849809d048e068d0e7132de4644b1792a8139e11b4cc6060b0b9c6690b78199e⟩,
⟨2562,0x1baad4de74049411808003841920c1058828012008703c01c40c0020,52,0x2ff461cc0268c771cca36f89af8e131ce265ac6e695ff22c84d70bd40a020b1c076008c8bfa15a23c7478289cf187030e4035000d08da663030585ce331a4ee051d99a42de06398c6295ef0a4c66b06730f96255057b87588c36179c66c0cd1199e⟩,
⟨716,0x1baace8669049410007803841920c105882a014009004381e00c0020,38,0x14e809109d034680798e99009a5fe0c08180530062808ca58f84333c666843702cc2de01498cd20f961e6e66b05e70f05255033984e7806a0b9c4ee0006846d33186634af70eb1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨49,0x34dd9d012504001c20c1054028010e020,63,0x5178ba2905027e23e5ccdf121f24463e10c9018e631d8652cca700f31d0834683560091011e0fb814c0d571cc60134ccf0e0a333421380ec0bfa0902079cc0a98082ff666d416615ee14763ac4018806a08da1738cc6198d277002000068f1d1e0a6638cc8876f074000d84e78c38187201285e7023f⟩,
⟨716,0x34dd9d10a004a010004101b80c0052027010006402e005,2,0x20c870d⟩,
⟨716,0xdd5ec8b4dd9d112504001f20e1064830417c0b804381840600290138080032008,44,0x1d804cbc8c996b50c7457989a516112c14288c5130a3605986428cb6196b2c4a6708a258e251b3816386ff8df70c500abc097012f021c003478e8f0511442f38ccf199a33285bc0cd39808305c6114cda881f⟩,
⟨1049,0xdebe9bb3a397607082400d2065030810406e0300148080010005,14,0x14e80931b0c02c038688ec01aa2288bfd984508da0ba40bd982e⟩,
⟨2562,0x69bb3a39760a0044012007803901a40cc06403081200820300138080010005,3,0x30405ed081a⟩,
⟨716,0x3645ac8d37674449410007803841920c105f02e012008703080c0052020,44,0x23fa2804c90990a32dc5810aff9612232e28d879f841911863bc4501004d0b9a0b3078e92a819cc01d0b7808d50ede3da8bfd98450306063cc1719b5337e5f68ccf199a33283c14cc71991277000344510bce⟩,
⟨49,0x1a6e12504001c20c1054028010e020,48,0x2ebc1c5cba280a81cca3a6874c8e97009a11b4ca585cd1f0804b0af70a3b1d620b30c0a97fb336a66fcbed16f03372667846f88d500e866684361994006208fc61c8c36139e012801b13b8001a2f3878e8f05331c66443b783a0⟩,
⟨54,0x1a6ecd109282000e106403041780a00438184062020,61,0x91e16ce10485948b3107ee3f303339153048a07381d8862e1ed466780f400101e3a667ccd20f97303662e805b02af021c01a83058ec91bf437fc5fd09cf133460041c09889097a020025d989031082114268846d331805505e71808336a3e58a8d92a8074000342e713b80ede23940188f05⟩,
⟨54,0x1a6ecd109282000e106082f01400870308150062020,57,0xd98166026547158fc52afa552cac9146c1e466448adf95be29f24088b719052006c2cecc458381310a6220c4488451e6a12ec26884bd1330273c0400f1d1e0a2394a8a98b3016c11b4cc60e0a02a800342e70df71bfe2fe89dc0bce301066d47cb151b00621dbc95403a0⟩,
⟨74,0xdd5ec8b58fa6c08003c41c20dc06d036019a0c1058028013a08c04001e00d206102b013009004101c00c0058028010005c01e006,15,0x1c34476824508441b98c0087253112167442297121eae3c74c2299b5⟩,
⟨575,0x1a6ccbb09982e014009b044010007803901c40d2061028012008203801b80c00580280100044010005,13,0xefb0fea210c4f409550e3a108c49708ed00601c3455d009f⟩,
⟨74,0xd37674049410007083201820b0050021c0c2020,73,0x1154143e63ecc82991132246440a3614530096454c8b001ce047e3cd40250e2501e618b87b50d1a333c32580f400101e3a3c144729515333e66907cb983b308a626405b0e0a0b1c0abc0870ec902a805d8c0a8dff013e0fb80488090053a00d827c031d0c165fec03505ce1af42fe89dc0bce301066d47cb151b00621dbc954046d331866341d0000d⟩,
⟨75,0x358f9a212504001c20c906082f01600a9050024010e0780308150060020,53,0x41311da66686798b1e009a5b786d0871d207864885bd98fe31fa51b08ba0e2529e466c031717da1f2a3c747829515334e66907cb98450c1602d87050dff013e0244048029d2ff601a82e70d7a17f44ee05e71808336a3e58a8d92a808da66300069052⟩,
⟨74,0x69bb3a024a08003841820b0050021c0c2020,46,0xa06947a28d8487cca5991231c66374a7c80f32db83470025804a1e3a3c14a8a8e0a02ec60541f70091053a00d827c031d0c165fec03505ce1af42fe89dc0bce301066d47cb151b00621dbc954000d08da6630cc683a0⟩,
⟨716,0x6b233a011c08804001c20d806403041620a004b01c40c204c024010406002c014004401e005,18,0x932145b19e8355c36f04130190209c07999981a3432580f413b8333e66342170c39⟩,
⟨575,0x1a6cce809982e014009b04401820b1054828013a09604382000f007203881a40c205002401040700300160080022008,21,0x18eb32121c7051186de2bc245800640a3a104e08fc438999811ca5454cc6198d085c027c0068c39⟩,
⟨945,0xd63e90b3a024a08003841820b1054828012008703c0184060020,75,0x438047414012e94076036f147a243e488c38e194c2a9c6398c8518ec324203cc81e19be1a340134ccd023f1c4a18b87b517da1e3a3c14c1d984531323b2427c01761bfe0fb82170c3929d253ac82902cc1e6a540c0480091053a027c6bd01540b1c0abc087006a0c1617387050bfa27706020236998c331a6054bfd99b51f2c4aa0cd20f972a3623945e7000d⟩,
⟨54,0x34dd9d012504001c20c1050021c0c2020,62,0x3fb8a3a22c00b802100422104e08fcccc199a333c0ec482902cc1e6a540c02500900122027c14e80361bfe35e80bb04f8063a05507648f1d1e0a666447299a41f2e5fecc0a983b308a62647050bfa0b1c0abc087006a001a11b4cc6060b0b9c66349dc0bce301066d47cb151b00621dbc95403a0⟩,
⟨74,0x6df3645b21d63ea6b34411c08003c41900c105f02a414c0a004381640ac0410188080032011,15,0x50bc356146c014445686ce0b3b0c3c132464c199a2a2a043800689cf⟩,
⟨575,0x37afb7cd90e6884941c107903c417c0b805802a414c0a004f825810e07201b8078032011,6,0x548b3b0d58456886e000d⟩,
⟨74,0x1b21d63e68849410007083201820be054829814009f04381e00b2037018808003c011,38,0x68d00c02b3e1ab07e291772caa50bcb39146c047e01287b517da1f2a3c74782951533483e5cc0a80b60b1c0abc087006a001a182c2e713b8301066d47cb09cf1e6a13445e7151b⟩,
⟨716,0x1b210e083e01e20e805f02e81700b705802a412c08703c00f0070014,8,0x22a814bcc7d936022b46448c881160⟩,
⟨736,0x3643a6c12504001f00e806082dc1520a004f825810e07801c00c4028011,17,0x125e20d263e4ac19177285e51b01660b3b09925454a2989cf13303cd42688bce⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨74,0x36439a212504001c20c105b82a414009f04381e00b2037018808003c011,29,0x14c322f60128bed199e33340b8079a84d1139e3c747828f971c141638157810e00d4003430585ce27702f38c0419b51f2c546c8b01453⟩,
⟨575,0x6c8758f9a212504001e20e106c03041600a9050027c10e07803000c0040011,38,0x74d194d1b20518cc7e84980e2e45dca17967228d808fc7b517da1f2a3c7478295151f2e163815782c5301066d47cb151b0c162f38035010e0b9c4ee00068a3b22c0514caf70eb1⟩,
⟨736,0x3757ac6ce804001e20e106082e016e0b0053028013e090034818009204101b80c0040005,35,0x56989af99490e2c5178a300e991cda39b0b8900f3085c347004f895b19463c74bfd9815308a38285fd058e055e0438035046d3318182c2e7198d27706020cda9453⟩,
⟨575,0x33a024a08003c41c20c105802a414009004381e00c0020,35,0x45eca618c8719300b80ccd199e047e3c7478295151c14458002506de2bdc28ec75882c50c1601a808705ce001a11b4cc60bfa27702f38c0419b51f2c546ccc692a8⟩,
⟨489,0x19d012504001c20c105802a414009004381e00c0020,58,0x7db966c14f052f0720144022a83964a7901e932f063ec9b00c1d32226448c880fcc28d8454cb3919b71e6a08fc78e8f052a2a6114c5d0e0a0b1c16202c682af22c0514c02506de2bdc28ec75882c50c1601a808705ce001a11b4cc60bfa27702f38c0419b51f2c546ccc692a8⟩,
⟨575,0x6c8758f9a212504001f00f007083601900c105882b81580a004f821c0f006001800a0040011,51,0x63aca13071c1f5c10b85b884021276209c4848c1d0e1c3f3073086ac01522cec4389998192c33687b517da1e0a667ccd20f97317416381628a3b0b001634a2995ee187066dc79a85881d620abc087006a001a6020cda8f960c1617389dc0bce⟩,
⟨575,0x36439a212504001f00f007083201820b105702b014009f04381e00c005901800a0040011,53,0xb701f982d582118e610a42209c3560f5a1b623b6c048008f0130027ccd80cc9198e0a6c30f0ca319aa666064c199a333c08fc78299b11f345fecc5d0e0a0b0628eca2995ee1f9466dc79a85881d620abc087006a001a6020cda8f960c1617389dc0bce⟩,
⟨736,0x6c874d99a212504001f00f007083601820b105702b014009f04381e00e406001800a0040011,43,0x5098c758fae0e382dc421704230806209c4848c1d0e1c3f3073086ac01522cec4389998317416381628a3b0b001634a2995ee187066dc79a85881d620abc087006a001a6020cda8f960c1617389dc0bce⟩,
⟨945,0x6b1f34424a08003841820b1054828013e09004381e00c0020,55,0x48749a4849807dc4790275029831fc63986ab8e571cc60134ccd02e01ed45f6878e8f052a2a66907cb97fb1c144580cdb8f350b100abc829023f29d653a4a81804a2bdc28ec75882c50c1601a808705ce001a11b4cc60bfa27702f38c0419b51f2c546c47292a8⟩,
⟨54,0x1a6ece809282000e1060828010e020,47,0x621cc38884418ee3c007768dc305c06668ccf03b119cc08fca7594e92a0607a402506de2bdc28ec1628eb1006c382805b060b021c01a82368bfa0b9c6630cc693b8001a2f3878288e5301066d47cb151b00621dbc95403a0⟩,
⟨74,0xdd5ebdb4dd9d1cbb892842a1c008003c41da0d606a03041700a004c01840b003a01b80c4040005,30,0xa27157d28d83f14a17853a0d5636881cf01380ade1618c0a999e333466504e7899809f804380348076007e26245e71808336a1734cc71991⟩,
⟨74,0xd3709282000f1070830414008703080c4040010,67,0x5598aac0ee2143c3ba48b00523146c0128226058e306813f01b0188531106224b7396e91c1456f8422917b2dc63d5c0400f1d1e0a2394cd3898913300438a7917e131fc6414c7c996131f645d064b01540b9a11b4cc7199127702f38c0419b51f2c0034ccf99a41f2e6650a8a89cf33603e5001b076f2a364aa01d00031⟩,
⟨489,0x6f5f4dd9d107c02d80f006901f00ec070014,8,0xfea206c77d8ed50160278051b183b⟩,
⟨575,0x3757b22d3767472ee1c00db04001820b805b829814009803701840b004101b00c4040014,23,0x2da83810f780db83f304cd94530cae30f050f058e09f86020c5d19b5139e269c4c4899a33181734cc71991⟩,
⟨74,0x69b8494100070830414008703080c4040010,55,0x3f308a98b29164418b86fd023f157445800f4898c13723cd4025190531f253c88ba0c9602a804382e6846d2770003478e8f05331c6644a8a999f33483e5cc0418ba336a3e5895403a033605f847ca076f2a3600c4ccf199a332800d84e789a7131226685e70ec9⟩,
⟨575,0x1bd7d916b1c16c08003081600a8050024811007c03b01c00dc040008,10,0x3af89d413ac36704e8032130766154c4189e0⟩,
⟨736,0x19d10d403a01740b805802a410e015,3,0x15288aa1021⟩,
⟨575,0x6f5f645a6d07083301900b604001840a805002200f807603801b8080018008,12,0x13a60f2c6f98df7047e3258ccf99a430c46678ccd09e0⟩,
⟨575,0x1bd7d3767442000f1070830416c0b0054828010e08003c01a40c203e01d80e0040011,47,0x5598aa790372b245b9cadf917b2dc6414811f84e728d83468cb099133244645cacf98fe31f663f0c7e98fa31f20b80a1781120222024c037011303d228d89dc000d1e3a6638cc8951533483e5cccd19942fc23e50a8d8b3b⟩,
⟨945,0x6c874dd9d10d404001f00f107403041740b705802a414008703c00f0070014,10,0x166146c2b18553c82694bf204245dca8a9160⟩,
⟨1437,0x3643a6ece884001e20e807083201820b705802a414008703c018407c03c01d80e0028011,29,0x9d3079637cc6fb817f0fd802980f700911a34567c1d8800d30aa6188cda8f96333466c0bf08f941676138064b199f33483e5ca8d9994⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨1437,0x69b849410007083201820a00438184062020,64,0x2b6a355cabe841a1f8a514caac0b3428d83f30cb0991322a663ecc7e0292285e0b8004981130b3a13800aa0339192c4ee0040000d1e3a6638cc89515333e66907cb97fb301062ccc5d199a332866c07ca0998167608fc79a84d1099001284cd0989134e2f384e78036336a3e58a8d92a8074000c43b78f05⟩,
⟨74,0x34dc24a08003841820a00438184062020,58,0xaab91e1285e5598a560596206e02b0b738e0a017c45ecc91991b2b3e63e8c7c902229865b8c8ba10520b3a458011f8f3516761344264004a2770003478e8f05331c6644a8a9808302a66d47cb12a807406668cca19b02fc23e5001b076f2a3600c44e789a7131226684cc0bce⟩,
⟨575,0x6c8734997708003e01e20e806082f816e0b0054828012c08704001e00b603e01e00ec070014,6,0xa3602cc16442ceca8a8f96⟩,
⟨716,0x37afb7cd90e6932ee1c107882f81700b705802a414009f04381a40b603c01c00dc040019,17,0xee901283b881d311760d5663ec86e19121e3a6054cd817e122c0043800690ec⟩,
⟨575,0x6c874dd9d1cbb84001f00f106082dc1520a004c021c100078034812407c03c01c00dc062020,33,0x3a607c61aac47c942f28d80b3011f8d9c21d8514c30f035b026605440400f1d2a2a3e5cc041815336a3e587ca199e333466504e7810e0b9a6638cc8800d⟩,
⟨575,0x3643a6ece8e5dc2000f1070830416e0a9050021c100078034818007c03c01c00dc062020,37,0x114328a6518073f81722dd63828c73994e1cae63e4a6196e322e8414864b023f2770003478e99912a2a667ccd20f97301066d47cb19b02fc23e50a8d999e333466504e79160⟩,
⟨575,0x34dd97712504001c20c1050021c062020,56,0x20d24978ac1142f28d8514c2c3058e0ab8206c77d8ed531f202c0a7911741318269464b0f3519c808fc08705cd27700034782998e33225454ccf99a41f2e60eccda8f9625500e80cca19b02fc23e5001b076f2a3600c44e789a7131226684cc0bce147657b8758804a⟩,
⟨1437,0x1bab11803c41d00e507083201820bf05b8290100076037010407c03b,9,0xb71166a3f147e614972bfa30f0c5d19b5⟩,
⟨945,0x69b849410007083201820a004380c4040014,72,0x16e22cd47e6159824d63f14ac1167228d8167421702920122137868d191329583be477d959f31fc63f0c7c8ee21daa0ec40580f1d1e0a5454bfd98ba336a3e58ccd19b02fc23e504e789a7131226684cc0a3b22c057b8758804a1676132079a84d108da08fc5e712a806723258ccf99a41f2e546c018876f332800d89dc0080001a6638cc883a0⟩,
⟨945,0x34dc24a08003841900c1050021c062020,70,0x74195bf1d2e4578b918d571c1410684cd82922b18514c55c84de28d83468cb09913329a567cc7f18fb31f863f4c7d142f05c00438049811307620ce464b13b80100003478e8f05331c6644a8a999f33483e5cbfd99b51f2c6668cca17e11f28273c51d91602bdc3ac40250b3b099000d879a84d108da08fc5e7076f2a3600c495403a0⟩,
⟨74,0x1a6e12504001c20c1050021c062020,66,0x2cb0e6b018048dc7e295792ef840dc05616eb2dce382868d18c232f8648cc8d95be1cae567cc7d18f92044530cb71917420a40ec479a8b3b09a21320236823f22c057b8758804a1312273c9dc000d179c3c74782998e33225454cd20f9730106054cda8f9625500e80cd817e11f281dbca8d8031333c6668cca0036⟩,
⟨575,0x3643a6ece8e5dc49410007883841820b605802a410e020,60,0x206e59a4ad9942f1f8a1aac29d012500ec368801f8ec32dce5ba4705117b32c26488cbc191731fc63ecc7e98fa31f25b8c8ba1052192c04e00aa0eb1146c57b878e8f052a2a669cccf99a41f2e6020cda8f9633605f847ca076f2a366678ccd1994021c003430585cd331c66449dc0bce⟩,
⟨945,0x6eaf6f9b21d4e69b449410007883841820b705802a414008703080c0040019,34,0xabe87252ab02dec50f058e09f83828adf117b32c863ec8f614c32dc653c88ba1052192c2ae80aa0ec91e3a3c14a8a9808336a66c0bf0810e001a182c5e71160⟩,
⟨716,0x1bd7dbe6c873499770e083c417c0b805b82c01520a004f821c0d205b02080dc040019,8,0xd781aac16610dc2fc2182c8b010ec⟩,
⟨716,0x1bd7dbe6c8b643a6ece8e5dc494100078830416e0b00548280130087034812406e020,30,0x92f106931f256088bb9655285e51b01660d9c21d8514c30f035b026605440400f1d2a2a6020ccf199a33280438006860b0b9a6638cc88bce⟩,
⟨716,0x69bb2ee24a08003c41c20c1058028010e020,54,0x9ab94530b1c518073f817209f85bac70518e7329c395cc7c94c32dc645d08290c96059828ec75883b122c008fc78e8f052a2a667ccd20f97301066d47cb12a8074066c0bf08f940ede546c018999e3334665001b004a021c003430585cd331c66449dc0bce⟩,
⟨1437,0x6f5f645ac706602000e806102c01580a004d01c0080032005,12,0x79033b86ce007600d21d7c107003f30106188c418d29⟩,
⟨1437,0xd3765dc494100070830417e0b6058028010e020,70,0xb4d957a208e462031d0e0a0b3a349068d1427285452a8aa79428288024f035588ec0d7824245ac071b0e4a2dec78e99a72fc26678ccd060b20a46388cbc18fa22e832586720f05333e66907cb99942a2a66c07ca0138301000342e6998e33224ee03868c101d6257b879a82cc308a66d47cb151b00621dbc95403a0179c28d801b004a⟩,
⟨1437,0x69bb2ee24a08003841820b6058028010e020,41,0x16712261aac7e288f9285e59c8a36059d0e1a30407588a362bdc00345e7198e33226114cda8f9600943cd495403a029e4325867202cc1e0a667ccd20f9733285454bf08f94006c1dbca8d8031⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨2280,0x1babd3767472ee26611208841f00c105f82dc1600a903c01c40d206102080e0060020,35,0x255476a8d241df634685b5142a12761aac38108ec0d782c7836e14aa122c3f3038d872528a65560afe8b7b331c6644cd20f97308a6264c5d19b533346650cc60c10⟩,
⟨2280,0xdd5e9bb3a397711208843801b608003841820b705802a414c0a003c01c40d206102080c0040005,21,0x6907520abc355858e285e2878a3608e815743b24a8a951b301066d4087060b0b9a6638cc893b8⟩,
⟨2562,0x1babd90e6eb2ee24a0fe07e83c010007083241820bf05b82a41400870388180060020,32,0x2c9c5decb360e9d288045704a30e0a183a05c87e619b728a657d4afe8c3c16f6003478e8f052a366020c2299b50c161734cc713b8179c458051d8eb1⟩,
⟨716,0x34dd97712504001c20c1058028010e020,56,0x77e01c803488f71f8a0af060f99b72ce451b05010a3b1d6223a08b0059d329a65e0cb8990531f663f4c7d18f929e445d064b0f3519c80b30305810e0b9a4ee00068bce1e0a6638cc89515336a3e5895403a0333e66907cb999433605f847ca00360ede546c018804a⟩,
⟨1437,0xd3767472ec24a08003c41c20c806082d81600a9048021c060020,47,0x3424ad3171e2b6645c03929435285e23dc2cb17120120023c1f70d1a053a1cec2700154067232589dc0080001a3c74782998e33225454ccf99a41f2e5fecc0419b51f2c546c3b792a8333466502368eb12bdc291851b0bce⟩,
⟨1437,0x69bb3a397612504001e20e106082d81600a9048021c060020,40,0x206e5ed0ad9872511ee03a879196e72b7c45eccb09922322e63f8c7d98fd31f463e4b71917420a416740068f1d1e0a5454cda8f96255066c0bf08f940ede546c2368eb12bdc291851b0bce⟩,
⟨1437,0x34dc24a08003841820b6058028010e020,53,0xed51df625543fa8423084023b048489e80e362deca3616720e1a3f1404f94f2182003442760c961e6a33902ce8a461d6228d8af7000d179c3c14a8a999f33483e5cbfd983b308a6264cda8f9625506650bf08f94006c1dbca8d8031009411b416603a0⟩,
⟨2280,0x3757a6ece884001e20e806803341820bf05b82c013a06102080e0060020,6,0xa16954f0e4a5630afa8b7b⟩,
⟨945,0x1a6e12504001e20e106082c01400870308124070020,48,0x554355c59d95af22b46454a3608e8285e1658b89008f1a340a7439d84e006724ee0040000d179c3c74782998e33225454bfd99b533345f8423682cc22c00ec42ce804a1f28665001b199f33483e5c7cb151b0ede00c495403a0⟩,
⟨2280,0xdd588841e20ed06082fc16e06102080e0060020,4,0x2afa1c94aab8b7b⟩,
⟨945,0xd3709282000f107083041600a00438184070020,46,0xbab959629da2858ac115e328d823a0b7495bf2b7c45eccb5196431f447b0a6196e329e445d08290c9607622f3878e8f052a2a3e5895403a0333e66907cb999433605f847ca00360ede546c025116000622ae8764859d⟩,
⟨75,0xd3709282000e106082fc1600a00438184070020,48,0x962f9036e00c811d82c7848b071b2aae514c61e0b7b277000345e719912ff66020c2299b51f2c6678ccd004a08da0b302ce8ec91e6a63e88ba0c9619c80ec4782999f33483e5ccca151533603e5001b076f2a364aa01d00031⟩,
⟨75,0x69b849410007083041600a00438184070020,54,0xaca8d570dd8031493586dc21d856081148b5b143c51b0025842e31f247b004f94f222e841482760c961e6a33901d8800d179c3c14cc89515333e66907cb97fb336a3e58954199a332866c0bf08f94006c1dbca8d804a08da0b301d0116000622ae8764859d⟩,
⟨945,0x34dd9d108003c81e20e807083341820bf05b82c01520a6,6,0xa5f954f2b3e5630afa9515⟩,
⟨2562,0x36f9ac8d3767472ec11008003c41d00e106082dc1600a9050024010e06102480c0040018,28,0x554355c59d95af22b46454a3603b1285e16580478d1a053a1cec270033927700200006998e33224aa0a8a999a33285f842369160⟩,
⟨2590,0xd37674444221d08003c81e20e807083241820bf05b82c0152087,13,0x1566206e555c1d890522dc6646cc9199642dce45eca619160⟩,
⟨2562,0x1b7cd6469bb3a397608804001e20e8070830416e0b0054828012008703080c0040018,33,0x17572b2c566050b15822bc651b050f16e92b7e45eccb5196431f463e48f614c32dc653c88ba1052192c280895415152a36667ccca19b02fc2458055d0ec9⟩,
⟨2744,0x6eaf591a6ece887383520f207083241820bf05b82a412008704001c40c203e0180080030011,39,0x3ca033e8d4f0aa03b102c711f304a85b788ca88ec1aae1c08064091608341b707e6155728a657f40081991303662e8ccd199422c017389dc105231f263e8217009f09d85feccda800d⟩,
⟨75,0x34dc24a08003841820b0050021c0c2020,49,0xc20b2c3f14a17967228d82ae0c9a14c329e445d064b0f3519c8280857f060b1600012c9dc000d179c3c74782998e33225454ccf99a41f2e5fecc0a99b51f2c4aa0cca19b02fc23e5001b076f2a36012823682cc074045802ce8031⟩,
⟨945,0xda76b234dd9d1cbb04402000f207883a01c20c105f82dc1600a9048021c060020,17,0xa1e192c63e8c7c873b22d03468aa783b12b1857d49541515333e6668cca1160⟩,
⟨2562,0x1bab12504001e20e1066830417c0bc05b82c01520a004380dc060020,12,0x32c456ccc89871628d8454c5e70f1d1e0a5454c2299b5⟩,
⟨2562,0x1bab12504001e40f107083341820be05b82c01520a004380dc060020,6,0xacf91772caa280878e8f05⟩,
⟨945,0x34dc24a08003c41c20c1058028010e020,43,0x566038b95bf2b0459c8cb2146c29865b8ca790c960e76346850103b1179c3c747829515333e66907cb97fb336a3e5895403a033346650cd817e11f2800d83b7951b00940b308b0059d006228ec758804b⟩,
⟨2562,0x3591a9bcdd088428011007e82c015a0a404f026010007102080dc06002f0100060022005,8,0x9d0027c68d041028541b702cd05ce⟩,
⟨2590,0xd646a6f2ec23008c04402000f207403841920a0048022010e06001c00c0040019,7,0x395c705004d015801a8006846d⟩,
⟨2562,0xd90e9bb3a222107c03c01820bf05b82c015209803c010406e0300100060022005,24,0x11d8280858f0c1d295424583870fcc336e555ca2995fd16f66644cd20f972ff66114cda8f96333466505230f35⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨75,0x1a6e12504001c20c1058028010e020,52,0x1d6244c47b8fc5336e59c85ad946c14042878c7d14c329e445d08290c961e6a33901d88a4614763ac402591600b3a11b416613b8001a2f3878e8f052a2a667ccd20f972ff66020cda8f9625500e80ccd199433605f847ca00360ede546c018804a⟩,
⟨716,0x6f5f4859d106082c40e20690328184082030014004401e005,7,0x209821180ea12aa3b9cc4c84ec⟩,
⟨945,0x6c8b58f9ba12504702000fd07a03b01c20c906082f81760a705002381100870308078030011,22,0x8fe8ec12dd64998c90115031d865e4cbb997c2d361b7005405ce277000345e70f1d1e0a66388771165⟩,
⟨1437,0x3591a9bcbb04602200f407603941920b8054824010e05001c00c0040019,9,0xd1a23060244705029d015801a8006846d⟩,
⟨945,0x34dd97612504001c20c105b028010e020,66,0xc7f197c23c85a6c1d880a80b3a3c8cbdc14ac12e03b8876a82cc085c3f1404f80c301a213b023693b8001a3c74ccc998e33222394a8a97fb30106054c4c99b51f2c66c07ca199e3334012861c8b3b29fe414864b0ce41e0a667ccd20f973328291851b003618203ac4af70bce1e6a540c025876f2a3600c495403a0⟩,
⟨1437,0x1b22d6388c02000fd07a03c81e00e807203841920c606082f81780bb05902b014009d04a0240110087,8,0x206a5574b75969b25225100cac997c⟩,
⟨2562,0x6f5f4dd9d105b01c40d8041018008003a005,8,0x11ee1c6c0b386bc308a57b85230a36⟩,
⟨2744,0x69b849410007e83841820b6052828010e020,67,0x37e82a808f70db805c82c3008d27e01a481f71320243863982ce944027703c74c04181b2fc230e061c94e929fe414851b0eb12bdc6630a5914bc2692465c7c9199e33343258672199f33483e5ccca06ab14043b9c77114ac33603e507828f352a06012c0250036336a3e58a8d80310ede4aa01d00bce001a0ec4cc71991⟩,
⟨2744,0x34dc24a08003841820b6052828010e020,43,0x36fc6ce0b4616a838687e299b715703b88a560f97316666c07ca199e333466500250a4618202f3879a9503009604e02e683b1331c66449dc1808336a3e58a8d80310ede4aa01d0000d1d6257b851b0036⟩,
⟨2814,0x50026c0b603b01c408203e01b80c004c020,5,0x9e80fea1c6caf70a46⟩,
⟨2814,0x6c874dd9d1cd189281e00e106082d81520a704381e0060020,45,0x192023f063a4b5916dc24ce346836e01ba0e1c1bc447b8b5415fc3bec77a8f9222c2459483590ee103e00345e70f1d332260ecc2299b51f2c66c07ca199e33343cd48290c9619c83c14ccf99a41f2e546ccca0a36⟩,
⟨2816,0x11084001fa0e406e03301820bc05882a414009d,11,0x4d4090e169b24945574a8194e931846388cab1978⟩,
⟨2868,0x6c8b58f9bacbb88742300fd07083641920bb04c021c06e020,5,0x115002e45bac705000d⟩,
⟨3034,0x1a908003f41e80f207403841b00c905e02ec1620a004e8240110087,13,0x16dc207848e0b2c921f2cd85010a2018fe31846388cbc18fa⟩,
⟨3313,0x1bd7d916a6f3759770d484001fa0f207403841920bc05d82c41520a60500260120087030810406e020,21,0xd1a1b4205a409286ab17b4457059a19a733486054ccf105202701734cc71808001a63e4c9118fd⟩,
⟨945,0x1a6e12504001c20c105b028010e020,55,0x1aac8a20a020db8244c37888f70e2e3f14cdb8cf131ce63e48f20afe157066301d88a461d6228d8af713b8001a3c74cc719912a2a66d47cb199a2fc23e500250c3818722f38a7f8f3525500e808290c9619c8540c0258f05333e66907cb951b0ede665001b0031⟩,
⟨2562,0x1bd7d646a6f37410007e83841920c105b821c0e206002681100820300178090040011,16,0x1cc85b786ab86dc0826104005405ce013e02c427413b8001a6638bfd9815⟩,
⟨2744,0x6c8449410007e83e01e80f006e02f81780bb05901e006e0300100074022005,12,0x32f859b09f2165b0d241c3805b86bc179c6054cda8f96⟩,
⟨2814,0x1b22d6383f41e80e8073838419a0c905f02f01760b805b82b01520a004e8250120087,9,0x11482e8a5bac8c61291228c4580af096dc⟩,
⟨2744,0x69bb2ec24a0d404001c20c1050021c06e020,82,0x2560fcc0b00355c87182af32143990876006a143c02cc2cb011315fc2ae0b8c96dc1a342808cdb8ec911ee291855d13b8331c6644bfd98082fc23dbc61c0c3929d23cd459d95e129fe3e48ccf199a29784d243f891e420a43258cca151522c0316441300ea1dce3b884238ce42a06667ccd20f9707623c74cd80f941e0a2f3823699b51f2c546c3b792a807400128006804b333223940188036⟩,
⟨2744,0x34dd97612506a02000e1060828010e020,35,0x27c16604ec1d6228ec55c0ee2108e00345e70f1d33322394ccf99a41f2e5feccda8f9633603e500250ce41e0a00d879a950300961dbca8d803125500ec423683a0⟩,
⟨2562,0x1bd7d6469bb3a397608003f41c20c906082dc16209004381c40c004d02080c0050020,15,0x280803b0072104c0a740dd009109d00034ccc99912ff66668cca046d⟩,
⟨2562,0x69bb2ec24a08003f41c20c1050021c06e020,57,0x15da2dd63a7072b96dc1a34280805413b8001a6638cc888e5302a667861c0c391e6a5784a7f846d31f26534c7e8a1e1d922ae81d89052192c3390a81804b333e29185e718fe15700128bf08f943334665001b18082ff666d47cb12a833483e5ca8d80310ede0e8078e8f05⟩,
⟨2562,0x34dd97612504001c20c1050021c06e020,23,0x3ac48988f716a83f14cdb8a02148c00345e719b51f2c00d80250f352a06012c3b7951b00624aa023683a0⟩,
⟨2590,0xfe04001fe0fd07603941780bb,2,0xb36965b⟩,
⟨716,0x1a6ecbb09282000e1060828010e020,70,0x8fc16b22db8346869b0fc5143c3c8cbab89701e063b8876a82cc013e13b060810ef21e03ac45118a3114762808c91197832ca6414c7e98fa31f22ae0236800d1e3a666447295152ff66264cda8f96333466c07ca004a187030e45e70f3525500e808290c9619c8540c782999f33483e5ca8d876f33284580af083b129fe012c01b0031⟩,
⟨2562,0x6c8734997712504001fa0f807a03c01c20bc05d82dc15c0ac03c013406e0300100074028005,14,0xcbe166c27ba596c34903ac0e1c0e6c04b86bc179c6054cda8f96⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨1437,0x1a9bcd265dc49410007e83d01e40e407083301920c105d82dc1620a9050025012008703c00dc060020,30,0x925121c318a63982ce94400d56280868d0f1d1e0a4aa0cd20f972a0630e061c8bce29d253ac82915e1021c17349dc000d232e3e48ccf151b⟩,
⟨1437,0xce8e6932ee24a0d404001fa0e106082ec16e0b1054828012008703c00dc060020,53,0x13dd32f81a48b36039b2cb6025038706bc0d562bf8b8c859d1dd24d24a5e0ee21f2447904238f1d11ca5454c0a99b51f2c4aa0cd817e11f286678ccd0c38187253a4a759052192c3390a818f05333e66907cb951b33284580087000d0c1617349dc0bce⟩,
⟨1437,0x674737597712504001fa0e106082ec16e0b1054828012008703c00dc060020,42,0x5010d1a0d565b705ed115c1cae2cd0c7f18f90b3a3c74c0419b51f2c4aa0bf08f94333c666861c0bce29d253ac8290c9619c8540c782999f33483e5ca8d999422c004382e6998e277000347648aba⟩,
⟨1437,0x1a6e12504001c20c1050021c06e020,33,0x3bf11ee01c803499b705783f1460f859d157466d47cb004a29fe00d879a950300961dbca8d803125500e801d8810e001a182c2e682cc331c66449dc0bce⟩,
⟨2562,0x1babd6469bb3a397708003f41d00e707203841980c606082dc1620a905302800e20650308104060005,24,0x2c2653307e60b00288024ec79406ab12aa20980b48d2403743468ccc998e33222394c0a9899336a6668cca0c38⟩,
⟨2562,0x34dc24a0d404001fa0e1060828010e020,68,0x6ba35e86be89551266209838d81670d781aac57f0a021dce465c9a494bc1dc43e488f208470100003478e999911ca5454c229899336a3e58cd80f94333c66680250c38187253a4a7f8f3525500e808290c9619c8540c0258f05333e66907cb951b0ede665001b1160076200c430585cd05986638cc893b8179c3ac451d859d⟩,
⟨2562,0x1a6e12504001fa0e1060828010e020,56,0xd560e945ed115c1bee382803484fc055e1638511990531f2280878e951530106054cda8f9625500e80bf08f94187030e48290c9619c8540c782999f33483e5ca8d876f33284580af083b129fe012c01b0031021c003430585cd05986638cc893b8179c3ac451d859d⟩,
⟨2744,0x375624a07e03840e206903280fc07403801b00c0028005,22,0x58b8b77315825547db09df1afa2d3c0850b461c343b9c7749899316666d46080eb114762d547e28bce⟩,
⟨49,0xd3709282000e1060828010e020,64,0x2d6a47e431d0e0a09f843bc878058e14466414c9198f92a1c40bc7710ab8336e28087588a3b0b3a182c08705cd059857848b003b120a4325859d8f3519c853fc61c950300960128ccf19b033343e50cca00363010667ccda99a4334e3e587cb951b2a2a00c495403a00ede4ee00068bce1e3a3c14cc71991⟩,
⟨54,0x4041c20c105401e40d206102080dc032005,9,0x199e33343c784370a94029418e0b4f169f⟩,
⟨74,0x69bb3a02660bf05f015008003f81f40e2069030810407c031,7,0x2dac7160e2a166a26284dc89b8⟩,
⟨75,0x1a6ece809282020e106082d815006901b80c4040005,31,0x5ec2ce086e33346678cd08f35009462e8c598fc51f9866d46730c45139000d87e7969e2d3e5a84b500eb12bdc043830585ce331a4ee04cd0bce⟩,
⟨75,0xd376740494101070830416c0a803480c4040005,13,0x199e1c9c666841a0a3a00965a78b4f85ff179c1738cc693b8⟩,
⟨716,0x6eab64397607c03c01c20d805002600d206102080c4050005,9,0x85c08da07a0ccd04d1333c3d1878f0f1d⟩,
⟨928,0xdd584041c20c103c818406e019,2,0x54a0638⟩,
⟨928,0xd90e7404cc24a08083841820a9050021c06e031,50,0x5b38e2c1c54210c59a80b01634325885e0b7011e811b448289a5137226e049404d11e6a0e800aa18ba316660207e28fcc336a0b3078e8fcf2bb25a84b50199f1e3e5a78782969f1d8a3ac4cc6010e001a182c2e7198d277026685e708e5⟩,
⟨945,0x1b2012503841b00c105802a410e061,10,0xf410bc333c4aa0cd093b8001a2f3878e8f05⟩,
⟨75,0x34dd9d012503841820b6050021c062020,35,0x13447960c1308da3da8852999e039c6668c040a3a336a0e8016603b111ca012c2ff800d179c3c74aec999f1e3e5a78782969f1d8a3ac4af7003133181738cc693b8⟩,
⟨54,0x8083841820a803481840820370180080032005,7,0x311401b07172d3c5a7cb5096a0⟩,
⟨54,0x1a6e08083841820b605401a40c20410180080032005,10,0x7270f97333c0528ccd0834147400d8b4f169f⟩,
⟨716,0x3755b2107c03c01c20d805002600d206102080a0032005,9,0xbfb10b807a0ccd0638333c3e5878f0f1d⟩,
⟨54,0x1a6ece809281c20c105b028010e020,48,0x85c027c9330d7a0b1c63a40f1011908da45e885286de039c1be8c0417fb0e2e1c947e619b505980ec447280360096182c2e7198c331a4ee00068f1d2bb230f85e716a12d40667c78f969e1e0a5a7c7638ec51d843ac4af70031⟩,
⟨75,0x19d107c03c00d2029,5,0x8d811aa6678ccd1994⟩,
⟨928,0x3757ac70808384182079030810406e031,10,0x52b8df11528261ccda8fc52d4029687e616a1⟩,
⟨54,0xd3709281c20c105b028010e020,41,0xb3516d626306b40d641e6a35101d0086c00962968c5d07171f8a3f30cda8f1e3342667864b199a146c3390cca00361d843b1475895ee1f9e576461d8bce2d425a80ccf8f1f2d3c3c14b4f8031⟩,
⟨928,0x6eab6420f807802a00d2031,5,0x199a138c66787a30f1e⟩,
⟨487,0x36439a213389282020e106082a014008703c80dc062020,33,0x1e7216221b864c199a16de66783198e0a14ae2a88c5d0a8215283f147e619b5074002000068f1d1e0a3f3caec969e2d3e5a84b50099a0bfe2f382e713b8⟩,
⟨487,0x19a213389282020e106082a014008703c80dc062020,20,0xa3027800b7017b132021b830e999a333c3db8cd081e71e0a0438006860b0b9c4ee04cc0bce⟩,
⟨928,0x34dc17e0be02a010007f03e81e00e2069024010407c031,9,0xefb16e2210c59a8b70133a26284dc8890⟩,
⟨487,0x69bb34424a07083041500a004380dc062020,39,0x19e077c864d18f42cd405809e013206668ccf0f6e33423cd41d018ba31663f147e619b519cc31144e401e713343c147e7969e2d3e5a84b500031021c003430585ce27702f3855d0036⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨928,0x1baa07c03c0150069,9,0xf4211c2235c465886e333466786228f1e⟩,
⟨1436,0xd9105e01820bc05b82800fa0790308104062019,4,0x1ef02fd44cd8638⟩,
⟨74,0x34dd9d012503841820a8050021c062020,54,0x6020ee01bee3bec59a81b5164626404370f481ac866687ad0d59333c5f787b719a121623cd42cc859c0cc601287628eb11476079c2ff899a001a3c747e795d9187a2f3801b05ce331a4ee07e616a11f8a5a80c0418a6316662e8cda83a02d3e5a780188f05⟩,
⟨487,0xbc04600fa079030810407e0360100078032005,13,0x17fd048a14901b004fc09fe3dc831c0010010004383058b55⟩,
⟨74,0x1a6ece809281c20c1054028010e020,40,0x319c63a882f909e20c816644e401e71d8e1b7875886fa14761c7438b804a16aa6298c2298081f8a3f30cda83a0001a3c147e795d9187c5a78b4f96a12d4000c401b060b0b9c66349dc0bce⟩,
⟨1279,0x69b04940e106483041600a9048823c10e037,9,0x1d31c14419085e13b8001a2f3878e8f05⟩,
⟨1433,0x6eab3a024a07f03e01e00e106082f81780b705802a414008703c80dc062020,25,0x4d108da3cdc27f8aaa31f226ac8f394c320a4326009b061d3334667878f000d179c3c74782998c0b9c66349dc1160⟩,
⟨1433,0x19d012504041c20c105b82a414008703c80dc062020,53,0x13570d24639c720064d31f22c8c59a858321d8479c308011903b0414842e0c98333466783198e0a14ae2a88c5d184530102a0854a0fc51f9866d42cc800d1e3a3c147e795d9187c30f4b4f169f2d425a8030588e522c026684cc05ff179c1738cc693b8⟩,
⟨1279,0x1baa12503e01e00e106082e01600a9050021c0f0037,11,0x417c27f917233344aa0bef199e0ea63e5878f0f05⟩,
⟨1437,0x4041d00e105f02dc1600a9050027c122087,4,0x23ce426c8259160⟩,
⟨1552,0x19a213385002300f8078026012008003c0104078005,3,0x3cd40ed92a8⟩,
⟨1635,0x1a9a07403841600a905002781300910438120082037,6,0x64c10a51c14074cccd000d⟩,
⟨1279,0xce809282020e106082dc1520a004380dc062020,51,0x1bf86ab8605200a0950c678663155c5a3803809ab32ca0b14c7f18fd31f21b788f3859d20961840c22981b30103f30cda84ff0b323b2455d00101e3a3f3caec8c3b187c30f4b508f1f2d3c3c14b4f810e001a182c2e7198d277045804cc0bce⟩,
⟨1279,0x6740494101070830416e0a9050021c062020,47,0x2cd447686f6192c1b78852859d08da24144dc892809a23cd42ce015431746298c040fc51f9866d416603b11d8a3ac451d84ff0bfe26680068f1d2bb230f861e8bce2d425a80ccf8f1f2d3c3c14b4f998c0b9c66349dc08e5⟩,
⟨1433,0x6a682020e807082f816e0b005482801300910438120082037,2,0x331859d⟩,
⟨1433,0x6740494101070830416e0a9050021c06e020,58,0x38898431f883f2cbfc97fb052202442170d1c20c45b70b9a8e6226c00d0470510ec08da04645fd81d825521664c7398f9329c479ca619052193004d830e999a333c3c78764871712822ae80068f1d1e0a576461d8c3e2d3c5a7cb5096a03318182c2e7198d27702f388b004ff⟩,
⟨74,0xd3767404940e1060828010e020,54,0x1bf80902ffe0a74122834109d811b40f1011915a23cd42ce81e712a624c837d0b2616aa6298c0417fb0e4a3f147e619b505980ec47628eb11476166427f88e50094182c2e7198c331a4ee00080080001a3c7478295d9187c2f38b4f169f2d425a800188036⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<103 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7a00f001d803a0072325401c0037006a00d00198830006400c0017802e005a00b0015802a005200a00138026004a009001180220042008000f801e0a9c007400e001b0034006400c0017002c005400a0013002417880088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xfc01f403e007b00f401e403c007700ec01d403a007300e401c4038006f00dc01b4036006b00d401a4034006700cc0194032006300c40184030005f00bc017402e005b00b4016402c005700ac015402a005300a40144028004f009c01340260419009201200238046008a011002180420082010001f803e else 0x17802ec05d00b9017002dc05b00b5016802cc05900b1015e02b805680ac015602a805480a8014e51547c180a6014a02900518b2a01440284050009f013c027404e009b0134026404c0097012c025404a009301240244048008f011c0234046008b011402240440087010c0214042008301040204040007f)) else (if page<4 then 0x1f803ec07d00f901f003dc07b00f501e803cc07900f101e003bc07700ed01d803ac07500e901d0039c07300e501c8038c07100e101c0037c06f00dd01b8036c06d00d901b0035c06b00d501a8034c06900d101a0033c06700cd0198032c06500c90190031c06300c50188030c06100c1018002fc05f00bd else (if page<5 then 0x27004dc09b0135026804cc4e58132026204c0097812e025a1444096012b0a2a04a80948128024e04980928124024604880908120023e047808e811c0236046808c8118022e045808a8114022604480888110021e0438086810c021604280848108020e041808281040bea040c0810101020003fc07f00fd else 0x2f005dc0bb017502e805cc0b9017102e005bc0b7016d02d805ac0b5016902d0059c0b3016502c8058c0b1016102c0057c0af015d02b8056c0ad015902b0055c0ab015502a8054c0a9015102a0053c0a7014d0298052c0a501490290051c0a301450288050c0a10141028004fc09f013d027804ec09d0139))) else (if page<9 then (if page<7 then 0x37006dc0db01b5036806cc0d901b1036006bc0d701ad035806ac0d501a90350069c0d301a50348068c0d101a10340067c0cf019d0338066c0cd01990330065c0cb01950328064c0c901910320063c0c7018d0318062c0c501890310061c0c301850308060c0c10181030005fc0bf017d02f805ec0bd0179 else (if page<8 then 0x3f407e40fc01f703ec07d40fa01f303e407c40f801ef03dc07b40f601eb03d407a00f301e503c8078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d103a0073c0e701cd0398072c0e501c90390071c0e301c50388070c0e101c1038006fc0df01bd037806ec0dd01b9 else 0x47208e011b8236046a08d01198232046208c0117822e045a08b0115822a045233581140227044c0894112022304440884110021f043c087410e021b0434086410c0217042c085410a021304240844108020f041c0834106020b041408241040207040c081410202030404080410001ff03fc07f40fe01fb)) else (if page<10 then 0x4f409e413c027704ec09d413a027304e409c4138026f04dc09b4136026b04d409a4134026704cc0994132026304c40984130025f04bc097412e025b04b4096412c025704ac095412a025304a40944128024f049c0934126024b049409241240247048c0914122024304840904120023e047a08f011d823a else (if page<11 then 0x5740ae415c02b7056c0ad415a02b305640ac415802af055c0ab415602ab05540aa415402a7054c0a9415202a305440a84150029f053c0a7414e029b05340a6414c0297052c0a5414a029305240a44148028f051c0a34146028b05140a241440287050c0a14142028305040a04140027f04fc09f413e027b else 0x5f80bec17d02f905f00bdc17b02f505e80bcc17902f105e00bbc17702ed05d80bac17502e905d00b9c17302e505c80b8c17102e105be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b4816882d0059e0b3816682cb05940b2416402c7058c0b1416202c305840b0416002bf057c0af415e02bb)))) else (if page<18 then (if page<15 then (if page<13 then 0x6780cec19d033906700cdc19b033506680ccc199033106600cbc197032d06580cac195032906500c9c193032506480c8c191032106400c7c18f031d06380c6c18d031906300c5c18b031506280c4c189031106200c3c187030d06180c2c185030906100c1c183030506080c0c181030106000bfc17f02fd else (if page<14 then 0x6f80dec1bd037906f00ddc1bb037506e80dcc1b9037106e00dbc1b7036d06d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a5034906900d1c1a3034506880d0c1a1034106800cfc19f033d else 0x77a0ef01dd83ba07720ee01db83b6076a0ed01d983b207600ebcbbc03ae075a0eb01d583aa07520ea01d383a6074a0e901d183a207420e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d)) else (if page<16 then 0x7fc0ff41fe03fb07f40fe41fc03f707ec0fd41fa03f307e20fc01f783ee07da0fb01f583ea07d20fa01f383e607ca0f901f183e207c20f801ef83de07ba0f701ed83da07b20f601eb83d607aa0f501e983d207a20f401e783ce079a0f301e583ca07920f201e383c6078a0f101e183c207820f001df83be else (if page<17 then 0x87e10f821e843c087610e821c8438086e10d821a8434086610c82188430085e10b8216842c085610a82148428084e10982128424084610882108420083e107820e841c0836106820c0417082c105420a041308241044208040f081c1034206040b081410242040407080c101420204030804100420003ff else 0x90011fc23f047d08f811ec23d047908f011dc23b047508e811cc239047108e011bc237046d08d811ac235046908d0119c233046508c8118c231046108c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229045108a0113c226844c089611282248448088e11182228444088611082208440))) else (if page<21 then (if page<19 then 0x98012fc25f04bd097812ec25d04b9097012dc25b04b5096812cc25904b1096012bc25704ad095812ac25504a90950129c25304a50948128c25104a10940127c24f049d0938126c24d04990930125c24b04950928124c24904910920123c247048d0918122c24504890910121c24304850908120c2410481 else (if page<20 then 0xa02140027f04fd09f813ec27d04f909f013dc27b04f509e813cc27904f109e013bc27704ed09d813ac27504e909d0139c27304e509c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d509a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c50988130c26104c1 else 0xa8615082a085400a7e14f829e853c0a7614e829c85380a6e14d829a85340a6614c829885300a5e07a4058052e0a5a14b0295852a0a5214a029385250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05140a261448288050f0a1c1434286050b0a14142428405060a0a14102818502)) else (if page<23 then (if page<22 then 0xb0616082c085800afe15f82be857c0af615e82bc85780aee15d82ba85740ae615c82b885700ade15b82b6856c0ad615a82b485680ace15982b285640ac615882b085600abe15782ae855c0ab615682ac85580aae15582aa85540aa615482a885500a9e15342a602e00a9615282a485480a8e15182a28544 else 0xb8c17142e205c30b8417042e005bf0b7c16f42de05bb0b7416e42dc05b70b6c16d42da05b30b6416c42d805af0b5c16b42d605ab0b5416a42d405a70b4c16942d205a30b4416842d0059f0b3c16682cc05970b2c16542ca05930b2416442c8058f0cae16382c6858c0b1616282c485880b0e16182c28584) else (if page<24 then 0xc12182030386060c0a181030186020c0218002ff05fd0bf817ec2fd05f90bf017dc2fb05f40be617c82f885f00bde17b82f685ec0bd617a82f485e80bce17982f285e40bc617842f005df0bbc17742ee05db0bb417642ec05d70bac17542ea05d30ba417442e805cf0b9c17342e605cb0b9417242e405c7 else 0xc94192432406470c8c191432206430c841904320063f0c7c18f431e063b0c7418e431c06370c6c18d431a06330c6418c4318062f0c5c18b4316062b0c5418a431406270c4c189431206230c441884310061f0c3c187430e061b0c34186430c06170c2c185430a06130c241844307860e0c1a1830305860a))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then 0xd181a2c34506890d101a1c34306850d081a0c34106810d0019fc33f067d0cf819ec33d06790cf019dc33b06750ce819cc33906710ce019bc337066d0cd819ac33506690cd0199c33306650cc8198833086600cbe197832e865c0cb6196832c86580cac195432a06530ca41944328064f0c9c1934326064b else (if page<27 then 0xd9a1b3036586ca0d921b2036386c60d8a1b1036186c20d821b0035f86be0d7a1af035d86ba0d721ae035b86b60d6a1ad035906b10d601abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d else 0xe1c1c34386070b0e141c2438407070e0c1c1438207030e041c0438006ff0dfc1bf437e06fb0df41be037b86f60dea1bd037986f20de21bc037786ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e20dc21b8036f86de0dba1b7036d86da0db21b6036b86d60daa1b5036986d20da21b4036786ce)) else (if page<29 then 0xe9a1d303a5874a0e921d203a387460e8a1d103a187420e821d0039f873e0e7a1cf039d873a0e721ce039b87360e6a1cd039987320e621cc0397872e0e5a1cb0395872a0e5223a03940727336e1c9839287240e461c8839087200e3e1c7838e871b0e341c6438c07170e2c1c5438a07130e241c44388070f else (if page<30 then 0xf141e243c407870f0c1e143c207830f041e043c0077f0efc1df43be077b0ef41de43bc07770eec1dd43ba07730ee41dc411f804a006200d83b8076f0edc1db43b6076b0ed41da43b407670ecc1d943b207630ec41d843b0075f0ebc1d743ae075b0eb41d643ac07570eac1d543aa07520ea21d403a7874e else 0xf941f243e407c70f8c1f143e207c30f841f043e007bf0f7c1ef43de07bb0f741ee43dc07b70f6c1ed43da07b30f641ec43d807af0f5c1eb43d607ab0f541ea43d407a70f4c1e943d207a30f441e843d0079f0f3c1e743ce079b0f341e643cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c6078b))) else (if page<34 then (if page<32 then 0x101420244040807100c201440208031004200440007ff0ffc1ff43fe07fb0ff41fe43fc07f70fec1fd43fa07f30fe41fc43f807ef0fdc1fb43f607eb0fd41fa43f407e70fcc1f943f207e30fc41f843f007df0fbc1f743ee07db0fb41f643ec07d70fac1f543ea07d30fa41f443e807cf0f9c1f343e607cb else (if page<33 then 0x109621284248848108e21184228844108621084208840107e20f841e883c107620e841c8838106e20d841a8834106620c8418882f105c20b4416082b105420a44140827104c2094412082310442084410081f103c207440e081b1034206440c0817102c205440a081310242044408080f101c2034406080b else 0x1118222c44508891110221c44308851108220c4410881110021fc43f087d10f821ec43d087910f021dc43b087510e821cc439087110e021bc437086d10d821ac435086910d0219c433086510c8218c431086110c0217c42f085d10b8216c42c885810ae215842a885410a621484288850109e2138426884c)) else (if page<36 then (if page<35 then 0x119c233046588ca1192232046388c6118a231046188c21182230045f88be117a22f045d88ba117222e045b88b6116a22cc45908b1116022bc45708ad115822ac45508a91150229c45308a51148228c45108a11140227c44f089d1138226c44d08991130225c44b08951128224c44908911120223c447088d else 0x121424244840907120c241448209031204240448008ff11fc23f447e08fb11f423e447c08f711ec23d447a08f311e423c447808ef11dc23b447608eb11d423a447388e611ca239047188e211c2393802588cd337e238046f88de11ba237046d88da11b2236046b88d611aa235046993e911a4234446808cf) else (if page<37 then 0x129625284a48948128e25184a28944128625084a0093f127c24f449e093b127424e449c0937126c24d449a0933126424c4498092f125c24b4496092b125424a44940927124c2494492092312442484490091f123c247448e091b1234246448c0917122c245448a091312242444488090f121c2434486090b else 0x1318262c4c509891310261c4c309851308260c4c10981130025fc4bf097d12f825ec4bd097912f025dc4bb097512e825cc4b9097112e025bc4b7096d12d825ac4b5096912d0259c4b3096512c8258c4b1096112c0257c4af095d12b8256c4ad095912b0255c4ab095512a825484a88950129e25384a6894c)))) else (if page<44 then (if page<41 then (if page<39 then 0x139c27344e609ca1392271c4e309c51388270c4e109c1138026fc4df09bd137826ec4dd09b9137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a51348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c909911320263c4c7098d else (if page<40 then 0x1420283c5070a0d1418282c5050a091410281c5030a051408280c5008a0013fe27f84fe89fc13f627e84fc89f813ee27d84fa89f413e627c84f889f013de27b84f689ec13d627a84f489e813ce27984f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf else 0x14a229405278a4e149a29305258a4a149229205238a46148a29105218a421482290051f8a3e147a28f051d8a3a147228e051b8a36146a28d05198a32146228c05178a2e145a28b05158a2a145228a05138a26144a28905118a221442288050f8a1d1438286c50d0a191430285c50b0a151428284c5090a11)) else (if page<42 then 0x15222a405478a8e151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a14f229e053b8a7614ea29d05398a7214e229c05378a6e14da29b05358a6a14d229a05338a6614ca29905318a6214c2298052f8a5e14ba297052d8a5a14b2296052b8a5614aa29505298a52 else (if page<43 then 0x15a22b405678ace159a2b305658aca15922b205638ac6158a2b105618ac215822b0055f8abe157a2af055d8aba15722adc55b0ab515682acc5590ab115602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d06f915322a6054b8a96152a2a505498a92 else 0x16262c485888b10161e2c385868b0c16162c285848b08160e2c185828b0416062c085808aff15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad2))) else (if page<47 then (if page<45 then 0x16aa2d505a98b5216a22d405a78b4e169a2d305a58b4a16922d205a38b46168a2d105a18b4216822d0059f8b3e167a2cf059d8b3a16722ce059b8b36166a2ccc5990b3116602cbc5970b2d16582cac5948b28164e2c985928b2416462c885908b20163e2c7858e8b1c16362c6858c8b18162e2c5858a8b14 else (if page<46 then 0x172a2e505c98b9217222e405c78b8e171a2e305c58b8a17122e205c38b86170a2e105c18b8217022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b7616ea2dd05b98b7216e22dc05b78b6e16da2db05b58b6a16d22da05b38b6616ca2d905b18b6216c22d805af8b5e16ba2d705ad8b5a16b22d605ab8b56 else 0x17aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6178a2f105e18bc217822f005df8bbe177a2ef05dd8bba17722ee05db8bb6176a2ed05d98bb217622ec05d78bae175a2eb05d58baa17522ea05d38ba6174a2e905d18ba217422e805cf8b9e173a2e705cd8b9a17322e605cb8b96)) else (if page<49 then (if page<48 then 0x182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b22f605eb8bd6 else 0x18b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c491890311c6230c44188631086208c40187e30f861e8c3c187630e861c8c38186e30d861a8c34186630c86188c30185c30b46160c2b185430a46140c27184c30946120c23184430846100c1f183c307460e0c1b1834306460c0c17) else (if page<50 then 0x1930325c64b05261928324c6490c911920323c6470c8d1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec6328c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a18d231a06338c6618c8318c6310c6118c0317c62f0c5d18b8316c62d0c59 else 0x19b2336066b8cd519a8334c6690cd119a0333c6670ccd1998332c6650cc91990331c6630cc51988330c6610cc1198032fc65f0cbd197832ec65d0cb9197032dc65b0cb5196832cc6590cb1196032bc6570cad195832ac6550ca91950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c99)))))) else (if page<77 then (if page<64 then (if page<57 then (if page<54 then (if page<52 then 0x1a36346868c8d181a2e345868a8d141a2634486888d101a1e34386868d0c1a1634286848d081a0e34186828d041a0634046800cff19fc33f467e0cfb19f433e467c0cf719ec33d467a0cf319e433c06778cee19da33b06758cea19d233a06738ce619ca33906718ce219c2338066f8cde19ba337066d8cda else (if page<53 then 0x1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c1a5634a86948d281a4e34986928d241a4634886908d201a3e347868e8d1c else 0x1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d921b2236406c78d8e1b1a36306c58d8a1b1236206c38d851b08360c6c10d811b0035f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d601abe35786ae8d5c)) else (if page<55 then 0x1bba37706ed8dda1bb237606eb8dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da61b4a36906d18da21b4236806cf8d9e else (if page<56 then 0x1c3a387070d8e1a1c32386070b8e161c2a38507098e121c2238407078e0e1c1a38307058e0a1c1238207038e061c0a38107018e021c0238006ff8dfe1bfa37f06fd8dfa1bf237e06fb8df61bea37d06f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de61bca37906f18de21bc237806ef8dde else 0x1cba397072d8e5a1cb0395c72b0e551ca8394c7290e511ca0393c4f283f21c9a39307258e4a1c9239207238e461c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e261c4a38907118e221c42388070f8e1e))) else (if page<60 then (if page<58 then 0x1d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e961d2a3a507498e921d223a407478e8e1d1a3a307458e8a1d123a207438e861d0a3a107410e811d0039fc73f0e7d1cf839ec73d0e791cf039dc73b0e751ce839cc7390e711ce039bc7370e6d1cd839a87348e681cce39987328e631cc4398072f8e5e else (if page<59 then 0x1dca3b907718ee21dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed61daa3b507698ed21da23b407678ece1d9a3b307658eca1d923b207628ec41d863b0875f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea2 else 0x1e403c7c78f0f1d1e383c6c1d00f1a1e321acc78c10e61e2e3c5878a8f140ea666d87898f121e223c407878f0e1e1a3c307858f0a1e123c207838f061e0a3c107818f021e023c0077f8efe1dfa3bf077d8efa1df23be077b8ef61dea3bd07798ef21de23bc07778eee1dda3bb07758eea1dd23ba07738ee6)) else (if page<62 then (if page<61 then 0x1ec03d7c7af0f5d1eb83d6c7ad0f591eb03d5c7ab0f551ea83d4c7a90f511ea03d3c7a70f4d1e983d2c7a50f491e903d1c7a30f451e883d0c7a10f411e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f351e683ccc7990f311e603cbc7970f2d1e583cac7950f291e503c9c7930f251e483c8c7910f21 else 0x1f443e847d00f9f1f3c3e747ce0f9b1f343e647cc0f971f2c3e547ca0f931f243e407c78f8e1f1a3e2c7c50f891f103e1c7c30f851f083e087c08f801efe3df87be8f7c1ef63de87bc99be1ef03ddc7bb0f751ee83dcc7b90f711ee03dbc7b70f6d1ed83dac7b50f691ed03d9c7b30f651ec83d8c7b10f61) else (if page<63 then 0x1fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc41f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb47d60fab1f543ea47d40fa71f4c3e947d20fa3 else 0x20444084810101f203c407480e101b2034406480c1017202c405480a101320244044808100f201c4034806100b201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff30a0e3fc87f88ff01fde3fb87f68fec1fd63fa87f48fe81fce3f987f28fe4)))) else (if page<70 then (if page<67 then (if page<65 then 0x20bc4174cde905c20b6416882c905820ae415882a905420a641488289050209e4138826904c209641288249048208e41188229044208641088209040207e66f081f103d207840ec81d1039207040dc81b103520686700ce09033206440c4818102f205c40b4816102b205440a48141027204c40948121023 else (if page<66 then 0x213c427084e909b2134426484c1097212c425484a109321244244848108f211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f else 0x21b8436c86d10d921b0435c86b10d521a8434c86910d121a0433c86710cd2198432c86510c92190431c86310c52188430c86110c1218042fc85f10bd217842ec85d10b9217042dc85b10b5216842cc85910b1216042bc85710ad0b3642b085590aa215242a085390a6214a113885210a321444284850109f)) else (if page<68 then 0x2238446c88d11192230445c88b11152228444c88911112220443c887110d2218442c88511092210441c88311052208440c8811101220043fc87f10fd21f843ec87d10f921f043dc87b10f521e843cc87910f121e043bc87710ed21d843ac87510e921d0439c87290e421c6438887090e021be437886e88b4 else (if page<69 then 0x22ba45708ad915a22b245608ab915622aa45508a9915222a245408a7114d2298452c8a511492290451c8a311452288450c8a11141228044fc89f113d227844ec89d1139227044dc89b1135226844cc8991131226044bc897112d225844ac89511292250449c89311252248448c89111212240447c88f111d else 0x2338466c8cd11992330465c8cb11952328464c8c911912320463c8c7118d2318462c8c511892310461c8c311852308460c8c11181230045fc8bf117d22f845ec8bd117922f045dc8bb117522e845cc8b9117122e045bc8b7116d22d845ac8b5116922d066e48b3916622ca45908b1916222c245808af915e))) else (if page<73 then (if page<71 then 0x23b8476c8ed11d923b0475c8eb11d523a8474c8e911d123a0473c8e711cd2398472c8e511c92390471c8e311c52388470c8e111c1238046fc8df11bd237846ec8dd11b9237046dc8db11b5236846cc8d911b1236046bc8d711ad235846ac8d511a92350469c8d311a52348468c8d111a12340467c8cf119d else (if page<72 then 0x243a487090d921a2432486090b9216242a4850909921224224840907920e241a4830905920a241248209039206240a48109019202240248008ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d08f991f223e247c08f791ee23da47b08f591ea23d247a08f391e623ca47908f191e223c0477c8ef11dd else 0x24be497892e925b24b4496492c125724ac495492a125324a44944928124f249a4930925924a249249209239246248a491092192422482490091f923e247a48f091d923a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a489091192222442488090f921e)) else (if page<75 then (if page<74 then 0x25424a8094f929e253a4a7094d929a25324a6094b9296252a4a50949929225224a40947928e251a4a30945928a25124a209439286250a4a10941928225024a0093f927e24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e24da49b0935926a24d249a0933926624ca4990931071c else 0x25c24b8096f92de25ba4b7096d92da25b24b6096b92d625aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae255a4ab095592aa25524aa095392a6254a4a9095192a2) else (if page<76 then 0x26444c84990131f263c4c7498e131b26344c6498c1317262c4c5498a131326244c44988130f261c4c34986130b26144c249841307260c4c14982130326044c0097f92fe25fa4bf097d92fa25f24be097b92f625ea4bd097992f225e24bc097792ee25da4bb097592ea25d24ba097392e625ca4b9097192e2 else 0x26c64d889b0936026be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6134b26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c949921323))))) else (if page<90 then (if page<83 then (if page<80 then (if page<78 then 0x27464e889d093a0273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b29364 else (if page<79 then 0x27c64f889f093e027be4f789ee93dc27b64f689ec93d827ae4f589ea93d427a64f489e893d0279e4f389e693cc27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a4 else 0x284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e827ce4f989f293e4)) else (if page<81 then 0x28d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145428a65148a289450289e5138a26944c28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a139426 else (if page<82 then 0x294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34885a else 0x29d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8))) else (if page<86 then (if page<84 then 0x2a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e9 else (if page<85 then 0x2ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca951529 else 0x2b5256a0ad395a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab51569)) else (if page<88 then (if page<87 then 0x2bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5830bcad595aa else 0x2c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e9) else (if page<89 then 0x2ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2b96562caa2878b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f337658f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c338458acb151629 else 0x2d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b341667)))) else (if page<96 then (if page<93 then (if page<91 then 0x2dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a7 else (if page<92 then 0x2e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e7 else 0x2ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d17392e705cdcb9b17352e685cccb9897302e5e5cb8b96972c2e565ca8b949728)) else (if page<94 then 0x2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb51769 else (if page<95 then 0x2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa else 0x305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea))) else (if page<99 then (if page<97 then 0x30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26184b30946124c241847308c6114c22184330846104c20183f307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b else (if page<98 then 0x315a62acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc4518893110621cc43188431066208c40988030fe61f8c3e987c30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c else 0x31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae)) else (if page<101 then (if page<100 then 0x325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee else 0x32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e) else (if page<102 then 0x335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e else 0x336a66d0cd999b2336266c0cd799ae))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 8, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6536) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6582, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank67053) j)) : ∀ i<6536, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
