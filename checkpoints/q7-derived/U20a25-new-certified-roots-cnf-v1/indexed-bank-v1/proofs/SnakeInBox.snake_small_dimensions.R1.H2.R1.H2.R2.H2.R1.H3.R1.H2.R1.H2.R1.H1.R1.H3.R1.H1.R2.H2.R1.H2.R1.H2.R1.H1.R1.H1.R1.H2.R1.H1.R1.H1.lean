import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
    let pair : Nat × Nat := if page<103 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c091005033195511e112011070903090c0b022f8501eb04400c307f090107201f0c0303c0082418040303c00829130403019d5b2eab02bb552b4020080501c3041910040432de6859060f0a060632de0266670205030708080a0401f630e601c0160a09070f0803019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d07040402e933c6710704040801020c0a031b02a201d920010f040b0803048632a9640a0c0614070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050303b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d060301b55b34ed1112130b0d080303b00451030402bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e0510060401f631ce181e2218180c08040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c030905011868601807090305073f01050c0137a401020402040300,568) else (if page<2 then (0x49d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f0702019d31a801e802080707090f09031c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e070301cf140d030531b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf051c010e11300b0236d7032404282506023484671040392f060333c609073048070a070b0d120e0c0304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a402010080302e9019d5b319551270404200a070709180e0203b1030809270503018901e0019d3390070307070c0903070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d03150702018732e718686018070908072e130c02028d432eac02eb064238080f111f0b03019c31e128561107020f08210a0401c0201807040302b3019f2139061103050800,584) else (0x33ad01c31821040401c0201c03040301e11c02041c0e1b010205033a03d61a02010c060201fc030309040201c11628030332c202e901bd022605032eef02b33d0183201f0603049d2ef003ac022a38031e0803028f2d33c60c0401a10604378a09200b040301b632f5306e3a0504019f2138030433b101b7071921050401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c07042d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0604028e5a019d31d80809100f0811180810010b020c051d031107090c180301c13b03030402ae0201e01a020109030c0901049d31d920201155030117100b0b0101c020100f04030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f10040336a04338040117070c080208010231c604172107018806033c01031c01030c01032f8502b301e11e080408070136e6052b1421050203db2fb103a310542018070201bb061a2404033381500190030533ad01cf111c03110602110e050c140b0d070231880180043d3b080c070230a40482120e15050333ad01cf111c03090807021b02bb1601b119100f070330fa01b60c36070901060809030a09080305039b3a080715030507080106010133d973450107071f05050900,547))) else (if page<4 then (0x33fe17020501a70a0707020f060334b30198020535b219010e040301e0100b0404032d32cf01806022050433d1700c060138060232d10180700c0606060301d709100f0533060231863b0410018c050333ef0f020634e24f01190f083007025b01f72f8502b301801f192808032f8502b3018040202706023192743b1804042ffd01f90f09100f060432c51b03cd0214100807191f0a0236e605300f040336eb2b11031c050233fb300801c7040301af0848030301cf210b042005035a33de205137050434a601b730030401c027020431e121380718081807035b019d329b7c040401f83291473f040401b5019d32d8073811060301b5019d32df38030e060308130908040332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040402a338284f41050501c03008030401c1300707040336f22d0b04180502018732ff38019f09110e0821090331861f1c0401a11c0603019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a1708032f8502bb01c106191006036001900f091820010f080302bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050333ac101001a1040501c0011f030501c10619030502e9019d32d11f110f07030710010e0c02019f1c44030334e8200204019f300c24040334e825020432ff506b20051f060303c51b0c0c0c050600,544) else (if page<5 then (0x1b70a2003040187339d021c124e041b070a190b04019f30020501b718020533b101be11030501c00f12030401fa318a50201040200117090336de24190a12050302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018040401875a5a019d31b918070809010618081130140b1d0912140432f004b7020504a80f0205328c08100c330302020a07090b0301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f180106060204872f8503ea0c38050336f60c142404032d3488716c020a070c0803028e34e80722180304070237820c2c0202050236ff201803030114070102a5328804082f202907022f9002f8041f14240f1a080231884f350704311b2108130a0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f08092208020601900a060107010612210a02318a01800858180a0602328a5d030117010207080201db100e01020304070201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090201b434bd0265020c360705048631d978010205073302010301230d0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0603328c0810010b0e25060b07090c0c0201b901e0080f0508030930080a02623707071a1a02040121020f0c010201f72f8502b3206001870702319368184057050232f7080f41073f490702018733cf58080b090201053f0a022d2f33f10263190f380c050a00,628) else (0x3a024020636fa081904060e1f0701318604374504082f202109022d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060331850185241802021c0401170a02019d5b30e672020c2f180f0a0a0302eb33ec03300c0a07100802318a018040200f05035c02fd31d9780f19170a0e0903328a260e0c171107091b090136de180c0c2c050236e313090314050301bb140c240402000636eb3c0204038c0c350c03100602038c044106090c0602038c0441060e07060236da250335040303ad0403082d050301c708111c04033191247428251a0a070808030b0201bb061a22040301bb061f1d0218060133d160100309062f070236de241a03140916070101c0201c0304039538040612030315080131b8019f181804033001cf12120c30060201e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b0090718081117080236d70711112e05032d33fb01b7030533fb420273040533f930018601300504182018030301c00120030410570a4f270a0e070334b3774903042d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f2220170714050700,561)))) else (if page<9 then (if page<7 then (0x3ad30ce3017100801a0070201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f0702019d2f8602d3370709212027090331b8018037030432f003e70718040401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c050334e8070a072005021f01402830050332f003a641071424060304872ee903f6102005032f8502b301804017050331b80180400116050301b72808180402029059019d31e170030c21070f110b0230a302a34d4b2830060334970807110f050201c11e02042e33e77c0417050401ef010701bd2001b61a080712070301b5019d32b926013007030e090230a402f10179300503019d30f12030501f08191f062b0b0331d601ea6901af040402a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030432fd28580827050433df01f8020501c01f020501885b34ed0208070811080330fc019008292f050402850804032d050403860d010219060707052d33b1280201c60f2404110904048631d97b0507370208080302e9019d32e0091b0c07020107070b0202a301af301a040331a93001873a04042d33f901df12080624070101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e13080236da281904060e1f050800,576) else (if page<8 then (0x36e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c010304040202349511020240050136e3080403040333d9770d060121060203a4180403113f060133d23037030331e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a0180083817050232b206083809020c070201f92f8502b301804f050333d4371803032f8502b30180400f083c0701432d32900a1e37210702328908182f2108103b08012ebb02a728018008100f3005370a0104872f8602e940412806022fac028c183f1811401808330a0131b87a060859050201f92f8503b337040303db31d45b09082f2a07023293441b12040233ce06084f040333ce010631b87a0640170a060231b86f0b0e1f3109070204872f8602e940040431b837202069013207012e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a93030081878080230b71b02ff4c0601080938090201f730cf0180103137060230a402cd0184010809182008022f853f02fc03053192740c2f1805032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a93030206711070231f320700804024331d9021c1f061a0a072b0a0101805b150c030917070201b333c50f110f38042c080336e6240c14040236da301d0328050600,565) else (0x1c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120c030201de020e020d0504080210260201c601090608030d0f0b1024020206110031c204052801c3050104872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e10205318958042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c070132f326020c670953070102b343020402db1b3d41040201b632fc20401822060232df02db1642281906022602b31842040402f63d380952050101b42d5a2f338c08403d06510a01338e08085428050202ba33bd145324050236da180409035006012e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090133a31812025a18040849090136da15020433af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336e31309030805022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012806022d34b2042054111f070236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f1015033818070202e833f21c070403028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de010503941d07030336da1c09030c44050700,573))) else (if page<10 then (0xe0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d06013801020801023e01031e01030e020803010401011e0102300103101002020e02020133fe1903050741060231a93001801030080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0c0335b10a130507300f0201070a0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c0380601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a0901019d020849040301c020100f0402019f213e0109060600,479) else (if page<11 then (0x18a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a10080e0220190b04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c06015b019d2f8603a32f3f060330e002cb20510f0729070230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150505019d30e16001900f091f0f0a100a0336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d1003050302eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a060201895b30fc02cd1e064218031c073a0708090f010a290609060516070201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f28082104045b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f080332f70187170305348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080231a2183f0a072a2e170a1e0a033001a70907180821070401c0011f18040401c021020507070a10170a1707080301c01722030401c0201801060f020808000e0103060240030102a301c11e19072206013e0220070400,588) else (0x1af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a70e23030501af30020607051c0f081106044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027030608018720110405180703020c0807070333d47a4a030401b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb01804020100602019d31911871373f0a0707090a0235ab021c29371807060b15040e0c04019d2eea02a718670180040d0805192603020c050502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d01328a183f0a071102150801019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060201895b30fc02cd041a60031c090f290c0333d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e0011701020411070101b22c040e050e060201c0201807040301e0180304030e060131bc03ee112c040f06045a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f1110060402bf01c3290c070907050c080a00,589))))) else (if page<18 then (if page<15 then (if page<13 then (0x400103200206030120100f0184040501328c010531b101051008473f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070101e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d050232f701940f0c050c30070136d70711020c020807122f0a0135a30e0119040536d70f0a0f08071907025c2d34a9780f09100807080a07280d01348701bf02080720060201e1170106051b0602029033cb7c072105052d33a95001a80711100f110f0a02039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c030040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b032d33a95001a807210f20080333ae297738040433ae2901882718050331bc03f02e11040435ad7e12070920060f051c080b00,521) else (if page<14 then (0x3cb01040c027203040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f080101af121e120e051a07013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e3380710050201b7181217040301c0012e030432f004b7020536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f06012f8602b27709404406024330df7a064f1101170c090201c12e0907040301e0010e090106050a080133ef0f190f191f060234a601af112718050333fe3a020401c0270a030401b70930010e050334a601af1127110504019d31a901af08092e0a0718090201f00807030213060235901d04387f0702180f090201b70c1e1e0807060131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad02040847050218084003012d31f11302b4110f121806080a5e0c03400103041c0240203e021e080101cb2fa1018801b63a0107019708025f01031030020220200202380810030140020e030138010230100202100808030101c020100807090600,503) else (0x36da113c030403982b11030436eb010603ad010603a5010603a00106039d01060398300c0309180601542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060133fa0920030533fa1a0807051b1507022ed801ac01825e031b0109050307670c03048931e1045c41050304872d31b604702d06032d30db1f1c04019c21070331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050401d101f93f0a071003070301e11b010204033501f901e0030702fb5e020702ae01aa1c0218021a0201090a0201fc03030608050101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090101c020100f03020c070036c6010134e3010133b0010132bd010130010122010101801d020110010101fc03040e040101e01e01090b0501040101020b02002ef002d13207230204081f17024e0c0132dc50301f280502038320181f160a080702019f2f8503b32721073f070103860d0102023330070131f3120e78040201f9010d010918160a080231f320710726050103df010403da010403d7010403d2010403cf0c02220a0500,478))) else (if page<16 then (0x39e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c0109070201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf7e026b06170702027e6010020d0603018060100c03050302bd60120a02010907022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c030306380701048631d908420234060c2513220b0134b02403641009020405170a0236e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b030536da0106038f0c410309180c0700,460) else (if page<17 then (0x31e110019903022eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f09040231cc200f091a6a060301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e02400301018001032001031001030208020201f00f043804014001021001020220020108010201bd4101180401201010030140010320010302040c0301329c0608413709060104040803012f8502cc0231330201860702451731e202087d290702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100e020f04000180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a3300e0109180e0700,420) else (0x2eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902120e0a18040302060202040408030101bd12111f0905060101bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4002020382200b02137906012f8501bb01af141d280602318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac02f06a03022eac03ad022b040203ad020c1f6105012eef02ea404604022eef03aa083e4b050101e0100f03023c060101e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a27050132ae01801f08194808200801038a10086f0c050301c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd096818040201c0300f030301c0350204020a02290a09060201c03f03020418060134e7030840301f11070131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b04032ef002ca2028180713070403bb0a68030301c0201f03020c06011731c2202066200b100800,519)))) else (if page<21 then (if page<19 then (0x2c015a33c902018308090e11190b024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e0908050259019d31a9357a3f02080709020206020201c0300b030304041803012fe13001c0030c09180f0910085f1009170f0136d830020636f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090232bd61020c09085a061f0504380c0232bb7010124e1f09013709020180600718051329070202ff2d2eac02cf0c10601f07201a0b026e2f8502bb6858050402a132200717014f20080302a5328604480f09081008026001900f091f1a0f070233fe21020536ef180f18040302e9019d32e0091816110703309f01a90f300a0e090f080132dc01af180f0a11060240010320020e030132d05c643e0d0501338b394744040201c708300321050201c00f3003061b0602019d31913001900f28080a1a090230df03d10408070c060236eb3c03090705022004020202a5328a480f0504081003090202e933c618103f0a0605379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf672808110700,517) else (if page<20 then (0x5e04018d01f807112a02040f0503080d0201e32d34c70711480707024028170505180605080101be1d021c010207070201c02018070302140700368f0101018001012ed41c038a5060050103db328f045c50050104892fd901c91f0c05070f1a19270b0202eb2fda1b5101fc0254070502eb2fda1b02cd0202523709084f0b0130fe02ca10304818074908011b02d1018903031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03012c5b32ff01cf08090e1108025b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080132ac245b20081949070231f06f1009170a26070133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e191f110800,485) else (0x100101380802013288018302023c0102040415030001872d0187019e2d5b2fce01af490722730c0132ef01020c2120101a12140803410d01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c04060202e9019d31d9423e0f2b0303240a0136ee042a030123060136e4010534d4010503a10105039637020432fc7d033404045e019101f807050c2c070407061b1c040401c30402180414060236e3390301130502039535030404040395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a090507025e04038c0736040f0203100a0132ac245c5f081a070107100a020c3303020406020c040c0a010711070903110c1b080201bb061f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080301e00b0218041405070333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070101c0201c0303060601028e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090231a76977201005140700,512))) else (if page<23 then (if page<22 then (0x180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070201804d022f04044001883601051c1e060418600b05018040380601051c07014201b60711012906010e090232f11b03d2123007071308010180403807040301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040336fc1d030417050336fc010701be1d030912050301bd12110f0f0109070101c0201e030403aa1d030912010504080134e807221807031607000180010130a901c02e02080722070231d21603071007080a0802041c02720401600101080102044002012801012401011e150200,437) else (0x2eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a201004022f8501b301c01709220579080131fb18087104012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f807020512060103020c30070133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f060233d6084f07091906012f85028b43250b370e083f0306080c0230fa5f2020213f0a0718090130a303a317086110060130fa01a20204183f0a0710090203f12ef002ca3f040607100807090149020103060e0408140131e120018503023288010431db047c030231df40037a040340107302040501329f035d20040231d90c0804030c1f7d0804329f010631dc037a020103180700019d5a30f83e0227018107010180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014331d90661040240400202380820170400,521)) else (if page<24 then (0x348818103060050334ab08701f2a050201ff050d1e12050201a0070a0720050331b2018d0208291d060330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f31040201872d31bc03a6483818070210010230a402db01c0030335bc03072a040330fe03d24108040301c01f1207071006010830481f07120f070132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f0303202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f110703107040071812071008022f8602a3101c018b1d2b09070901028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d011907002f851a02d0091b01a506012f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c040230a3038a02022505022eef03902303022eef03ad02040180180600,527) else (0x38b3c030918050131b2018d0208291d0a1706090101bd0a160a18050201c007160a1701051a080033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805010232cf01f807110e06025a33d77908100741070134af1301870302028e2f32f5306f050233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c03015b30fc02f1423e01053b080101f80106121e0502348101042f33d4019a03032001030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040233ef0708090720060234c2087803030851271f040232f70187161a0402590e20030302ea33bc1f310718060234b377221628050132be0e0377392706012ef003a33737210501329118020333ae0612030333b80e6f0302400102082002012f8602b201c10e111f190700,443)))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then (0x2020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c0202030102b001c0201e04024331dc020431df40020431bc207d030301c0201c0303200c020e02011b070004b1010101c0201c030181050136dd1c02011130060134d4350321040136dd010503920105038f3c0309181a0600,424) else (if page<27 then (0x1fe0105040810060134b1100f0301039023084f20031e07000180010134e801031c0440030103f0010204023e030134d66b0407390501200103040838030120010304100202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f0701028b01c718201113060131ce01bd0a4651121107011010020101cf102003150c06012020040301018061021c03063803080104ac010230e203ee11074205020180601f060b310602338f6030072a0502038d0242030436d8023f03041806022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b027105022ef002ca2047080a690702019d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e0201801b0400,454) else (0x34a3060878370505070301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230cd0199100f300a0e090801308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030102043c0301200103020838030120010302100202040c020208083003013e0220030134e8437e0a080d23070201fe0109052211060201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020201ff02160626050301061e1d030418070136da221d030913060132ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f0303202002030132bd6f20044d1f093808020180601f090906290702019d319101804048050401c03f06030810011f080032b201023287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01e01050438060101e01f020501fe0105040830060102ff31c2290807090f0a3f2a0a0133ac067d1f040102eb1b021c041f030914090101c03f050408101e0700,523))) else (if page<29 then (0x35f760031c06031a070335f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a018008391f0502432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e050517070135f7630c10061d030a11090132e102c908018841050202e933c610121e38060230a102bb01802f18050330e60180430419050235af3c473804032d34e347030530060301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f300404338a02b0042c02085620080402a532860408400f09070334b8757c3f0405018a34a5040187040635b03b450a30050535af010734b07d0207359815019b030634a5047720040601c31c2003052d35ad018b0918030c030609030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c5738200a070335aa0838018005050710200900,576) else (if page<30 then (0x3288043703032eef03bb020432880c0204328c010561082f030320202003010701090e02170181070202b1261903050c03140a030c09080803019d309101c046030770070234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c0202080810030113381070040233840847090847190721090001b3019d5a2ead02ca0f10200b0607220c02019e2f8602e9030530a402ca1f2021050330a402e9200b161967070102e9019d329118101860070130a402ca1f204859060132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f401107203909015f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f09013709010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101b543319742021c3007032d33e960220e0706020180601f0a0806290701018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c200800,551) else (0x2d0182a0678050132fd40080b020c060232b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01018b01c018271805042704141809670601270414180a66060131c3302047040232b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020430a402f043030428082f030231e40718050c2d060203b101041028020231f0054a0a040340031518030726070203c401032540020120043c03010180080202040438030120100202020e0202040c0202080830030131d702f21e7a04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502432fdf01b7090f1101170708500b02712dfe03bb030332b20e020332860104329c020c03032eef03b30204329c060204328801050204084f04022f8602ca20291e080a070332b80908460402404002022f850104432eac03ea030330a3039a08482020210700,408)))) else (if page<34 then (if page<32 then (0x20802013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f05027032a0043b0408500414090230100202300e0202380802023801030801f702051a082707030806020301030c21200127060036e1050a180623060136e1010603a20106039e010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e010108040321019b05022d34a107111020018f07023c010238080202040425030033a74f0d071031060136da0c09030434e04d0190030536e3010603a40106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060202cd3e050330050401b70a260a0e050231c2027701051c1d1108035c2d31ba01ef5001a8071130080a0301af12020501b70a300707050235aa1237030434c90f053408010605080101c0300807030224070001c03f0307040302ca4302043f03010607018f06010180210200,441) else (if page<33 then (0x1f008020506020703023c06012eac038a10563305015a33a026182f1029070101cb30a901c0032e303f07022d5901f731e9070702212f010a0c04250e0201f0080721040201f00f02050609020501f80703021c20060132fa310a1307045819080132fd4071030232911868030201b433c30c04590502019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa1076030232a302046d13050133b209710303370920510612060130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0130e101c829060802021d080431fe01c828010e090315160a080b0132cf30100183040233977902026f32aa205906050132d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e0109170602100102300808270400,441) else (0x3010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130a402a3604f49050230e203e7070841050230a402a301af301905022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e05035b019d31a9382830302e0307070b014330e570503807051b1424120b02400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e70502041607056c0a0133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090134aa0731192105023288380401050203190c015f0b0133c6225e0301348819210f50050131fa104148040101e15b7131f0100808103107080940280e00,492))) else (if page<36 then (if page<35 then (0x31d9018702030134a93057040308010335b1010434a901860108040233a102913058040301e334ce090740050110010308023e030110010308043c030132ee103060040232ac018047183805012ef003bb0a0d1e32060133ef0106018732cf01f80711050433cf08701008070731080134af020c6407070218080235a307070c0e2f060135a30721012e05012d35b8020301e334de020334860103358c010433d70187020310010335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee0830040233d41f180303308803ee081020050235aa08091017050233cf0801800f180818070135a301020c082b02130801319c435f0302400102081002015c2d33a90180780a023c080201b632f134480721060333cb04086a061018200f09015c2d33f82b0204780742090202bd32ed0f10200a170f190f320b02018d01f90608090e2307022d33a901f80721050301f807120f040334d231780e0e0c21070235a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050230a303bb4f030333eb401008290500,463) else (0x300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b01800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a75f020234aa092f19211e060235b2721d030235d3010334d0010333f6010334b301045d34b1020433d701040377020301b633a54f10040231d908780f040234b3010433cf08020401e333d5027e040335aa070903022d35b0020334d8010333fe0840290400,393)) else (if page<37 then (0x180403f03020408070131f32071030232840f280742050235aa080801b0040335ad023c7f04034330b701a2021c050431907f2008190504432fdf58682001170711080a0430b85868170a1e1101073f0a03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a7010901882d34a3027c07080918180107300d00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a200602070132d7780870081004171d012f0b003390010232d301024332d102024332cf0180030101f00e010938050101f00f020401fe01091820050132be02087d040231d76b3f030232c2132c030232c2142b0c0401338a01044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d504780812051420080140102d0300,428) else (0x19d32e0020432ca010433c637300709050101800103400808030134a2202048380a0631080031bb0304080903110c0801900a0131c2310f0189040131f3120e78040133d0381921570501018858338e1040115007012d592d32ab018f100849080401862d32ab018f0407339f1d1040110f09070201f00f03020438060132ac018047183105015b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c0780843041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f040234a5021b682117060201ff030607040401ff030904110f060230e601802f14040811070101f730e1019f0838110f092e0a0a012f86028a019f08191f29070232f37c0708091818070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030608300900,575))))) else (if page<44 then (if page<41 then (if page<39 then (0x33be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a303902b030330a303a3020418181f0302019d018831b0030431fa17101018050233c6221540040110043c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a030203d9010502bc019d31e1486705022fa002ba35030205175f080235ba48184f040230a303a322030333c6180a4504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f03031030020231f201d429020c0c24070201bb440908101b060234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0709310600,432) else (if page<40 then (0x19d31e9101a150504101a070e040401a33f070710050302b803152a040501cb38071704043c01071e21070704053f070304090712070201b7182603057a01b71b230a050401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1308031e2005050707090a0e01510b0101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0131f006030f2907392a080133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a100a030302040105020a060a090305040105020a060109560a02071127030205070722470a023e01b70a07070907120e1110180a0d01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400802014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040436f8010503ad04020436fa021d030336fc100d030905012d33eb018d02200e3b07080201804f20030501805f10090601053208000180310200,512) else (0x35901b027c0e050435a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e070204010201fe01061b031d0304080130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c0600206348818103069050333d401f807111020060201f8030413020a02041c0902018933a901f807110718070333a90188700709180f11080235ab027c07110d1d030301370b0004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c070960080131b601c03828015f060102b2232005110603070a560a0102e70707070310060302cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c038020630ca02bd0e0208070b0601052b0b024201b60711111f01111f0902018701a60f08200a07070a180a0201c03b03011c050301c03f110502041451360900,549))) else (if page<42 then (0x35b020203b072106022d35a4060819050201fb04080910050208105a06200806025b33cf0f2020292607035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a040401f807070a070702041d090135aa2020483005022d33a901f80721050333d473071110050301ff050d0f0f0502338649781f0a0e12070132f95506570402338c42061f3805022d33a3019d180b070710010e0a080e300e025b01870233c90185080927080232f30183081020050201fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d060201ff0e0a0c040333ef01021f02011a070234a20f31482105032d33a901ff080404348821780e011906035c2d33a901807818060434a24048030535a3010633ab01072d33a901f807110504019907070a040433ab01ff020633d801857a080910060334a57e07130e050333cd01831809040301e332cf018078180e0217080234a50185180a160502018d01f801060809121508023485018006731e0c14070235aa1818030333e76007190611060335a307020535a406210f040301ff081a0e080a0601400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e04035d2d34a02020410f161d0902420180360710020f1a080201fe01110d0a19060201fe011117081107070135aa1030481e1d0205370900,541) else (if page<43 then (0x31b801800839040201f807050c040335802d0183030501fb04080911050234a24048030401f9020421040318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073005020199071020040233ef071f030301e332cf7a027c07110e110902019d07031e040301ff03110d040334b201800870100f07020f110a0132a4200180410f0f050c080103f17130cd3c1818103f0909015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af010238080180030140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b30f0840040334b3171030194906012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030135ad020183030335aa1030030435aa202048040335ad018104113105010801030210020201f807050c013006012d35a406080b2f0601070701090709170a170f0a27290d0130a502c9050379240124080134a2103069040234ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370072121370600,515) else (0x32ca02022013050131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e0370918085106070102bf32f07c010c0233043a090001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020030101ff0c1014140501329b0e67030202f0331057040238080201040101019d31de7a3f0139060032c63007290710210a4e090131bf0450280a3e060131f501880f084019070938090131f501882848071031070135af7c07030e050201f80703020c050231d9780d030301f807060b30050101cb30d90180302028070513290a0133a748071f040233ef07031504035a34c9020633ef0106018732cf01f80711070722080130a102b301800838050201f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030435af7c07030435a30106110403339e3111710e050301f80705030401ff03020c040301ff060b0303018831bd1b02ce2c08381808090a0333ab01f8070a0710060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a307080b0e050201ff030e030d05022d5b32b301ff0918203007090535a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07110e0220380b00,521)))) else (if page<47 then (if page<45 then (0x3c040201018001034002023d040034a2202047010203033509012f33ff0184067203030e080235af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc0303011d050201fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e12060101fe011110031a0607016a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b070235a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101807c03030301807e020401fc02012120050131ba0818700918163a0800,508) else (if page<46 then (0x7110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906124e0801019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a07091809031f05020a0f070a110e0901470c01019d2fd502023801c003041f021e020711263a100132a7102831040101ff0302040830060110070220071107120e10290b012ed44302b34828202107010110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010102043c030103f001020404380301040c02020808300301019d329b096c040230a103a20266040240400202023e023f040001fe01050408050201fe010c053005015b32c8018e2226280106030d2b0b0135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c11070134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005015b31d902c901880339060138010132df02ce0183030e2b06014040043d0400,571) else (0x34a506780e040434a70183071a040301ff0503190f050201f90611110e08060134b21001800303104828101807060133ef0711101106410700048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e12012ed44202a50f4805023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b08022ed402e70f410704650701030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b07050401fd0f3005020218070201c03f030e04035d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b126190a040426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040207029d071f19071a070330f301f92620040501993f050202180f51400900,522))) else (if page<49 then (if page<48 then (0x31cd02830816401a200702021e0202041c0202318a018008170403081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f3039070201b630a102db2750191f070101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f06022e33fb081006591116080234d00105018732cf01ff11070719070134cc0c0c0c040235af7d0c120818060133d40104318a018008380402318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c030534881d018303045c32fc0185730705042d33a901f9030533d801857406040435ab027e0511050333d77106090805032d33a901f8070a0710070201990711020e050233cd7c0715040334a77c07070e0c17070101fb0411030301ff05030911050234b3010501e332cf018602772101160801318a0180082f040334cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070135af01891203035d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f0c06012d32ab335301ff0513095710250b0c0133ef071f030333d10197071104022f8502b30180400f08410700,524) else (0xf0c0411040131a701cf0809110a463208022001020801020410020160200202700103101002027c0408030133f006021d11050210100202100c020218010308080202180103080103040404030101d127020301e01008040345060007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c0301400878030140100202020e0202040c020231a937290707090602080870030140200202021e0202041c0202081802021010600301202858030101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810493f06015b34b60864023e060103105f04040202023c030134a30e6f08040202060202040438030135d806185f0937060135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d35aa0302033006012f33ff018a7503010d2b080103d931d95047040235d806772020410600,401)) else (if page<50 then (0x33d2010233a701022f33a50180030134a906122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e40080131a701e00e0a37120602338e092807090f0a070201b5338c290807090f03073f0a0132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07013384403703032f338c092807090f0a1509034031060228050135e2202f090721060101f0010633ce3819210f08060506020703021c06013393014039090f060133964045030201e0180703040612060103020c070132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a01802012001020801020210020160200202101002021008080301018004040301100e0202180802022d328402a7080642570703180103080103020602470400018060100e010504460800018001012d31f102bc0324293b2408011001020801020420450300,430) else (0x35aa0104038c010432fd284f070905022d35b0020333fe010333cf010432f50187020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820060110010308021e030110010308041c030134b177070207051b070130fc02d813483f050234f901032f33d47a030302eb2542200402101002021808020233d1010401e333cf019e030333d413018603035b34ce020433e7671f030335bf010434e801045b34e60204348e010433cf0197020434da3037070110060101f801061111050201f80712060a050220010308020e03013680361c0d04012001030804020233e9630c19030c06011b02cc02018c04031b02d10189030331d86b01ff063b072807031b03cc020c04031b03d109200402081802021b02d1019903031b03cc021c0403101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f01019104015b35870180480400,372))))))) else (if page<77 then (if page<64 then (if page<57 then (if page<54 then (if page<52 then (0x33d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070132ad1802e5083875060101db150c03031d060301e7090c0309171c070231fa0201de100216270703031107150309081f0c450a012d31cf4001a01c0606181c090202b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c30400b0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd02300601181b03d1030218038666030230b71b02ea1057050230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050104010202100201602004030101f00c030301701002020c0202030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020331d90801870302019d31d9503f04025b01b333c6030434aa50221d040235d301032d35a8020333f6010331e17710030232f50878030335b250300f040233cf06027e0920490700,535) else (if page<53 then (0x20e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101f30d0304020801090c1f0203480d016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e0601380a070201f00e01054102390701020c090a0f0247380801018633a3200807110807220f2a0b0101f00e0109184e060003b20102039a010202fd01021c01030c040180030110027e0301200103100878030120010310400202083840030101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f410116200802601c020210100202700103100c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa01804c0300,445) else (0x35c601035b34ed020333d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f03021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a0010220020e0301018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700e024f0400,349))) else (if page<55 then (0x6022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f302018003012f33e60810311f250701038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d0302349901850202349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c025b319702c80711073110010e230b02329401e01f0908032d013f0a02540c00,399) else (if page<56 then (0x2022003011801012eac03a3102716050135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f07010a07070907122e070108021e03010804020202021c030108100202020e0202040c10030130a403833037040260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d001045b34ce020433f6010433d47a18070159060032e102c9107821050134a22068041d050101f807030e1005012ef01b018801a70f31181020180a0201ff030509070958070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722570800,402) else (0x5b319702c80e1138060301a001901f090f19100f08031f05010b0f0a180e0803011e0a0737080a070202b00e010907090f070502b00e0a0709080729180903011e05020b150a10050a0901270d0134c20103135a26030118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0130fc02d31868040233950161030230fd02ca07181107080302040a020408190f035b30fd02ca07181107082118010f180d0134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060135ca67070108090601045a20030335ca6e0c0204600600018001010404180301080810030103f1172ed902ea1f025e025f090001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b06026020020234cc0103041c0403012001032eea03e7051902025d070035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e050131d940103604012eef1a02e120100f09012c5b0a00,507)))) else (if page<60 then (if page<58 then (0x2e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e00127040430070201e01f03060b2d060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e028030602b00e1109040430070302b00e1103060b060402b00e1109010a2d070302b00e011009040b29013f0a010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060302b00e011009020d070401e01f090b042903070231e901e0280831023d07010401dc041b0304020434043c0b0101e01f060338050301e01f060b040401ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a090201f91f06031a1e010936090101e007180c040501e01f0903082d0f070208090706400208310801011e09080f2106051f03020c121e0109082e0a0132b101be2317071106021f0302043807030e2809015b33c7180a0202030a04200a033818020301020b0a07090807120707220c020711070c050711181909021f0908010e0a1807034201ac0a07090807080a07070901180e0231d01f050408271007035b33ca2304120c180704020b1111071217071227600b00,622) else (if page<59 then (0x339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c0402018833d7018003035d34b10c740a0264070031c2019802010386010202ea018002012008020202060202040478030120100202080870030130fe02d208161a60060108380202103040030101b534a5047720050102021c030135ab027b08040202060202040418030102e9019d329118370502280102020e0202040c02020808106104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c050133ef01045b33ed011069600600,356) else (0x40c046d040033d1010301e333cf08018704010180010102bd32fd020301e32b33a408285f060135b208480302019d31d93003032e01e033ac03040328203f0401019d32890f20300501090f190719211e070133d70277030233a7010332d451020332fa2b4f10040135b2082850040235b23020300f050108020e03010804020202020c030101e333cf0187030233cf050182030232fa2b5703020808020231d602d30828071039070302d12f8502d3080f08402107090235aa0104039407010804011004020202020469040002e92059030102e9203a1f68050001b733d4018c0301018001012d34a1070701090718110829200c0106021003010c010133d90180020234a90878080905010801020e020803010e010208080202060267030001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01010801020c0408030104020a0208680402020e0a020c0102080802020404020102650200,395))) else (if page<62 then (if page<61 then (0x273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040134af020a0274050131c21f0169040130ff01f001132319013f08013591010335b1010433ce10020334b1094003025d34b8202039050135ba60020201e333de401920050134a9087803025b34ba71030235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c0301040408030133d40240160402020e026f04000180010104020e03010408086d0400,423) else (0x1b01b201bf110f0a100f0a0d7a0b000180010101e133ad0f04085c06011c03c9020232e1038b3e030232e1018a01c00f58081008080102020479040035b00102358701022d358502022f3583020234ab0102018934a902025b5b33cf030203ac31d90180030101b633cf067a040133cf12026c040101895a33de0303015a33d6030431e00820030230fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090131a202ac1818080a3f070134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e100801339520111012050231ff01d0101008030441010f780b0001800101020602770400018001012f3583067508050104020603012d31f502f0040609151b0802040102023e3c02040204070108020275040035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040101f72f8501b301cf11180726080108010104730200,448)) else (if page<63 then (0x10202350b0423070101c0300807040201c0010538060121040102cb26190908101a07013f05050711050328170a0710010613080101c020180711050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f0b080101c020100f040201c0201e0109050101c020100f040201c02018030301c030020401e01008070305010e012120071a07020186090001800181020031d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a2046050101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da2040177a0600,499) else (0x289010730a901087901c0020701b12e020807050301f10703042105020804030d090204251c09020a350505070709011709022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c00137030401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a03041a0501040611030408030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f0807083008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f090810060401c00f120f0f0503019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e1221040402290705091308070302cb0f09180f09180f03060a02550401d205051404070438050b020b0c2f0703041d040101870a0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e022032070135aa01020c0918202a08012eef039d022604012eef02da40082301860600,514))))) else (if page<70 then (if page<67 then (if page<65 then (0x22070818090f060332fa29080a0e100807035801a6011105200a18090904200b0507030503070801019f1031030501c020020501af121f030501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e01006050198070e0c040501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f01990711100f0604019107071a040602b007070a10080711300902010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020632fb0108018801b60207019f0a300807210101870800,475) else (if page<66 then (0x1c0200717040402ca1f18080a050607070a072005050710090401a8202307070709010e0902028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f3005030702dc0205018d0401cb0424050331d0281703071e060301af121f0304180217030409100f08110504281703070717060302ac22370304080f041d040402d9082003050708090729050609100f110810060402e120070907050302ca20410304100f39030412200703040b1d100106050302ca49020501d70a1a04040302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a090633050301e0031b0102070603038902081a0403050a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f030701870800,490) else (0x5b32e001cf013306080703060102070d02060204110404050304030e1f060302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c020020505051008071118070401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e06021b01a201af080a100f0704081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007036001900f09073106056001900f091820030d08030f05230305190f20030401913f0a03050707310307050504060e03042d34c0020807090f190709060302ca070612180819080f090201c31a020501bd0a160a180503019f1038030401af1120030501102908070a0603019f1e2a17010e0a01870800,521))) else (if page<68 then (0x1b718020501cf1811030501c00f02051008010612050402b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c9010602bd01061001b038030502cd010601e901061001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301c033020401b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e05042101fd020903130220051701060c0201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e010906010908022a01b61008070b031b0102070f01870d00,407) else (if page<69 then (0x2ba0503071e230602080d100f2005030117020807081807035b32e001d03304020f07032d32f901df030501af30020501f0030c0907090f070502ab1802080a0e0208071907031f090101c0300807051d0601170720050406070731030205070709190a0102ba1509011127060202a022201c040201c0350a050c07060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f010417011807010c10030503042c070232f002070509110703130a130b025b329001cf0711070e030f03090b025b32a9019d2008100b1e0804019f1e23031b010216080101c020020501d7091e010513060101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602029e1e0a0e121e06021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e050302d40e2a07050906032d32fb01c038040402c9070829040432a101df19030401c031020502d9210205073012030501cd01db02060e10019f3b070707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f301217071201870700,514) else (0xc141c03090303020401880a0001e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060134a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b07012d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e12050301b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302b00e010907090f070402bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c110304030c0c092004080703070402a5030701c107073b04040a0e02080712060401f2010701c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070133d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba05090118291f01870800,470)))) else (if page<73 then (if page<71 then (0x1e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906045b02d02eac2302d005052f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050302c9010601bf1001b0102f050402b401071001b0102807090711080102c9102f030501a201b20e310e050502c42807030d050301c038020418070804290504029c3f030e100706031f1a0303091504030e0901380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a060301bb019609111f020f10010e0a02018d0401bc04120a04100b0902308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030503020401880900,558) else (if page<72 then (0x19f1c41030401c020020501c11f1c0309050201c0201f030401db2103030608060101c020100f040301cf1810080302018c07000201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c03011030020220100202380810030140040c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050120040401890400328101d10f1003050741080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102b13f030e07030618080101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752071101880800,460) else (0x1902f302072d02df041a010306070201c0201f030401e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004030c044003012001031001030408020202063803014001021001020420020101c00b10081c050108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e03010206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c0303063807010402a606022e02052e0801030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b24040d018c0600,424))) else (if page<75 then (if page<74 then (0x1c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050102a70c102010050f070202a70c103003020c030d090101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030120010310043c03014001021001020220020101c01f110f051d06010818020101fe01091b040240010320010302040c0301040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001cf0e21040501b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e1605051f03020408121e0704019f1e2a170109060201e0031b01020708018e0800,461) else (0x206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100305029107090f04042f8502e3100305071910080201c03f0505080f06020e2908030213090f080140010320020e0301050407200a1a0602030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f30030223060202d9170a1e04021018020230bc02be12030732fa0a0806020f2007032f8502f32708040330200410040201fb04030d040240010320010301c0201908040202d92117030302d908180810050301bf1001c0171805041001b01028070907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c01900700,450)) else (if page<76 then (0x2a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040202cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020402dc070920040101f0030c091b1d1f070140010310021e030140010310041c030101ff090310251b0601319802c927030308040321031806022fd81b4f01fd020903090c20130b0201e130be02e80f020f06027901e702080e0502400103019d31f62a0303100103019d32970908040233c907181819050331c401c02e0a071801910700,417) else (0x105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a38060201bd061d031b0503241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e030402d61d02010912010504090102b70318071105030f02ab041404060b032d090201b70c1d180403100f1907030607070202cb28170321040301960800600101080102044002012801012401011e01011001013808020140010304020603013c0102380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e1001940700,429)))))) else (if page<90 then (if page<83 then (if page<80 then (if page<78 then (0x2bc1d020301e107070119050301e107111038050202bd10080729050201e1030c1504030d28080202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d9210e030302d928020402b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f03020401980700200102080102024002011030020103c010020133b518080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e3001960b00,439) else (if page<79 then (0x2b2010602ae010602aa010602a7010602a33c0205029e241d02010918070102b20241050902120701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c0301338e180202338e0612030231f302b007071811060220010308010301b53393020402af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060120010201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a2003022018020202a8021e1d0a0e030801990900,403) else (0x202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b3010602a7010602a31c02011130060102b2024101041d060102b73c02010918019a0700,422))) else (if page<81 then (0x21171803024e01fd3f051305025b01f62eea370c641801a80f30090f0c021a02b118270404018b01c31c2011070901a008001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128060101ff0504152022060102ea2102023e022003014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c060102b41c03080927060140010204200201100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c0328280d03070102b23c0201041802019d0800,422) else (if page<82 then (0x2c03d020302cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090102b81138030301c0012f010707060201c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c03011c02f1020220080202040438030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f03020408300701018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507060202b0070809070504081a061001a00c00,462) else (0x1c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e0202380103080802023801030806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e040434a30e01050616180807090201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b4450301a50400,380)))) else (if page<86 then (if page<84 then (0x2ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090502437c01b7092702070f080102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e0201291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f041908020289180705140502328801cb0806012f060301e130be02e8030401cf29110303080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a0707070901010e091819080602400103100206030140010310040401a90400,434) else (if page<85 then (0xc04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a17101010060102e3010402e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e06012e30c1028a0228050234e301032d34b8020333e0010310010334b109202001a90500,412) else (0x1f00f0c1804190601030c0903090c0c1408010503050410080f07020c091305030c0602040809100b040811080132ef0f050718040c0d0801030c0903090c140702030c090304141107025b34a1030c0c090c070d0c0a0101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b050230100401ad0400,438))) else (if page<88 then (if page<87 then (0x1fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202041c02020818200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb30070904010206080301020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a0b060206080a0f0820060101f00f0504191f060101f00f03061b050201f3010601f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f09031605035b32b101f00f091801021d09017601f0060903061f070201f00f0a18061901b00700,445) else (0x2b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a050201ff11010609170a0701083802023e010302a607031502190208080101fe0105011b05030501050c070320070201fe01061c021d060201fe01051c0719060201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917060302b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f80711102001b60600,501)) else (if page<89 then (0x1ff040d0b0520060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc03180414050201fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f85010201f72eac039003010202400301040103022020030102f520080e04013c0402010402020101fc0102110729060201fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f807030202013908012501f803040701020235090101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c9010601c1010601a90702055b31cf01f80106110e022001b80a00,500) else (0x20602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c010701f808090e0217060101fc0311130414060101ff04081014050201ff0c1c080c050131d101f80708171108070101f50a161a0601c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc031404092001bc0700,430))))) else (if page<96 then (if page<93 then (if page<91 then (0x1b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e0208030110100202100e020218010308080202080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c01c10400,332) else (if page<92 then (0x2001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac0718030333e801045b33e6070110050120010308020e030120010308040c01c90400,348) else (0x2a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f80601111001d60600080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b004031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041806016b01e01f0302040801d008000e0220030110010302081803011e0210030120040c01cf0400,341))) else (if page<94 then (0x2d34bb020201e333e10202338901022d358b020334b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c01021e020403011e0102020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120040202020204030133d018020302b7010502ac0711070101d90600,358) else (if page<95 then (0x2840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601025b01032d34bd02025b34bb0201e40400,304) else (0x1e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d0200028802890200,280)))) else (if page<99 then (if page<97 then (0x1bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ca010101c6010101c1010101be02c7020001d0010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e802a90200,280) else (if page<98 then (0x18702fd0200019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f10200019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c002d10200,282) else (0x7b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019a01010195010101910101018e038f020001a40101019c01010197010101940101018f038d020001a8010101a4010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c02fd0200,279))) else (if page<101 then (if page<100 then (0x6001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f03a10200,227) else (0x2c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006303cd0200,218)) else (if page<102 then (0x2d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f03f90200,267) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002d36d102002d01012b36cf02005b36cd0200,38)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6536 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6536, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨6536,0xd63e9b849410107083241820a904381e406e031,27,0x1340586046c0b34171884f86281bd82914541097a27283bf0cb019632b60661c7d0967914903ea077e96771dbe59e0b3d0bb8⟩,
⟨271,0xd3709281c20c1050021c06e020,36,0x1674151458f810f12fe26ac78a198814901c2051a000d1f5631f4cb88efe1994217c46a9973330e3ea0b3d0b3f1f423bf4cb8196c32cc1d90b3b8edf2cf059e43b18bb8⟩,
⟨271,0x69b84940e1060828010e020,34,0x50a166721a6477c74f0ea11d1e28a408798d7327863d4c65949b23924508819085f18fa235466519660ec81d88cb88efe2cf059dc61315b00ec62ee077e0edf⟩,
⟨296,0x69bb3a024a07083041500a103480dc040005,45,0xc33107200706b68411025024d014b1982053c2600c0c185a2f9c65d0048011c0d5c15acbee17db330e01ac34f85c70da007580eb847132be4a183b01459022e5008cb01963146865c0cb601db2728509495b8bb8⟩,
⟨470,0x69b81c20c1054028408203701880a4040005,22,0x8d82b40d9c11002c1195e088e10f0236086e096a26004c69425022e500851a007532c0658c95b9394⟩,
⟨1890,0x1a6ece883e01c20c105402840f006902080dc060005,32,0x88e036002508e10a52203c0c502ec300666087a49987117e33247b88f741ee64a1808b9402146865c0cb601db284a060803a885f32c0658c95b9394⟩,
⟨1891,0x19a4070827013009003901840820300148080030005,5,0x3a0b26171808b8075⟩,
⟨164,0x6f5b591a6ece883f81f20f107403841920c105081d00e4066030811008203701800a4040005,18,0x3570447025e02900838a4817fc3e9c60c9287022e5b243b19402256e6580cb19394⟩,
⟨74,0x1b4ed6469bb3a20f907883841920c105081c80d2066032818408203701800a4040005,26,0x345004a06b8013029497de01481d8c0408efc022e500851a007532c0658c9ca0ec3188056347679286256e3064b6496bc⟩,
⟨74,0x1baad3709281c20c1054021c06e020,65,0x14201d085ca0b9216922d2255d0adc10c8205a477c8bb18f331d25600ca0193e327a64ccc8e99182bac3d8cae28e8f009456348bd0ecb1d9e3184b6496bc1db83cd863e9982118822a87a5197428c83bf060d0c1918384a18cb8196c03b64e50a1292b732e245283b101d610be04a03b01459021e3b7c5dc000d⟩,
⟨76,0x66e82381180708278138098048018408203701800a4040005,15,0x149c35707630b260d70367017d0102045ccb00a3432e065b00ed8182⟩,
⟨74,0xd3709281c20c1054021c06e020,41,0xd931b46386005f051c0b2610f0171880905c204c4ae28e8f009806580c5181a30065facbef19870094075803a818210be04a076f92b7284a1d80a2c81172804043c006939432c0658c51a0bb8⟩,
⟨76,0x1a6e12503841820b604380dc062020,27,0x1d942360f14098e25fc2950edf1832045ca01139432c0658c0eb99871ee653c8025076028b24a1895b800d1468043c4c68bb8⟩,
⟨164,0x37afa6e070830414204101b80c4040018,12,0x9081b382c9859a0b8e10f09ca196032c64adca011425⟩,
⟨263,0x6c8b58f9ba08e046013c09c04c024009203801b8080032005,15,0x1a7c36700a30ad635f823602b40c260d7809d01580670020408b9960⟩,
⟨296,0x66e823009e04c02400b003801b8080032005,3,0x11b00bc80b0⟩,
⟨76,0xd3709281c20c104380dc062020,43,0x2844bf84d01e4845786f60128293631f408380a42284013077e0edf32c6500860c97b01ee465c0cb601db27285094bef17eb03ae661c7b99286256e003451a0bb832e265d87ba14f200941d80a2c810f⟩,
⟨164,0x6f5f4dd9d1cbb02400d204901d00c004001f00a0044018005,9,0x18311c200682088c33052c00c41a197d1⟩,
⟨303,0x37afa6ece887c02000f1070832416e0b003c01a409004101f00f007403701800a004001f00a0044018005,17,0x51c00e620203f982960806104447080ed1e0e3c08acb15952d783bf051a17d1⟩,
⟨164,0xd3709281c20c104380dc040018,61,0x8e1082203b80500ee21ada3c900979936293631f405211422b8a3a3c7090b5d017c024024206ae0d9c16582c985c60b8e10f077e0edf1832045ca01196032c6236c7b9197032d8076c9ca14252fa25facc0d01d7330e3dcc94312b7001a28d05dc197132ec3dd0a79004a0ec05164087804c⟩,
⟨161,0xd3709281c20c104380dc040010,74,0x1fc841e0cf234ec1cf03a711c25adc035016e1c8c1bfc15a0ee218102d7436706ae0b0424e8caf00a1088e11b008b99602fe060680eb95c51d1e01fc792115e31a0455c60d19822f6031f408397eb32e265d877e0edf183237b009400a42fbc28d07b90f7432e065b00ed8bb80098661c7b994f200941d80a2c9286256e4e50a01196301020034a12810f⟩,
⟨74,0x69b84940e1060821c06e020,50,0x38c8d6d0d9c1bf805700b601423c908af18d022ae37b063e8128020e0290026198232e26068bf597de1ee43d24bd81976330e3dd07b994f2009465c0cb601db14684e500068efc1dbe658ca011425183430645dc1286256e1d80a2c810f⟩,
⟨76,0x19d0070828413c09c04c02400f0070034818408203b0188080028005,10,0x41c815b30b25f68bf384b50b8e0420238995f⟩,
⟨161,0x1baad3709281c20c1054021c062020,64,0xb14046c50a0132228c57a46200ec11d9e3ae076e0c7d31b865c4cc115c732ec65d04550f7328c82680cbf0efc1834306460e1287250c51844cd098d124c2890cb8196c32cc10f022386ce0880657823604b510be01304c90e8f1452012808b99600ec05164a1294021dbe00349ca196313004adc0878bb8⟩,
⟨76,0xd3709281c20c1054021c062020,35,0x376828381252fd6661c05084400d9c6578223843c08d812d442f804c1324260076f92b7284a1d80a2c81172804043c006939432c0658c7478a29009425f04c58bb8⟩,
⟨161,0x34dc11c0708304142041018807c030005,9,0xbd0b26166821e139432c0658c95b9402⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨76,0x69b84940e1060821c062020,64,0x1a1a1d4009689a519fc18bc7920f5822d04578c7a91790ddc526c8ea8d2822ae40c863e815b014265c0bdb9982228465b03670f71144865980be99710468615cbf597de32ec65e4cc38f741ee653c8026099a2728003477e0edf32c65008a128c1a18322ee094312b70ec05164a308e9a1d1e28a4025010f⟩,
⟨161,0x69b81c20c105402840c20410180080030005,19,0x149ccb80763112a0608cb6085f091a1ab8caf85930b8e10f095b811728044e50cb01963⟩,
⟨36,0xce809984940e1054028413809804801e00d20300100064028005,23,0x20e426f84eb007412187a5185b32e00090cb60090091a1ab8cc3806b0d3e657811a047132be3a3c3008bb8⟩,
⟨58,0xdd569b41c20d8068030417c0b805b82c014208703c01a406c029,27,0x63cc8ef994013e25758af4917a1d9e3b7063e98dc32e26608ae388d332ec65d04550f7328c865f877e1459250c4adccb8196c⟩,
⟨164,0xa0047010005c02080e006002000f807402e005,4,0xae21c340b106ae⟩,
⟨36,0x69b84940e106082a010e020,47,0xc434f044701481b443670d5e1bc237680be82b400826068bf597de2fa2661c01d007510be2890cb300240c02028476f92b7284a306860c8c1c17701d80a2c8117280400349ca196032c6518474d0e8f14520128087804c⟩,
⟨58,0x34dd9d107083601820a9050821c0f006102080c0040018,35,0x3206940d6118fa02f80bd86ae017a164c2e3043c32c0306860c8e9a2fa265c4cbb0f740d9c05f4bf59394001a5008bef19871ee653c894312b732c65094cb61966⟩,
⟨36,0x34dc24a070830410e020,65,0xd0d0ea004b46a08bf919fc18bc7920f5822d04578c7a91790ddc526c8ea8d2822ae40c863e815b007465c0bdb9982228465b03670f71144865980be99710468615cbf597de32ec65e4cc38f741ee653c8012004c1d3451847478a2900941d809430c1918345094a011459256e043ccb19394001a2ee077e0edf⟩,
⟨58,0x69bf34810007883a01c20c9058028013009104381e40c204101b808003a018,22,0x52a0dec25a04068c9a98f23142627c81d012219fe1aec0b8000d2fd6661ccbf197632e265b8976902c⟩,
⟨74,0x35921f0078834016c0b004001e40d206102c010407c037,11,0x565c52a8a5414863bf0bd9181030f2661ccbf1976⟩,
⟨76,0x69bc3220f106802d816009104382000f2069030810407c037,12,0x1c0e42c06e90dec009464d4c5118a12f6465c4cb70ef2⟩,
⟨58,0x69bf37410007883841600a004c024410e08003c81a40c204101f00dc040018,42,0x20799351d823c0866792b3076a37486f603f80ea01bb868a06ce1a0633fc1f81045085c34f083b903820803f88026059300742aa07518efc2fe0615ccc3997e32ec65c4cb705c725da40b07791960⟩,
⟨76,0x69bc1c20d906482dc10007901e00e006e005,15,0x3ad856501d31b4c36584ea16c02d8437b0c3c998732fc65d8cb8996e⟩,
⟨161,0x9281c20c1054028012208701b80c4040018,44,0x288854b87f018f131e0423c84b1935312e628895992b21c740130ae28e8f1cfc00e8816085d25da3bc84668efe1ee845289ca000d1df83b7ccbb17b2138026684be098d13162ee0554998332de65c4cb70024⟩,
⟨161,0x4940e1060828012208701b80c4040018,33,0xfcf23b45b00827915e211a4bb477911972076632cc7a98ed1dfc3dd0800102b21484b28a7914ec01423bf076f99762f642700554998332de65c4cb70024⟩,
⟨164,0x1a6f070836416c08003c81a407c03c01c00dc064005,15,0x74c75b0d9614865b00b610dec302061e4cc3997e32ec65c4cb70ef2⟩,
⟨263,0xd6489282000f107083601920c1050027c10e079030816006e031,23,0x40c0c5f143a202050b4c9b0a551d9c01285218edf302061e4cc3997e32ec27004cd098d17705af05540ea3⟩,
⟨263,0x6b2449410007883841b00c9060828013e08703c818406e03201880b8050018,23,0x5fe8bea824d1020091c3f5055c1bc8041c37b0010001a3b7c6e59810330e65f8cbb097c131a2ee05540ea3⟩,
⟨271,0x1a6f08003c41b00d005b02c010e08003c81a40c205802080f8070037,23,0x3d5ca52103115b45e48808117a1d8664cc52a8ece1d6c01285218efc302061e4cc3997e32ec65c4cb70ef2⟩,
⟨263,0x69bf37424a07883841820a004381e40c203b01b80c4030011,52,0x1f0561c6200f9201583ad83220fa11020271032d0b180fd437706af0dda1ba4379008786ce020e02905540ea3001a3bf0bf59810306c661ccbf1976138026684be098d13162aa4cc1996f32e265b82e39394119a5af07790edf32c012f05dc09d1⟩,
⟨283,0x1a6fcd204001e20e1058027013008003c81a40b004101e00ec0700370100060022005,21,0x15782af45bdc5e90ebd011602402948593022e3bf07a3998332de5faccc3997e32ec65c4cb70ef2⟩,
⟨293,0xd6484001b00d006082e016e0b0050027c13a060,6,0xc73992028883984a159408⟩,
⟨303,0xd6483c41d00e106483041780b805b82800f206602c010406e031,8,0x28865e48aea0a551d9c65d84e0099a⟩,
⟨283,0x69bf3480f107083041700b705001e40d205802080ec06e0310100060022005,26,0xabc80ac17a43af4760012f2810046c9ca0efc1e8e5faccc3997e32ec27004cd097c13162aa4cc1996f32e265b8b5e0ef2⟩,
⟨303,0x6b242000e106c03401820b70580280100079030016c076037,9,0xe6d1f423ea051d0a3b2f64661ccbf1976⟩,
⟨306,0x46010007883a01ca0d80680324160087,5,0x169c2b2a45d8c9b18f5⟩,
⟨161,0x4940e106082a014008701b80c4040018,61,0x157901583e8458f8b5b1f505104c7381321da63af475b01d31b1804bca040593017e379008d804c2b8a3a3c73f010713a2131423605c632c02174b5e0ef2119a3bf87ba114a001a3bf076f97eb3118661ccbf1976138026684be098d13162ee0554998332de65c4cb7002432be171c9ca00a1⟩,
⟨263,0xd3789281c20c1054821c06e031,30,0x747804a2b8a01306f6115e326c5328b5e0ef21dfc3dd0a7914ec001a3bf076f99762f6427004cd097c131a262c5dc0aa9330665bccb8996e⟩,
⟨164,0x1a6f08003c41c20b004382000f2069030810407c03c01c00dc040019,20,0x15b415f84ed00a4021e13ec554062d1d465f78c3c998732fc65d8cb8996e02240034b5e0ef2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨283,0x35939ba08003601a00c105c02dc1600a004c0240100079030016007803801b8080032005,19,0xea034f0d8c024a04e0236006a0250275005902c32fbc5facc3c998732fc65d80891960⟩,
⟨381,0x1ac9cbb84001d00e106c03401920c105c02dc1500a004381800b603e01d00e006e0310140080038019,28,0x2888639c4890e3a08420d401fa82b40b041b3842f01252810657c34f195e27285ec8bef17f0330e65f8cbb09c002240034cb0085d⟩,
⟨161,0x12503841820a004380dc062020,52,0x24a1a7c0ef995f098a11b00be812f075002543158de302360130ae28e8f1cfc029042e96bc1de4233430801121dfc3dd0050914a020e2aa49ca000d1df83b7ccb8196d330665bcbef17eb330e65f8cbb197132dc00904e0099a12f826344c58bb8⟩,
⟨164,0x34df9a212502600f2061,11,0x18405fe05c717705f78cc3997e32ec65c4cb70f7e⟩,
⟨303,0xd37e7442000e106c82c015009804382000f20690308104070018,41,0x85922d858c8c9995872b1450187d0917a043c164c7670eb619fe05c476a8f570426369856f8d961c0e3a7cb6016c22d8a37b00068efc330e65f8cbb16bc1de65ec8cb8996e1de4658042e88cd⟩,
⟨381,0x1ac9cd203e0138098030816008203c010007c030005,11,0x27029b8166074c1aec2c981172fd6661ccbf1976⟩,
⟨381,0x12503841820a8050024410e07902c00c4040018,51,0x6288c7a908f23be21648bd15cc2ab85104a2212af281005f4acb1935325e1b3884a12b3256441f8816000d1df8262c7bf16bc1de4658042e95c8104e2334097995f014859dc77997b232e265b87478a29014225f04cd09c000483b7c5dc1394⟩,
⟨470,0x34de0f107403841b00c906082f016e0b0050027c10e036,15,0x28508a317852efa04c8c6b98e731c45110a2190cf285659dcb5e15c8⟩,
⟨471,0x1a6fcdd08c02000f107403601a00c9058027813009004382000c203e01d808003e018,21,0x3f8083419c03798d3c1f505c0878397842efa565809919362f645fc0c46198732fc65d8cb8996e⟩,
⟨564,0xd4ee7443e01c008003c41d00d006082e015a0a805001e40c205802080c4050011,11,0x33fc5e30bd32a9812b0aca997e32ec65c44e0099a⟩,
⟨737,0xd37e6903f8100078838413a09804001e40c80580208060022005,13,0xac28302f4875e8f47330665bcbf5998732fc65d8cb8996e⟩,
⟨1039,0x1bab0db02e016e0a604001d00bc03e01e00ec070036012008003e014,9,0x58a13d015304eb09db0a0c1470bf81987⟩,
⟨381,0x9281c20c1054028010e07902c00c4040018,70,0x58a8d8c1e0e0458a51040f1eae45188bd0ada2efa3b0c3f20ecb05c26528c99193104681bcc4160fa82ac65104a2218e731b8075c36701d6098a5020236012402fa003477e18793118661ccbf1976131a262cb5e0ef22b90209c2e3196010ba2334097995f014859dc77997b232e265b87478a29014225f04cd09c000483b7c5dc1394⟩,
⟨564,0x1a6f07883a01c20da06c03241820b70580280122087,20,0x288854b87f0108f31e263c0c4b98a2326a407085812b3256440b0bd9197132dc59dcb5e15c8⟩,
⟨381,0x4940e106082a014008703c80c4040018,65,0x549003431003f212fd07a80cf875e864507f062e0c591579015819680eb8fa10d9c2c6059281d6098a502023601240468381c6ee0dd202fa04bc2e3000d1df8660ccb797eb2fe0661ccbf1976138026684be098d177059dcb5e0ef32f6465c4cb70ef232c02174413995f01483a3c5149394119a3b7c01200a1⟩,
⟨471,0x1a6f08003841b20b805b82c010e08003c81a40c203c01c00d8040019,38,0xc6e0a12326c4518ac48ece19fe276c7d08ed51eae084c09c0da60a702b7c6cb0e072d805b08b628efc1de43bccbd900770586162827d862d02240034bef198732fc65d8cb8996e⟩,
⟨830,0x69bc46010007883a01b00d006482c0110087,5,0x117a2efa477c09918f5⟩,
⟨1039,0x69bc3e010007883a01a00c905802b40c2041,13,0xcff178c3af4aa615542a7a5654cc1996f32fc65d8cb8996e⟩,
⟨381,0x24a07083041500a004381e4062020,61,0xd140a6e33fc703901a203863c8c99840f10b2558cae6144431ce0cf80eb94080d3c11b003b835006c402c8161862d0c2004480be95c8104e658042e8081001a3bf0bef198732fc65d84e0099a12f8262c5dc0f7e119a59dcb5e0ef32f6465c4cb70ef21dbe657c0520e8f145202840121394⟩,
⟨161,0x12503841820a004381e4062020,42,0x7d0821e2b123ad867f8ed50426369856f8d961c0e5b00b6116c51bd84578c9b14ca29d805f4b3b8ef31de4003477e0edf330665bcbd9198732fc65d8cb8996e004827004cd097c17703a3c51480a1⟩,
⟨381,0x1ac907c8384182087,2,0x8a514f2⟩,
⟨1088,0x35939a407083041420790308104040005,13,0x44706c402c8316812427280204bef198732fc65d895b9402⟩,
⟨1158,0xdebe7473740e106082a014204101b80c4040018,10,0x24206ce098a164c2e3843c27285008a129960⟩,
⟨481,0x1ac9d6389281f00e106082a014206901880a0040005,31,0x1b38057069f088e0ea004a862b1bc604a024315c5145207847478440022e658042e93942fbc5faccc3997e1ee865d84be098b17704adca011425⟩,
⟨161,0x4940e1060821c062020,31,0x4578ab88a292994532408381e11838306c60d00a1138000345dc0efc32e065b4cc1996f2f6423347790f7432ec59dc77f017d1dbe65c4cb70024⟩,
⟨263,0xd37e6eb34610007883841b00b0050021c0f20690308160082037,31,0x4fbc80e1452224c40c0c79191e317864ccacc159728743ea03670a480dc62d9452a010f1df85ec8cbf197632e265b8b5e0ef215d82fec5540ea3⟩,
⟨58,0x69bf3759a308003c41c20d8058028013009104381e40d206102080dc040018,17,0x1045232c1b38c5106e3216040b001d17b232e265b8b5e0ef217f6381c6e90107⟩,
⟨271,0xd9188c02000f207883a01b00d006482c010e08003b0178082037,11,0x2d505240fa82f083c1cacb0132326c6230cc3997e⟩,
⟨481,0x6eaf3a223107883841820be05802a014009f04e823810e04101f80e806e028,12,0x249c55bc8688859224e49144858fa8102c292049198be⟩,
⟨1158,0x674428013605b02a010007602080f807003701800a004000f,7,0x108040b07ea11fc276038686fe⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨58,0x9281c20c105802a014008703080dc040018,52,0xd9c07843718b65090c043c21700a008d800e82c981671bb835786e90de4020e04bc0068efc2f645f44bf598102cee5af077f0ef215d8657c05206fe17f62ee0050981a330e65f85540ea30b8c658042e88cd1ee805f4cbb197132dc3b7c0121394⟩,
⟨481,0xd3784001fa0f807883841b80d906482ec10006102c00e006e005,28,0x2eb25e48b7b8ece19fe2a4c5458f570426369856f8d9614fe381c75016c02d845b14cb8196d2f6465f4cc3997e1ee865d8cb8996e⟩,
⟨1165,0x1a6fcd208c02000fd078838417c0bc05d827413008003c81a40b004101b8060022005,21,0x16551eae58d0bc90ada14aa5df47618ec02c840b84caa194e30f2661ccbf197632e265b85761419⟩,
⟨1196,0xe406781d00d8068032417c0bb050027c13a087,5,0x11df205a449486013cb⟩,
⟨1165,0x19ba12503841820bb058828010e06102c00dc040018,56,0x206252908ef8f572f2445e856d0a551d9c2d08521870d0dc61b3825618be091a0784c79141924f2295077e1810303461e4cc3997e2cee5af077900a115d802905fd8f7432ec2aa07518c20184255000920bb8001a11b096c0efe02fa3b7ccb8996e00481718cb01394⟩,
⟨58,0x4940e106082a014008703080dc040018,60,0x20360d40c5f029e224e02447d408160d9c292049186e3090c02807038d5e1ba437906f6048d10b211b009215612a804b60610803a0b8c003477e17b22fa26040b5e0efe1de42bb0cb0085d119a3b7ccaf80a427281bf85fd8f7402fa2ee0050981a330e65f8cbb197132dc00905540ea3⟩,
⟨1158,0x1a6fcdd668c2000f107083701780b0050021c0f20690308160082037,23,0x563cbc217541eae295456f8edd1c0e5df475016c52af2041c77e19762f645af07790aec17f62950cb8996e⟩,
⟨58,0x24a07083041500a0043818406e020,59,0x58f08bd18ba2e685ca08ef84ac20380784c79085924f25584aa00c21090c1a781d7046c00d40d40b25836201640b0c52a01280c5a1840089003a0102003477e17b22fbc5faccc3997e2cee5af077f0ef215d8658042e88cd1dbe2fec5dc195f01483dd00be997632e265b80121394⟩,
⟨481,0xd3789281c20d806082dc1600a0048821c0c2036,30,0x4f915cc1eae54907ef119615be103cc510e07326a636c19f0234256640b077e16772d783bf87790edf15d82fec7ba017d32ec65c4cb70bb8⟩,
⟨564,0x69bc46010007883a01b00d006482c010e061018008003e011,15,0x34f006417022efa13b4acb0132326c0034be8998732fc65d8cb8996e⟩,
⟨564,0x4940e106082c01500a00438184040018,53,0x14060e2a33fc27300ca10b22448ab195cc16ca5110c7382340da21b380eb140808d804900f0812f0b8c003477e17d13034661ccbf16772d783bf877900a115d8658042e8bfb17702178ae408270074233476f995f01483dd00be997632e265b80121394⟩,
⟨471,0x34df9d108003c41c20d905c02c015009d04381e40d206102080d8040019,33,0x163210b2561ca03093119fe3e8440b0213167e23f85a10b0a1b2c075c74f96c02d845b140068efc330e65f8cbb197132dc5af07790aec17f6209c466862d⟩,
⟨470,0x24a07083041600a8050021c0c2020,58,0x8a30fd42efa5550abc941910b22528ab195cc28825110c7381d6067c075ca04069e0b1411b01a804fb06c402c8161862d0c20044811a0081001a3bf0bef198732fc59dcb5e0efe1de402845760bb832c02174ae408270074233476f995f01483dd00be997632e265b80121394⟩,
⟨471,0x1a6f07883841b20be05c02dc1640b105702b014009d048021c1000790348184070036,22,0x7d09278043c636475b0a051daa3d5c56f8d961c0e5b00b6116c51bd80034cc3997e32ec65c4cb70ef2⟩,
⟨564,0x34df9a411804001e20e105f02e016e0b205882b81580a004e826012008704001e40d205802080d8060018,25,0x127812946364bc90a1f227e3d5c8a30ada2efa3b0c76582e1329c0034c3c998732fc65d8cb8996e1de42bb023605c6⟩,
⟨564,0x334824a070830416e0b2058828010e06102c00d8040018,34,0x50212791c0e2f7c56f8f57140a637011a0efc2cee5af077900a103ae04909ca000d2ac2550096c0c212b902fec5760bb81dfc3dd00be997632e265b80120edf⟩,
⟨564,0x19ba12503841820bb05b82c414008703080d8040018,55,0x34f0b82041a2e0c449c7810fa817e22fac7d09278326662ec50200a01c0e35786ed0dd21bc608d00eb846c024817189ca000d1df85f44c42998732fc59dcb5e0ef201422bb0cb00ea317f63dd0cbb15c818422ee096c15402ac23bf80be8edf32e265b801215b8⟩,
⟨1039,0x34de23007c03a01c20d806803241100870308160088014,13,0xd140a6e33fc703901a203663d4bd9198732fc65d8cb8996e⟩,
⟨58,0x12503841820a8050021c0c2020,58,0xc79127923be2f7c8a38f5714222814c6e040f03ae1a782c5046c00ee0d4027d836201640b0c3168112046856e042c95612a804b6061081d62b90209c01d195f17f602909ca0081001a3bf0bef198732fc5af077f0ef215d82ee0cb0085d119a3dd00be997632e265b876f8024⟩,
⟨470,0x9281c20c105802a01400910438200040018,51,0x5110c7395cc215c2164bbe96f72aa855e4a0c89311f42205859f88fe0e1a4aaca0406e30b2c1b3883f0efc2cee5af077f0ef215d821744668f7402fa3b7c73f15c532be171c9ca06fe14523a3c01d0bb801426068cc3997e32ec65c4cb70024⟩,
⟨471,0xd37e6904ce10007883a01c20d906482c013008003c8104030005,30,0xac797842ea05d50abc94151eae29547d0859315b42b2859f86ae168a2d0802616c51bd85ec8c3c998732fc65d8cb8996e2d782bb051495c5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨564,0x19ba12503841b00c104e021c1000600190080030011,41,0x7302fc0a7469e039f017c02403570e440dec164c2cb0117272800347a38dcb2fa25facb3b96bc1dfc3bc876f8aec1ee805f4cb015c50dfc28a47478bb801426068cc3997e32ec65c4cb70024⟩,
⟨1039,0x19ba12503841820b0050021c10006002c0080030011,41,0xe6d14aa3e845650b3f16841c3437186ce024a08d04ea17b2303461e4cc3997e2d7802845760e7e145257142e381d71d1e6580b3b8ef21dfc3dd00be997632e265b80120efc1dbe2ee00069394⟩,
⟨470,0x4940e106082c01500a00438200040018,55,0x5550a971595288864d0c73991e3238648073b80ac1f422cfc38686e30d9c0494a040593017e103c0eb846c03ac003477e17eb3034661ccbf16772d783bf877900a115d82ee073f0a292b8a3a3c01d05c70b8c658042e88cd1ee805f4cbb197132dc3b7c0121394⟩,
⟨471,0x1bab12504001e40f107403401820b80580280102079,10,0xa2218e52c9656607d08fa8181630307bd8bb8⟩,
⟨1039,0x69bc4ce0e106c832410007901c0080032005,16,0x15b416245a104fb009837b0bef1879330e65f8cbb197132dc28a4ae28112⟩,
⟨283,0x1ac9cdd04001b00d006082e016e0b0050026012008003c81800b004101b8080032005,13,0x69e08d81ab809280b2023604a0bef198732fc65d85761960⟩,
⟨1158,0x19770a0047015009c040016c08203701800a0040005,6,0xb3995f0d3c6578cb0085d⟩,
⟨271,0x24a07083041600a8050027010e020,56,0x21e639c6a38fa8288834f0736964b1c8850ac16080b600d611b02430f472fd61bf8050981a330e04486f2062b0236103c57606102b8a28a4747885d119a2ee0006939432e065b40eb01d71cfc00e8b5e0ef22cee3bf87ba197e32ec5ec877e0edf02fa65c4cb70024⟩,
⟨1165,0x19d1cbb850026c11e054027813008003b016c08203801b80c0050020,13,0x420102c155447f09d807ea1c3437186ce0b04657842e86fe⟩,
⟨271,0x12503841820b0054028010e020,67,0x34f0255916e102c64d0c7908fe323c6474c8d870d1cee3ea02c2057c283239b415a02c100d611b024681df024a043c3158de40236103c308011203ac1bf80eb9394001a3bf0cb8196d2f645f78bf818103034661ccbf16772d783bf877900a115d82ee042e88cd1ee805f4cbb197132dc3b7c0120e7e14525714747803a⟩,
⟨283,0xd37e6904940e106c830416e0b1043820006e018,31,0x57688bd127914aa3b387d0859315942cfc3570b42009837b09ca000d1df861e4cc3997e1de42bb07ba197617704b60aa00efe02fa3b7ccb8996e⟩,
⟨470,0x34df9a412503f41c20c1058828013a08704001800b0018,38,0xaed117a14aa5df4760164205c26528c8e0e77015849e40068efc2fd6661ccbf16772d783bc87ba197618402ee0aa0046c0b8c4e5096c0efe02fa3b7ccb8996e023657145148e8f⟩,
⟨470,0xcdd09281c20c1058828010e0800300160040018,32,0xe1a292859f8bdf1f42075811a09d4303461e4cc3997e01422bb07ba1976177011b02e3139425b03bf80be8edf32e265b808d95c514523a3ccb00024⟩,
⟨564,0x19ba12503f41c20c105d82c41400870400180040018,68,0x340fc01a805422406477c38687e422de45e83718ebd2efa1b38b2104ac329462e0c5f0c44323864808bb0e7731e4636405612791df8660ccb7981a2cee5af077900a115d83dd073f0c20184255002e395b8023657145148e8f0b2602fc0eb046c0b8c4b6077f017d1dbe00345dc17eb330e65f8cbb197132dc0090cb01394⟩,
⟨283,0xcdd09281c20c105d82c41400870400180040018,44,0x317c64808938e610d9c1b8c3868b3f1f421c1c11a0593017e075808d800d2fd66068cc3997e2cee5af077900a115d83dd0cbb0a292b8a3a3c6108bb80b8e11b02e3196027284b6077f017d1dbe65c4cb70024⟩,
⟨470,0xd6484001fe0fd07883841b80d906482f81780b705702b0140060,14,0x9f1963c329e4ee4c8e191b324039e8ba816c02d845b14bd916bc⟩,
⟨283,0x12503841820a8050021c040018,52,0x2b965950ca5194f2e446470c8d8e6e1ce2075805616341f423ea06058c0c02362164236195f0b8c171c9ca000d2f645faccc3997e2cee5af0779196010ba23347ba19762b8a3a3c01d0c2018422ee096c15402ac2043c77f017d1dbe65c4cb70024⟩,
⟨470,0x6b2758f97707c02dc15009c040010406e0300140080032005,16,0x27027506c6062b0d5c121834f17eb303461e4cc3997e1ee865d8cb0085d⟩,
⟨564,0x24a07083041500a004e021c100020,75,0x636c8638cf01d9c3ea0b7916f7095412ac67f95b8102c02481f8085911fc0a74caf870d1a781a7c70385840af8391086780bf0c560ad016080b6016401ac23601d61e8e65c0cb697d12fbc5facb3b96bc10ba233473f15c518424b60aa01561021e3bf808906fe14520284c0d198732fc103c08d8e8f00742bb05dc0ef21dbe3dd00be997632e265b8012000d⟩,
⟨737,0x13385e028011804001e40b00410180080032014,7,0x2d083868ada0b08162427d8aec⟩,
⟨1165,0x1ac9cbb84001d00d8068032417c0ae05602a014009d04c021c100076030016c08203801b80c0050020,16,0x95863c8c5f191d32403984246885932be6578bf818103034661ccbf1976⟩,
⟨271,0x12503841820a8050021c100020,75,0x480caf0177d07e04ce4b2115b8003440c4622194a2b4262e03f1901c22ec6470c90070d31e4636473b85840b1449e4a0c82b4058201ac236048d1c0e18ac6f202e10468103c9ca0efc32e065b4bef181a30f2661ccbf08cd2cee5af077900a115d83dd0cbb0e7e14525714747803a184030845dc12d82a8055840878efe02fa3b7ccb8996e0048044808d800d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨58,0x9281c20c1054028010e020,28,0xafe147027d83631bca2d00776010f0224046cae28a291d1e00e8040800d1dbe5f78cc3997e15d83dd00be997632e265b80120bb8⟩,
⟨271,0x9281c20c1054021c040018,46,0xaed117a2efa64ccabc15891f423ea00458090181630305a005930b3010f09ca0efc2fd66068cc3997e1de459dc77f00a12804306460d8a292b8a3a3c220003a32c021744668edf1ee805f4cbb197132dc00905dc000d⟩,
⟨58,0x4940e106082a010e020,37,0x46c016c075837f0de50250043cae28a291d1e1100a129402256e00e8cb0085d272800347a3997032da5f78c0d198732fc233476f80a115d83dd00be997632e265b80120bb8⟩,
⟨182,0x69bc43a1f00e407102000f107403841a80c9058022010e0790330160082030,13,0x158912944058bc90ecb1d9c3ad8cbb17b232e265b8acb16bc⟩,
⟨36,0x24a070830410e020,37,0x178a17be3af476a8ec0016c5b006f6159522bc64d8c7a98ed3196532880214da206453b001d00a12d7859dc7790efe1ee805f4bd91976330665c4cb7996e00482ee077e0edf⟩,
⟨58,0x6c8b4dc19e0ce03841b20c9060827412208e0308078038018,13,0x12380b223a7c75016c432e065b0cb3195f0d9c658c2e39394⟩,
⟨161,0x6a704940f107083041600a804381e40c2018,54,0xbba117a0264469001d18f2316862e4c51189f313c62748cc0eb4208a10e03be077f118622d845c06ce32c05af042f9963038c65b80068efc1dbe1f003b6197032d8659825086d50d50600c56c9879330e3004caf85c727283df83cf076e0f0600905dc1677⟩,
⟨161,0x4940f107083041600a804381e40c2018,22,0xf088270ef8041ccb0012f10ba217c4671971014259dc76f87c00edc1e0c5dc195f0b8e4e503cf0024⟩,
⟨182,0x33a20f807802a00e4069,8,0x32dc217ccb888c51dfc65c0cb61966⟩,
⟨161,0x12503841820a804381e40c2018,23,0x2334420996332c01df096c00a11e6c02d856c9879330e30043cf0edf0edc1e0c0120bb81efc657c2e39394⟩,
⟨263,0x34dd9d1cdd09281e40f107083601920c1058024410e060,21,0xfdd2b986288a2207901c744ac883f102c27282ee077e0edf0f8039f8b5e07c2004857147479677⟩,
⟨271,0x1a6ece8e6e84940e1064830416008703c81800b0029,49,0xe6f1cce647c7d098e731cc2f783e1880c285606283c401071b2a05fccbc8ead11862b644ea13940f801db83b607710f0600905dc0a292b8a3a3ccb00182001a5af0b3b88ca1d6822d845c180330f2661c45c88bd1dbe65c0cb61966⟩,
⟨271,0xd37674737424a07083241820b004381e40c0029,27,0x5c907338e6331ce1f0ca1587870f10041c6f6010f27282ee03e000242b8a3a3ccb0167711943ad045b197032d8659845c0edf⟩,
⟨283,0xcd204001d80e106482f014009804001e40ec06903001600820380148060022005,26,0xc8f994d1cee3654b2200ac32f236987aa8fa111862b685ef0ad92d782328bf59879330e22e445e997032d86598caf85c7⟩,
⟨283,0xd3709281c20c1054021c0f2018,63,0x12b0c5c98f224da49b82a4851c1bc637b008d8f0201da2384406080805d84f2c592818a00ea1e1c3c4046c2b46550096c0c211840043cc019987117259dcb5e08bd1194060877c085f001a3bf076f87c00edc1dc47bf197032d86598caf85c70b8c658049e95c50ed81e0c0120bb814523a3c0509394⟩,
⟨303,0xd37e74449410007883841b00c906082e016e0b0054024410e028,17,0x859211e5730c51193528884abc19f12b3256440b077e0edf0f805af03e10024⟩,
⟨293,0x34df9d1cdd09281e20e106c03241820b0054021c0c0028,19,0x4943c38788025e4e505dc07c0004839f8ae299602d782aa4cb8996e330665bc5148e8f⟩,
⟨161,0x9281c20c1054021c0f2018,46,0x25618f2317c6474c900e6110b21e1c3c415612a804b60610812515525af0cc180b632e2013077908cd32de3d1ccb7011b32c024f4ae28a291d1e0284caf85c72728003477e0edf0f801db83b607710f0600905dc0f7e⟩,
⟨283,0x36f60b704001e40c805802080f007003701800a4032005,11,0x15e408c02ea05f422302910f7e0224060819b8081⟩,
⟨303,0x37ae26703a00f00700300148090028008,4,0x10120ba828e1803⟩,
⟨271,0x34dc24a07083041600a804381e40e0029,34,0x30487bd32d8043ccb80c631172661c0978de3023665fc19b88a6119e22d80c1139401023b7c3b707710224003449e95c50ed81e0c5148e8f0bca02840120bb8⟩,
⟨470,0x1a6e12503c41c20c105802a010e079,82,0xc1803cb197c333c64201f318fa34ec67f19711afc3d245e9894a1d9637086f615351cee504c6d4122707e050c8b13971b20ee423c81d9043247841488401085210864d0c8f98a1329464a0ca198b931ce6394c7318e331c43c0877807c3255665c083f10cf28564bb434f996c0f081b403de995f10c2217c08796771e6c4e500068efc1dbe1f003b607830bac1748ae28e8f0bca02840120bb8⟩,
⟨271,0x1a6e12503841820b0054021c0f2029,3,0x43c45e8edf⟩,
⟨271,0xd3709281c20c105802a010e079,44,0xc603c9880d8d81210a188430f0dec31722a08c51189d20fc40b0970997020802b98cb607840da01ef4430885f021e61e4cc38ef903ac4e5077e0edf0f801db83c18f7e0bac28a4ae28e8f0bca02840120bb8⟩,
⟨283,0x13383041620a804c01e40d20410148084032005,26,0xcb307bd32d84b60cb80ef91172661c0978de3023665fc19b88cf116c22f40c100810edc1db03b887831efc044851495c5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨271,0x69b84940e106082a010e079,56,0x2e3829fc56b16c02d8437b071d102c25c25eb857313bc30f262e8cc39052279656e077c99700f72433c42892cc259c4b6034f996c0f081b403de995f10c2217c08d8c21184056c00879394001a3bf076f87c00edc1e0c7bf05d60ba428a4ae28e8f0bca02840120bb8⟩,
⟨161,0x4940e106082a010e079,46,0x86018f2317c6474c900e6110b25af0ab09540219e50ac0928aa91dfc1e1c3c407bd330665c4308004c1de42334cb7996e021e658049e95c514523a3c2f280a11efc4e500068efc1dbe1f003b7076c0ee21e0c0120bb8⟩,
⟨271,0xd9169b81f20f107083641820b005002741220870308078038018,24,0x31684804c4f121d20f250989dc05912e383a7c75017262e6465c0cb6196632be1b382e3939432c65020b3b961a⟩,
⟨283,0x23008003e41e20e807083601a00b805b02c014009d,3,0x5054afe1440⟩,
⟨271,0x1a6e12503c41c20c806082d81600a80438184052018,37,0x1426288841e4c7398a20236043c8a48eb41142228863e99712294586877c0efc1dbe1f00cb8196c32cc657c35406ce0daa171ca04077f2cee4bb43be0bb827280090cb01963⟩,
⟨58,0x1a6e118072033c19c07c03c41d00e1064830416009d048822010e0780308078038018,17,0xf6f22f404c88d2003a1ee865c0cb6196632be411436705c72728658cb3b92ed⟩,
⟨58,0x69b84940f107083241820b0054021c0c2018,33,0x10122d924218b0d003a31e462d0c5c98a2313e6278c4e904008703bf076f87c001421284354077f208a1b3836a85c72cee4bb43be0bb827280090cb01963⟩,
⟨58,0x69b84940f107083041600a80438184052018,25,0x16150f70433c83e961a021e3be001d16771df83b7c3e0195f28101dfc82286ce0daa171c3be0bb827280090cb01963⟩,
⟨58,0x34dc24a07083041600a80438184052018,30,0x80916c920804b8421c17b01de82344b3c161a118e00e876f87c0014265c0cb6196632be128482286ce0daa171c3be0bb827280090cb01963⟩,
⟨58,0x1a6e12503841820a80438184052018,39,0x580ca1b84ac224c62f880896c925c210e0bd80ef411a24f2c46392d225b0308460f15b000741b383be077f0daa12845dc0efc1dbe1f0001200a132e065b0cb3195f0b8e4e50cb01963⟩,
⟨271,0x6eac46010007883a01c20dc06d83401600a004001d80c003e,11,0x2d507d40f072ea03888acb0e7a326c6480c461987⟩,
⟨283,0x1a6ece889281e20e106403041600a8048821c0c0029,54,0xae6152628884abc83c98e73144043ca0a971c2e4c5cc83c80a8820fa45244060eb405d42284451033918fa65c48a50ef82728020477e076e0ed81e0c3b98bb803040034cb8196c32c639f83e112ed3006661c44800a132cc59dc51495c51d1e1f000120edf⟩,
⟨293,0xdebe7444ce0f803c01dc0d203c01c00c0052005,12,0xa3801bc76182ea1d5e27544060ed5030428a4ae29803⟩,
⟨470,0x69bb3a223108003401820bc05c02dc1600a004e8244110087,5,0x15cc28883f74c7398a2⟩,
⟨271,0x6eaf3a226711804001f00f107083241600a004e824410e08003c01a40c003e01e00e0060029,12,0x282a043c71f81251ee8003477e197032d865989769987⟩,
⟨271,0x69b84940f107083041600a8048821c052018,34,0xae31086021e07583c8107e0870046c44812ed09f23b7c3e0076e0ed81dc43c1877317700284cb3195f0b8e4e50cb019631cfc28a43e1167700485714747803a⟩,
⟨293,0xd3767444ce1f007c03c41c20c105f02f01700b0054028012008003c01a407c03c01c00c0052005,40,0x1afc351c5208b541a763ea0ac0179203a63b3c4078808032c062878381253118600ca21998733043d24cbb0cc91df03dcc7b90f7427283bf0cb9997032d86598cb019631452571479b1677⟩,
⟨271,0x34dc24a07883841820b0054021c052018,44,0x277050dc2c897412b8e58540929934327e639cc7298e40f8650ac24386d60f0e1e20236010f0f8459dc0068efc1dbe1f003b7076c0ee21e0c3b9802417700284caf85c70b8c6580cb193941cfc5714747803a⟩,
⟨271,0x1a6e12503841820b0054021c052018,31,0x1e20958942b15405110c7216c91ec61f0877a1678118e043c5dc0efc1dbe1f0001200a132e065b0cb3195f0b8e4e50cb18e7e14525714747803a⟩,
⟨470,0x1a6ece883e01e20c105882a0130078034810407003701800a4022005,22,0x6c08e7101e0bb00c51803330e3d246648f731ee80608cb9997032d86598cb58f3600ea4b60cb01963⟩,
⟨481,0x4001e20e106d82f81780bb05902c414009f04e8258120060,13,0x121a2dd6480473d18b431286480c5d1332266e5054a1b93cb⟩,
⟨564,0x3645ac707c83841b40d9,3,0x5c70b931732⟩,
⟨1039,0x6b1f34824a07c83841b40c105f02f01760b805b82a013e090043812406e029,33,0xa661c443ea07c91126224e4f00c5f15c7046820300c5188c30064524cc38eb411542284451000d1df83b7c3e0076e0ed81e0c9e5878717704e5001215b8⟩,
⟨470,0xd3767472ec24a07883841820b1054021c0c0029,38,0x71896bc18fa103c0f099712294075886795b80f0e1e2023615a32ac2550096c1394001a3b7c3e0076e0ed80090050997032d86598cb019631cfc28a4ae28e8f2b6030806108bb8⟩,
⟨1084,0xd916b1c49410007c83841920c1048821c0f0060,5,0xe3020584b843e00024⟩,
⟨1088,0x6c8b58e1e008003841b00d4068028013e060,4,0x2e3850d473a8e78⟩,
⟨58,0xd3709281c20c1054021c052018,56,0x2e3850dca1a9043085c0a606b904400124481467f121a1cc401d43c3878808d810f0be89987323a62d4c4a98bb11885b247b197b01e923bd0468914a118e075861015b0021e5714747803a0b8c6580cb1800d1dbe1f003b6002417700284cb8196c32cc657c2e39394⟩,
⟨271,0x1ac9070830410e078,3,0x3dd00be9976⟩,
⟨381,0x67404940f807883841820b0054024410e029,41,0xe77244e37b081d923c0292647cc5098b9330e6398c710eee0f8641f8867942b0d3e1e10368195f2728003476f87c00ed817582e90a292b8a3a3c2f2803a32dc65c408780a100482ee0b3b92ed⟩,
⟨263,0x4940f807883841820b0054024410e029,27,0x5246f61987020e5edc4480ef81ee265980be800d1dbe1f003b619631452571474785e5007465b8cb8810f014200905dc1677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨263,0x24a07c03c41c20c105802a010e029,31,0x64d0c7281250f8650ac3c407bd020e1f08b3b9394001a3b7c3e0076e0ed81dc43c1877332c639f8ae28e8f0bca00e8cb71971021e02840120bb8⟩,
⟨263,0x12503e01c20c105802a010e029,56,0xd9a406cc5c88d931446274cc1104025c23ce46f6046918fe14a00a4869f32bc65c0cc387840f7a657c46b02f011a83be4463810727283bf076f87c00edc1db03b8818208f404482eb05d2066e02040068a292b8a3a3c2f2803a32dc65c4087802417703dd07bb80a1⟩,
⟨293,0x4ce0f804c02400f006901e00e00600290120084028008,9,0xeaf1d860bd40979803330e3dcc3de9286⟩,
⟨263,0x9281f00e106082a010e029,55,0x38e89708dec08d231fc0a487b9219e1a7ccaf1970330e1e10368195f11ac0bc046a0ef9118e4b3096712d8024a3084ad801071eee3dd09ca0efc1dbe1f003b7076c0ee2060823d01120bac174819b8081001a28a4ae28e8f0bca00e8cb71971021e02840120bb8⟩,
⟨293,0xce809281f20e106082e016e0b0048821c03c01c,16,0x2c2a1ee083e90cf0d3e1e10368195f27282ee077e0edf0f801f080121678⟩,
⟨283,0x24a07883841820b0054024410e029,26,0x8a48e3032e04218816196c0236659809292ed0f8017582e90e7e2b8a3a3c2f2803a32dc65c408780a100482ee0b3c0107⟩,
⟨381,0xd4e03e41c20c105c02dc16009003c01a40820370148084032005,24,0x292661c6f608aa2b8e31f4b0a8f63327e639cc7219700f8665b0a1599660f101ef49ca0efc0ed8658ccb71678⟩,
⟨283,0x9281c20c105802a010e029,27,0x65c021e196c1de82344cb3011b024a05f40068edf0bac174873f0a292b8a3a3c2f2803a32dc65c408780a100482ee0b3c0107⟩,
⟨381,0x9281c20c1054024410e029,37,0x1052219e1a7c368195f32cc5494c5f196c2b8c65c0843043c1de8234496612ce25b03b7c3e005d60ba439f8ae28e8f0bca00e8cb71971021e02840121678020e308408d8bb8⟩,
⟨470,0x9281e20e106082a010e029,38,0x71896bc18fa103c0f095b82b465584aa007c01cfc28a4b3c01071840308408d878732c0433c3c419632b8a3a3c2f2803a32dc65c408780a1177065c0cb619660f7a05f49ca0024⟩,
⟨58,0x4940e106082a010e029,70,0x6db8c5d1bea61087280d971d50582c9028d9d1d863d5417a921a025e0524c018e62330e6474c5a989511a63d8cb6497b0114e3bd046881d60a4e65c0cb610cf32cc1e1c3c407bd02fa3084610011b2cf0041cae28a291d1e39f819b85e5022400e80c113940102003477e0edf0f801db83b6077100482ee0cb0196332dc65c408780a1⟩,
⟨263,0x12503e01e20e106082c0150087,65,0xfa11690504c69d8df51e0e589ca190fa82e3836bcacb124020fe4200842908432686528ca198b90c006394c7198e218fa1f0c83f12ed2cee3bf076f87c00edc1e0c3b987bd0f08171c3c9195f2856433cae28e8f0f661e4c42f996e32e2043c9ca0bb800483dd0bef188c330e3dcc050997332e065b0430803a⟩,
⟨263,0x9281f00e106082c0150087,38,0x7d4167a14d241f863e8cc01e28041c76f87c00f7a28a4a1595c51d1e1ecc3c9885f32dc65c4087939417700090bd80f4933043dc87ba188c330e3dcc050997332e065b0430803a⟩,
⟨263,0x4940f80708304150087,39,0x38f4a0a92e11c7e31f43dc8cc025984b3896c15b0020e3d24bd80f741df83b7c3de87840f24657ccb8196c10c250ac86795c51d1e1ecc3c9885f007465b8cb8810f01424e505dc0024⟩,
⟨58,0x24a0708304150087,36,0x25c238c477a12cc259c4b600929678020e50acae294080ba465c037b0e8f1cfc1e482e3996c0f261ecc3de995f10c2217c01d196e32e2043c050939417703b7c3e00024⟩,
⟨161,0x1a6dcd183c41c20c805c02c015209104381e40d201e,5,0x6ce32c642047790ef0⟩,
⟨263,0xd9189281e20e106e030416009f048821c0f2058,21,0x94a2c8a50bcca5194f2f5c5eb4bd6189e313a4204841876c177053b03da8efc1dbe009001d1677⟩,
⟨161,0x24a07883841820b6058024410e079,33,0x4a32e264d8cb70a2329d2658c36701071d3e1b0c8438ccc01423bf076f87c00f061dcca76003a25da1e7836a99660f66171c2f28e8f2b8a00905dc1394⟩,
⟨161,0x12503c41c20c105b02c0122087,24,0xd9c658c840996e2f6065c47ba010f014265c0cb605c732cc1b542f287b31d1e57149ca0bb8004853b0a79003a⟩,
⟨161,0x9281e20e106082c0122087,18,0xa97908f288864ccc7298cd319c422c85100a12cee1f00a7607b51df83b7c012003a⟩,
⟨263,0x7c03c01c20b805802a413009104382000f20690308104070021,9,0x6c315ac171c66506d50f3c17943d987c0⟩,
⟨283,0x12503841820b7058027c122087,13,0x7c320f850ac3e0002431ca63388e491421df83b7c815803a⟩,
⟨263,0x9281c20c1058024410e079,44,0x288857305410dec1fba3bf484392e132e031f4cb60cca32cc1e403c9811b31ca6284c6718cf23924508ae28a291d1e041c9ca07c00edc1e0c5dc14ec20561ed477e002432c665b8cb88efe01423b7ca79003a⟩,
⟨293,0x36440f807803841700b005482601220870348184082021,7,0x1b0c2e38cca0daa17943d987c0⟩,
⟨161,0x4940e106082c0122087,54,0xb97178626724058adc15cc2d805b087ee9049210e4b84bdb8c6f18fa63d0c5098e9326e635c83c0f7119946598c6798cc31961e403c991c90236450889a95c51d1e04947ba010732c665b8cb88efe01421ed4815939417703bf076f87c0004853b0a79003a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨263,0x9281e20e106082d8160087,24,0x326c0128a7496bc1de4043ccb8996e1446658ccb0077c0f3c3a3cae293941dbe1e0c3b98024177053b001d00a1⟩,
⟨283,0x9281e20e106082c010e061,27,0x3bc808794c932e21f0cbd8996e28566590cb186cf32c01df036a8bb81dbe53b001d197032d865983de80a127280090b3b8107⟩,
⟨293,0x2000f1064030416e0b0054826012008703c81a4082021,28,0x2a4c49209201029292e473ca4d18cd3172639cc7298e431c41f0c867942b0f0e1e20cb019631de43bc077e07c029d865983de9142⟩,
⟨76,0x9281e20e106082c010e079,38,0x26196322981e20ab1942b28885658c729936326063d4c67149b22c45af00929394001a1db83b88783177053b00509142226a1f08b3b81071df83b7c3e00024007428a4747811b⟩,
⟨76,0x4940f10708304160087,31,0x42fc3e190cf28561e1c3c4196032c665b8bd819711ee23dd0087804c2284041cb3b8bb80f8053b0a79003a250c65c0cb619660f7a02849ca0024⟩,
⟨263,0x1bd7d3767444ce07f03a014009e04d01f00f0070030016004401c005,11,0x12ac47088090a401470039806f05300248be88a29⟩,
⟨283,0x4940e106082c010e079,76,0x12ae353079306280b8c11b008381c0085c34ec67f10432d6e5ad4b860d721c8637b05228f51150400343b7076c0ee21e0c3b9986c330e28a47d411353240526cc5c933c3196433c7d0967928886394c6711c922843bf08190c7d199450acae28e8f0ef81e203e014080f0e6580cb1996e32e23bf85dc14ec1dfa0130a79003a1dbe65c0cb619660f7a02849ca0024⟩,
⟨76,0x24a0708304160087,62,0x4ab8d4c1a7633f8b5b96b51c8644a078a0f7402363e84b3c944431ca4cf0c5c98ce319664808e4949b1f50433ca159142226a5714a040e8f0f0e1df03c4196032c661b0819196e330e31f4cb88efd19943bf8026197032d865983de928601424e5077e0edf0f801db03c18024177053b0a79003a⟩,
⟨161,0x6bdb58e178070836419209804001e40ec038,4,0x1b4c2b686ca8dec⟩,
⟨283,0xcf83a01780b805602a414c0a004e8268120088,6,0x99311c624da6334c5c98bb⟩,
⟨293,0x1ac713385f81e00da06b02f81780bb056028013a09a04802000fe07602f013c08203e,11,0x49b499293bb2e383e4c7930a66169228a4adc15c5⟩,
⟨36,0x1250384182087,69,0x96d1ae43b048948d4c1ee83abc8988f0b15223b547ab8f40024a34eca1a8e2220963ea099993372480449c08d95b8219e4508ae28a29311861b09e58e8f330e1e1c3be0efd0f106580819197029ac658c63e996c32dc3328cb319710f7a3bf8a6012c318423080a6d004c29e453b001d07730f061db03e000241df83b7c5dc1394⟩,
⟨58,0x34d80ba05702a00d005801d0080032005,7,0x60000a417db123204d45830861⟩,
⟨76,0xd916b1f3a024b06402b815009803c81a0040005,26,0xaf9877304c08ecbee17db059607d019c0c7d007436683140d8a00200204b1b0e092eae2ca008906020b8e657ccb89976⟩,
⟨58,0x6a681900ba05702a00f206801d0080032005,4,0xc3000e863f996c⟩,
⟨293,0x1a6c09402e815c0a803400e8032005,4,0x123205205830861⟩,
⟨381,0x34dd9d012583201820bf05b02a013e09803c81a0040005,27,0x65c46c601390c3e20a07ab013515a41898092987930065f787d4198732fc0130cb8003a285050b4b1b0e09165018082e3995f⟩,
⟨470,0x6c8b58f9d01258358150098,6,0x6cd0daf1b1437d47049757⟩,
⟨481,0x35340c805d02d815007903400e804001d00c8030010005,23,0x3aa00d381f530001494355001c2fb65f64bec08e9027406084988618160c28a0430803a18fe65b00890602⟩,
⟨381,0x69bb3a00f107083201820b605802a013e09104381e40d0020,49,0xa90289628a06c206260c3c37b0161073a2fbc661ccbf01d632e007841f8143520764914818102d06a06284c5c8fd731cc63885ce017d278a309cb3b92b725da656cb1b0e092eae2ca0089000d0c04171ccaf9394208a1a3037b0024⟩,
⟨481,0x67401e20e1064830416c0b0054027c122087,38,0xacb155c2d4a45e012c14a82f285c58b6016c21cf04d409ec9428285a631cc9b1930313a2e707ec8fda1fc64100950902c002000349e28c271d4459dc95b92ed2c6c5d5c0121045⟩,
⟨381,0x19d007883841820b605802a013e09104381e40d0020,19,0x661c093197e1b1865d8cb88c7e32dc05f40f0868c0dec00343230e090048171ccaf9394⟩,
⟨1039,0xdd4e9b01fc0b605401e40d005802a8080032005,9,0x61f152261dc7d397dc2fbc04d45140861⟩,
⟨1039,0x6c8b58f9d012583201820bf05b02a0130079034008003e005,28,0x2be61dcc1317dc2fb608ec01f81f4067031f420795681b9465ec3140d8a00980758cb9801001023824bab86020b8e657ccb89976⟩,
⟨1084,0x6a681900ba05b02a00f206801d0080032005,27,0x145c40388f9159e0bd80c6831630ee6000bee17db2fb223a409a81821262186019c0b061450218401d0c7f32d802040890602⟩,
⟨1165,0x34d811805b02a007002000f806402800a,3,0xd705140861⟩,
⟨1196,0x92c2300c805b02a00f205a010007c032005,12,0x105031f82b5807109f604d40200626091a02040890602⟩,
⟨1039,0x33a024b08003c41a00c806082d81600a8050026012208703c81a004001f,35,0x2df07d390311eac3f5c560861f208c2e70cc106281b140130207997432fc61dccc397dc2fbc12b0cbd997332e010f000693c5184e58d87049757165018082e3995f⟩,
⟨1322,0x1a6cce803c41c20c105b02c015009104381e40d0020,62,0x68001f825105df875418b42d9c1494c4f15912b2c007047c837f1fbc55a404b02ff05ec05200929800330e5f6cbec97d82fbc0cdc0c1048d160c28a043080811650044800686020b8e2e7061399361fc640b099414462542103c97693942c6c5d5c9e292b728101a7c35306d002fa657c0121677⟩,
⟨1432,0x1b22d6388c01e20da064824410e060,3,0x5b40bd80e3f⟩,
⟨1536,0x35edac711804601e20da064824410e07901b808003e019,10,0x6c390b00c3c37b027d856b028004480068602⟩,
⟨1545,0x3647a6f11803c41b40d0064822010e060,7,0x3a0480d97b532e25b48cb7996e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨381,0xce803c41c20c105b02c015009104381e40d0020,32,0x1b0e42c030f0dec026804d441406090c005f78cc3997e0b3065c0cb6052a1fc640b020786d002fa00347511677256e4bb4cad97570048171ccaf9394⟩,
⟨1039,0x358fa6ed3603c41c20c105b02a013e09104381e40d205a01d008003a019,39,0x2d6849202ed11c41af82938fa81ae839302c5061e1bca37b01670134026a6230c0197de330e0cdc45c88b611700608514086101023a880120f362cee4adc9768112001a180837b1045⟩,
⟨313,0x34db9d007883841900c105b02c015009f048821c0f2020,32,0xa6e661ccb88c6302723868038807710502dc402081350e743bc43130c271e6c59dc9768f7e2c6c3824bab80240224003430105c732be4e50779017d⟩,
⟨313,0x19d007883841900c105b02c015009f048821c0f2020,16,0x18fe65c0453040f10c204e434606f61c122ca001205c732be4e50779017d⟩,
⟨313,0xce803c41c20c806082d81600a8048821c0f2020,18,0x45d0861330e3bc4bec97de09581b4009c800d1e6c3df870480240b8e657c9ca017d⟩,
⟨1039,0x34d80ba05b02b815007903480f807402000f806402800a,13,0x7ec30141fd075417d8123222d845c048d160c28a04308602⟩,
⟨313,0x67401e20e106082d81600a8048821c0f2020,51,0x42b8bbd82ee2a9854f419b8182121c288041406002fbc6568cc3860932fc38fccb8196c081e55a4aca959616ca64d83680b9c1fc60784950902c02723bf00be81120b8e2ca0bab963632b6657c9ca0081001a4f146138ea2004859dc95b92ed⟩,
⟨381,0x6f5b69da40ce8830417e09f03c81d00d005802480dc052005,16,0x30f06008567818e152224587d39428285a6594cbd997332e065b0cb30a35⟩,
⟨750,0x2000de06082f81600a004f825811c040,4,0x317263889220b9c⟩,
⟨381,0x37559d108c04001c20c806082c01500a004f823810e07903400dc052018,36,0x31c600c48b017d28500bb886814351b4c328c2d78d8a160e16c82d2196318fa65b8cb8998232ec65d0cbf1394001a309ccb2997332e065b0cb314390d0419189e28024⟩,
⟨1039,0xdebec8b3a224b06402a013e09803c80a4030005,28,0x3407d004b8d8a022e23842c685b20b4865800c8033932c631f4cb7197132ec0204cb8196c32cc1bd8a1c867f278a19180c11803⟩,
⟨1322,0x6eaf4dba40cfe892c1900c105f82d813e079034016806e0290100074028005,26,0x6cd8acf074a36304ed09d800d465c43f502eb18fa1fd00c80a91122c3ea0a14142d16ca28d40c117eb30066040c3c9987⟩,
⟨1322,0x6eaf647a6ece883c41c20c806082d816009f048821c0f206801b80a4040018,54,0x75701f50a5031f4355197111c20068b9807ff07e050d417f005205ec40ec922102d06a06284c5c8fd731cc63885ce052a1bec2c1c08b858d0b641690cb019632728309cb3b92b725da6594cb306f62872411433f86820c8c4f140120a3503040034c019987⟩,
⟨877,0x11807883841900c105b02c015009f048821c0f206801b80a4040018,37,0xd8c02c619b81bf980408a423ec3ec01f51d903adc0c8036d32e221e463f196e0a54103cc01998702fa06089ca0081001a19189e28c2700483cd8b3b84f9256e04e48228a35⟩,
⟨1322,0xce884001c20c806082c01500a004f823810e07903400dc050018,32,0x159e2a4cc3c942d330e0bb86d3197e32fa4340a1a8d8c194c5ec8cbb173032e237d863f196e0b64217c42e9394184e3df8cb8196c32cc50e40120a35⟩,
⟨877,0x3c41c20c806082d81600a804f824410e07903400dc040018,38,0x47d87d203ea36284708ea80b6416900c8019f034e658c63e996e32e265d87a5197e3000661cbed97d92fb05f781b681820a544e500069677256e65c0cb61966027250e40121045⟩,
⟨877,0x1e20e1064030416c0b0054027c12208703c81a0040018,33,0x3e1003407fccc381f41b4c65f86c60ca632ec045c19c99710b1a16c8cb00c7e32dc06085118a24104e0db49ca0081001a3df809c86f60cfe4f143230024⟩,
⟨1322,0x3755a6d06401e40d00370148080032005,27,0x7d411d8ea805fa069cc3b98002fb85f6cbec013d0c6231f4cb8998232ec3d28cba197e00203df8cb9997032d8060819b8081⟩,
⟨1584,0xce8832013607903400dc05202000f006c032005,27,0x1af84708c7e0a383b2075b866e32e215d83130c7d05fc01480a402b4026a04f4c0197de330e14a819b8182010265980890602⟩,
⟨1604,0xce8832015009b03c81a006e02000f006c032005,10,0xcc3997e2fbc65d809e997118fc65b842f8630⟩,
⟨877,0xf107083201820b605802a013e09104381e40d0020,19,0x661cbef197e026a65d830c197118fc65b851208270c880db437b000d0c8c4f140120139⟩,
⟨1731,0xda76c874dd9a312584a013c07903a01a009204401b80a4028005,12,0x321f5c1f288fb11cc3ae00c8019f034e060819c8081⟩,
⟨1731,0x1baad36892c1900a804f02600f206801b80a4030005,35,0x95c5368326065061d8c13981e30006004bfe86c303e804586d30d9a1b1432942d905c50672658c63e996e32e26608cbb197432fc00400408f7e32e665c0cb605c7⟩,
⟨1741,0x6f5f645a6ed36e68c4960da06402a013c09803c8168052005,17,0x3e5003423980fa0190033e0ce463e811632e23628cbb008132e065b00c11803⟩,
⟨1872,0x1b230bc01e40ec0680330160092038,3,0x3ab85580ace⟩,
⟨1890,0x3757b23d3769033a39a307883841b40c105d02c013c09d048821c0f206802d012406e029,50,0x3ec0eae1d9a3d040f98f8319fc513c83b994a3286639cc51191c3236648073b8ca61bd81d40a0c8a9115203ea05be104611f6245847308140320067c0d3818d184e3a880121677256e4bb47bf196532d8659851a8182001a600cc3c9987⟩,
⟨1891,0x6f5f6fbac9d6384001e20e106b83401600a003c81a00c005a02c00dc048005,22,0xc9a191e2b2439e87810e1a0fb014dc0fc8eb71d9c5cd45458a93159e3df851a98792f64369808b0d8c⟩,
⟨1892,0xf884001e20e106c02c014009d04d824410e060,8,0x244e39dc81d991f314464d4c9b12ed⟩,
⟨1893,0xdebeb243e010007883401600740340198088024,5,0xf020fb0564875b8ece⟩,
⟨1890,0xd3767441e20e106403041600a804f024410e07903400dc052018,45,0xa90283239cc73b8fd906a00bf83b28764187637b03b18da61b505cc06c6197118fa1d88cbe86cd1bec2c1c2e005c10b6416902e29963278a3a88b3b92b725da65c0cb605c70304600ccc386c332cc00900069394⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨1731,0x67441e20e106403041600a804f024410e07903400dc052018,33,0xd8c02c619b81bf980408a423ec3ec01f51d903ad80c801a732e20dd463f196e0ec4600ccc386c303044e50040800d0c8c4f1461380241e6c13e4cb30a35⟩,
⟨1731,0x33a20f107083201820b0054027812208703c81a006e018,33,0xeb6031029b43b19879330e3698cbf197d1b183298cbb173032e237d863f196e0b64171442f885d0d864e500068ea2004859dc95b92ed1efc65c0cb61966⟩,
⟨1890,0x33a20f107083201820b605802a013c09104381e40d0018,29,0x8de03200f94c01801a330e07d008b197e06283630cbb0b08067265c42e085b20b4831f8cb701821446289041386c3272802040068024⟩,
⟨1902,0x67444960c805b02a00f206801b8080032005,14,0xcb7197110be65d8295197e330e5f78256065e0c8819189e29966⟩,
⟨1902,0x33a224b06402d81500790340080032005,12,0x330e5f78cbf013532ec1860cb88c7e32dc2890413876e⟩,
⟨877,0x7883841900c105b02c015009104381e40d0020,6,0x3b7076206da00340120139⟩,
⟨1902,0xce883c41c20c906082d816009f048821c0f2068,43,0x5eb8b2415542e2c587c54816c02d845118cbf0e782a4c2888aac86090b3065289ec9428285a6288c4f189d17383f6482012a10d044114a1c8646278a309c75100242cee4adc976996532e065b0cb3102c⟩,
⟨1950,0x6c8b3a224b07883401920c1058028013c098048821c0c0018,14,0xc510fdd0b3017002e085c532c665b8cb8997632e065b0cb3102c⟩,
⟨2092,0x133092c4601c80e203c41b40d80660324122087,6,0xb7d16e3215a5eb8b9590b0⟩,
⟨2192,0x6f5c0fa07902c015409a005,4,0xa6834300fb0116⟩,
⟨2234,0x1a6ece889981e20e1064830416009e048821c0f2018,43,0x33f8b6288901f383654b6016c21bd820b0944194a31684ca0c51189e288c63c8c750fdd281037d87ed12a10b8017042d905c532c600349e2967732e065b0cb3102c330e65f83cf12ed256e3a880121394⟩,
⟨2245,0x1b2312584001e40f107403841b60c90580280122087,17,0x1229211c55c881d9934312e6288c8f191b32401a1072f14170c8c4f1475112ed⟩,
⟨2234,0xce889981e20e1064830416009e048821c0f2018,25,0x18f023384f7880e18a216d63a0430488c52f6a65c4b69196f32dc22e83cf1394278a309c75100242cee4adc976902c⟩,
⟨2322,0x369db22d6381e40e006802d010006e0290100064020005,23,0x23ec0c08d7e08a42b3c53d02fd0298052018b1877300e6000bee17db2fb004d431419730c04060819b8081⟩,
⟨2428,0x1b22d63e6e84960f106803241600a0048821c0c005b,4,0xb303800703902c⟩,
⟨2518,0x6c8b58f9ba12583c41a00c9058028012208703c81a00c004001b80a4040019,11,0x661ccba17de330404d4489062812f8003479b04f9⟩,
⟨2564,0x3647a6ece8892c2000f1070836c1920b0050024410e038017009003c014,14,0x2940f0d0d542384462864a164c5d4c32313c51e6c658ccc3997e⟩,
⟨2665,0x34dd9d111883681a00c105d02c014009e04d8244110087,4,0x278c3f74c5918a2⟩,
⟨2518,0xd3703c41c20c105b02c015009104381e40d0020,49,0x13c6315a5038c4e882c1c7c29a4c7918ea1cee3f687ec8a041bd8268c0a4013506b80d90c0197de330e65f84eb01821448217ccb18081278a309c75100242cee4adc976997032d86598666102c0224003430108ba0edc0db409c95c5⟩,
⟨877,0x3c41c20c105b02c015009104381e40d0020,25,0x18f023384f7880e18a216d63a0471508c52f6465d8cb896d232dc2758816036d278a309c75100241e6c59dc95b92ed⟩,
⟨2518,0x19d106402a00f2069,3,0x3bc877c0f7e⟩,
⟨2564,0x34dd9d113303c81e20e807083241820b0048821c0f2018,31,0x54f480b16c0326a55cc73c18a231426274c7918ea284c4f648200fda1fb22dac82285c10b8a22e89ca13c5184e3a880121677256e4bb48161963⟩,
⟨2696,0x69b81e20e106082d81600a8048821c0f2020,45,0x152b1fbc423858398a2326a4f782830e3b25662da86f18dec026a044850217de330e3ad045c88b61170060857a885f32d6003432313c5184e3a880120f362cee4adc97695c532e065b0cb30efc205827581b68139⟩,
⟨313,0x1e20e106082d81600a8048821c0f2020,27,0x63c08ce13de203862885b58e811c542314bd9197632e265b8544102c13ac3bf01b68139278a309c75100241e6c59dc95b92ed⟩,
⟨877,0x6a6b4dc0c805d02a00f206802d01580a803a0100078032005,16,0xa4a35d835f17d92fb0238809a818212621860430803a18fe65b00890602⟩,
⟨877,0x34dd9d007883841900c105802a013e09104381e40d0020,56,0x2a7648a40928e4e0c4c37b016598032fbc661ccbf01d632e00db46e18da8267640ec8188350314262507eb98e631c66388a1a8b9c16e6433ca15867f208a1bd832313c51d444adc97696361c125d5c5941920170c59dc61380242b9004e4089000d0c04171ccaf9394⟩,
⟨877,0x1a6ece803c41c20c806082c015009104381e40d0020,40,0x28405cc4ab5909b16f839dc73d15202a5c489c83c903b205240c4c508fd731cc638cc71144628101a7c35306d006da6480c8d0b862eae58d8caf93c5184e3a880121677256e4bb4ae40139⟩,
⟨2696,0xd36e9033fb9ba11488741e20e1064030416e0b0054029813e096048823810e0790148060018008,58,0x67c978729764920b771575122c33f8622019000900068c01998732fc35f863e96dd1b5065c4111943226765cc099e01170b1a41fc842142b0cfe1bd87bf0646278a3a88976996003040034cb8196c0b822e68ae40df60b6463e8c801926172817149ca0c27004859dc95b98b9⟩,
⟨2696,0x34dd9d107883841900c105b82c015009104381e40d0018,50,0xb97173124902df050a0e771cf454aca97122720f217003618a8807e040ec816902920620d40c508fd731ca6398c7198e231b264f0c900afb160e2e685ca05c10b4817147bf1394278a309c75100242cee4adc97695c832c66594cb3085f⟩,
⟨1604,0x1a6e07883841900c105802a013e09104381e40d0020,34,0xacb17932e5e5cb84f88fd731b264f0c9b143a286a2e705cd0b940c882dcca158682208a50e437b0f7e001a19189e28c27004859dc95b92ed2b902a201b68139⟩,
⟨2837,0x69bb3a224b08003841b60d005b82c0140040,8,0x31ce648057d8e5e164c4f147511963⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨2888,0xd9169b737424b11283c41c20da06403041740b804f02440f20680148080032005,54,0x5cf14191c083e806bf0ebc1ea2057c760051e11fa094047c998208a401480a601480a5465d0c3b9807304c6000bfb99872fb85f6cbec97d82fbc04d430c0c7d044665c4bd8197600204e506138ea21e6c13e495b8182112c65eccb9997032d8044819b8081⟩,
⟨3027,0x1bd7d36e6e84961e008003841a00c805002780f20680148080032005,24,0x2df43e10732940e32e219f87020c7d1cee15f031306181bd8014815a013530065f783230ea2112c044819b8081⟩,
⟨877,0xd3703c41c20c806082c015009104381e40d0020,42,0xc3b861f2fb8362809a8f571c0818c4500868032e22d20cbb052a32fc661c5e998d932402e685ca0b150c882a20cb8196c10be65981b699631efc00349ca0646278a309c0121677256e4bb4ae40139⟩,
⟨1604,0xd64e74049609803c8124040005,14,0x16183380c04044865305c71c12657c7bf00812fbc661ccbf1976⟩,
⟨2888,0x359210007083401820b705802a013e09104381e4092018,37,0x9f12ec6069c76e89100320217433705b21bec5cc07eb98d9327850e8a1a8b9c17342e505b9942b0d044114a1c8f7e001a4e5032313c5184e009095b95c83006661ccbf1976⟩,
⟨3027,0xd64892c2000f1070836c1a00b005402801300790340124030005,26,0x3fd87653268014819c81821b4c30f0c8f085d1b18081c6530e5e0b8a2bd07038f7e01024f14751180330f2661ccbf1976⟩,
⟨3098,0xd6487c02000f106802c00f206802d0124052005,18,0x3fd87651b4c30f06c60207194c3df8c3c818200a40ce40409803330e65f8cbb0896⟩,
⟨3169,0xd6489983e00f107083041700b004f024410e0790340124052018,32,0x2df455ac7c20917161016c483b98a131cc5118ac8940812226588337067e0b6016c860d0190001a4e5032313c5004859dc95b92ed3006661ccbf1976⟩,
⟨1731,0x7883841900c105802a012208703c81a0040018,36,0x2e6239dc73d0e1a2e60081c6fb05b210ba3184c9b192017282f4c51486c316903df86138ea22cee4adc97695c80272661ccbf19760c8865c4cb70c7e06da00909ca000d⟩,
⟨877,0x3c41c20c806082c015009104381e40d0020,16,0x586186019c060202241b0cbef198732fc65d8cb88c7e32dc0db4040800d⟩,
⟨1731,0x37afb2309401c80920370148050018005,7,0x7d4757001a034e0ce40408182⟩,
⟨381,0xd3703c41c20c806082c015009104381e40d0018,64,0x6a03f6400b8e78187637b03b194352e603630cb88c7d0d8665f42078528330e0f7c328011702fa192033f90450dec65c03b10896030465b051297e02fb46000544085f32cc65946fb0b072fe45fccbfa195f0b8216c82d205c5086a171c00693940c8c4f146138ea2004859dc27c92b725da0db4cb01963⟩,
⟨2696,0x6f5b753b7d0fe03c41aa0cd06081fc0f205801e00e0048014,7,0x3de42910fa01e7859a4b959987⟩,
⟨2696,0x1bd6ce807f025011807883841820b0057827c12208703c81a009203c01b80a403200c,52,0x3e800446c28f44151066087d38ecf330048a46fa0ed1207636c092418a1312850d4c7298e631c60bb85ce0b7c285054ec6139677256e0448822867f278a19186fa997e330e3824bab802405ae162808d061805fc060840a0052066e02040068602⟩,
⟨2888,0xd916b1f3a024b05402600d005802480f00700370148064018005,10,0xfa00111b14149c0890e092eae060819b8081⟩,
⟨2696,0x1bd6ce807f025011807883841820b0054027c12208703c81a009203c01b80a403200c,14,0x928a882c6c2ca0cb61970169065f8cc386180c0400909ca000d⟩,
⟨2696,0xdeb67403f811807883841820b0054027c12208703c81a009203c01b80a403200c,16,0x1aec06c829297fe2ffa2a2016b939402241808704802403040cdc040800d⟩,
⟨3169,0x8c81e40d005c02d01240780370148064018005,15,0x29e05678d77062c61dc01385252fb85f64089060203040cdc0408618⟩,
⟨2696,0x6f5b3a00f107083041600a804f824410e079034017009203c01b80a403200c,32,0x1aee14940d917fe024a50a05ce18e7329c2a2016b8c6132d865c05a41394184e59dc95b81120c0458d87048b280048060819b8081001a1860cbf1987⟩,
⟨2888,0xf205c02c015409202400a0030010005,4,0x2e14c00fa0da6⟩,
⟨3399,0x6f5b3a00f1070830416c0b0054027c12208703c81a00b804901e00a403200c,18,0xcb8196c1b1428a0cbf0a88330e4e50704975700482d2030c033701020608089000d⟩,
⟨3425,0x12808c01e40e406803201680a80370148090032008,3,0x35d017f02d7⟩,
⟨3399,0xd6469033a00f1070830416c0b0054027c12208703c81a00b804901e00a403200c,52,0x2dee59d0b790f551f421fec7bc8fa832943ab83fe197e31c636285ce0cfe32e02df0a14196c121c28a06b0881403ea01480a40048003414a0c3c98032fbc351c5a406182728309cb3b92b7022418087049757208a1a3037b002403040cdc040800d⟩,
⟨3602,0x37adba9d63e9b33a010007083041600a8050027c11c08703c81a006e019,26,0xc3b0acf30002a440928fa7285050b417710d0286a36980eb0d8a0c5065f8cc3800d2728309c30116361c125d5c5940024⟩,
⟨1707,0x1ac8d2067401e20e1064030416c0b0054027c12208703c81a0052019,59,0x39386c20dec0d56187c08c191f3172201c2bb18e631c4147067f0b9c187e07dca1402fe024a01480a402d7003461e4c0197de1c243cf82938a2832e031f463f8d4732e2309c7511677256e0448301195b2c6c382459410450ca00f7c328868c0dec0db4323002403040cdc040800d⟩,
⟨1707,0xd2067401e20e1064030416c0b0054027c12208703c81a0052019,31,0x15e0487061f00a4052008c142830f2600cbef02ee330e4340a1a861e32fc5cc06c619760d560cdc040800d184e59dc95b860232b638240121045⟩,
⟨3399,0x6f5b4db9d008003841900c105802a014009f047021c0f206802e00dc03200c,29,0xa910c3e3e9cc3a142d004e0ce01770c7d21a050d4cb881d61b1465d8cbf1987010200349ca0c272eae1898704802432f665cccb8196c⟩,
⟨3632,0x6f5f6a1b23d6467f81e20e106082c015009104381e40e406802d012406e028012007403200c,44,0x206e488040f949202dc55f8b79164b19b83e847a885fd1ae83af410781f5188833f800d00482cee4adc976811232d82184c3c8338010265f8c2e8d76089a60246bd81260c8c056000697de09f23cd86138024⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨3632,0x37afaf6cff03c41c20da06082c015009104381e40e406802e0168092037014007403200c,22,0x6ba05fd03101f9471819831e7a361c6c50158024c081c7bf000d27281918012197032d82184bef1879⟩,
⟨1707,0x34dd9d007883841900c105b02c015009f048821c0f2068,40,0xec60614cbe85372e6065d8cb88c7d1c602b38c3c8d4732e01898cb6082810c21aac32883df0d18411437b0f7e0c8c3a88b3b92b725da0db4089000d0c0405f4cad8e092eae65a0cad0024⟩,
⟨3399,0x7903801a00c005e02d012407402900c8058020005,26,0x2b180661af60578623045c007801841c08ace029061dcc20182630005f74bed17dc2fb65f6008d06180224180819b8081⟩,
⟨3632,0x1baacd1092c1b40c805b02a0130079034016809003a014807c032005,30,0x47d81810702187c447014c029061dcc0017da2fb85f6cbec02c91b1418a05140c8018fa65c4cbb197e022418080c10337010265cccb80c7f⟩,
⟨3632,0xd7b66881e20e106d03201820ba05b02c015009104381e40d005a01d00a403e019,62,0xac916f72f0433f87658f3d03ee2a40757052700342df082302fe11f20f940928a281b0e1d9040a08e20c5018ac31306210c3c37b0029014c02900460c0197de330e38c0cb80c7f1a8e0cdc0c10f7e01024e509e28c271d443cd8b3b84f9256e4bb4089000d0c0415a832c836d0c8c1a7c3530024⟩,
⟨3633,0x1ac7125836815009803c81a00b4058024806402c005,17,0x23b02be07d06cd0d8a32fc61dcc1319872fb85f6cbef011a067000400408602⟩,
⟨1707,0x1a6ece803c41c20c806082d81600a8048821c0f2068,36,0xe601003b197de330e65f8cbe973032ec65c463e8e3132e01898cb6082810c238c02b506d00d562ca0bab8e092c6c656ccaf800d27283a880121677256e4bb41b6817d⟩,
⟨3632,0x6eab53610007883841b60b0050026c12208703401800b004901c00dc052019,30,0xb7a8cf919fc3af00f981f5188800441f8103b31f86288c8e192027d64fbc72f12ed0224060819b8081001a65cc7a5197632fc6608cba1970⟩,
⟨3632,0x3755a9b12584001e20e105802a0140098048821c0f206802d016009204001b80a4042019,29,0x3e508a405300a4180730005fd022083df002207d02b80d8a1c6238c07a5197e0c8c4f147510f3609f204483010182066e02040069970⟩,
⟨3632,0x1a9b12584001e20e105802a0140098048821c0f206802d016009204001b80a4042019,19,0x35f830f87500af00bf80290158023061e4c0197de330e38c03010182066e02040069970⟩,
⟨3632,0xd36892c2000f107083201600a8050026012208703c81a00b404001b80a4042019,20,0xaf0187c029011830f2600cbef198732fc3630cbb197118fa38c0313060232d80cdc040800d⟩,
⟨1707,0xd3703c41c20c806082d81600a8048821c0f2068,80,0x32945910c8e161f2dee5bc871a164b0eee2a40ab58d921bd85be8cb8811819c433fc63e857603f007d428d001716f8411835f03e51d56205048b045205fc01480a60148062c5f68c0398002fea5fccbfa0b070d16110432f066e0cfc1ae46d00e071bfc38c019b81821448217ccb319650d56571404093940c8c4f146138ea200483cd8b3b84f9256e4bb41b6996302240034301017d⟩,
⟨2696,0x37ad9d007883841820b0054027c12208703c81a0092037014808403200c,7,0x2a2032886500d181bd83230024⟩,
⟨3399,0xf207003401800b404901d00a404201f00d8064020005,3,0x351c32c856a⟩,
⟨2696,0x69bb3a00f107083201820b0054024410e079034012406e029,40,0x3ea358400d180318c22d202940a8807e040ecc5098e6172a38c09ca0c272cee4adc08906020d560ce0040861803041b4032806510d18351c5940e0902fa13e479b0ea2001a0db43230024⟩,
⟨2696,0x34dd9d007883841900c105802a012208703c81a0092029,43,0x5658bc9972f207a27c4c5c8fd731c450e8a1a8b9c16e6433c8228a8828561b406a38f7e001a19189e28ea21e6c13e495b92ed06da05f4b1b0e092eae2ca0c6c9939175a64d85c31677184e0090ae406ab⟩,
⟨2696,0x1a6ece803c41c20c806082c015009104381e40d0049,56,0x19fc59a40f98fa106503de456918291f50661c99d997e206234ec0eb17301fae6388a1d1432286a2e705b9942b208a1b402b8058a1c6265c0cb608611510186019c0081001a4e5032313c5256e4bb41b6860202fa656cb1b0e092eae65385c31677184e0090ae406ab⟩,
⟨3169,0x6f5b537a6cce806683200f107083041600a8048823810e07903400dc052019,33,0x1f6002a33f8bec9077007e36283141976278c1b40cbf0e12330e4e509e2967702241808b1b0e092eae0090cbd997332e0060819b8081001a0fc081d92b7⟩,
⟨3169,0x34dd9d007883841900c105802a012208703c81a006e029,48,0xa3823e440408e2187e0bf8029014c02900b5c04698032fbc31841f8103b20526284c5699671fae6398c710b06172a38c09ca13c5184e59dc95b92ed06da044830106ab2c6c3824bab8b28004831fc5440182066e0204006817d⟩,
⟨3399,0x6c8b3a00f107083201820b705802a012208703c8120052019,40,0x3ec005467f17d920ee00fc1f813c60da040ec84218a1315a62e4c7318e2172a31f4cb881d61b1418a0cbb1394278a309cb3b92b702241808b1b0e092eae0090cb80c7f03040cdc040800d⟩,
⟨3645,0x33a011807883841820b7058024410e07902c00a404e019,27,0x5658bc9972f2ec650e8a1a857b16e650ac82286d0023001007bf12ed31b264e45d69936170c59dc61380242b900cdc040800d⟩,
⟨3169,0x1a6ece803c41c20c806082c015009104381e40d0029,47,0x5d8c4f8924816f8558c8230fd731ca04945ca8e780c4c37b071e881400a4600cbef198732fc351c63083371efc020400693c51d444adc976860202fa58d8704975716506364c9c8bad32402e18b3b8c27004857203558a88⟩,
⟨2696,0xd3767401e20e106403041600a8048821c0f2068,44,0x15163b384f897921fae59485ce17352ba83ea07ab0f570c3e61e4cc3997e2e602b086c6197632e231f4313086118c22a20caa18d9170c2eb4bab8e092c6c656c9e28c27004859dc95b92ed0c0405f4ae406ab⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨3169,0x3645a6ece8892c2000f107083201700b705802a0140098048821c0f206802d0100042019,34,0xb83f02faa40ec1250570314207d071898e618fa36683bb19711b141124cbb00100c8c3cd827c8112162a4bb40c1033701020034cb8196c0c4c38c0cb3085f⟩,
⟨3098,0x1b23d4d888433c19a0c803c41c20da06082e816e0b004b024411208703c81c80d005a024811406c029,27,0x40f44f893c62a5c41dc91d0edd19fc3ab80f981f518343df800693c525da64d8c9e0b9431b22e686138024256e59dcae41029⟩,
⟨3098,0xd3703c41c20c806082c015009104381e40d005a,55,0x3adc3fd81f91b4c3630cb88c7d183400681f8103b314262b4c5c8fd731cc638cc7107760eda1628567005202980460c3c98032fbc661ccbf0c611c6018989ca13c506da044830115c8162a1aac97692b72cee309c012196c32cc060819b885f15100204006817d⟩,
⟨381,0x69b81e20e106403041600a8048821c0f2068,72,0x2e665cb872d89f11f082aa0b7d133c0a2455ac84d924816f8558c47c891608a401480a60148205a40a481898ad300e60007eb98e531c45fc4bf917f4160e1a1834584410cbc19b833f06b91bfc3068c6c993c17342e5019b8182162a217ccb28a882b901aac301011202fa658c7bf0081001a19189e28c271d44009079b167709f24adc976836d⟩,
⟨1707,0xd64eb1c41210007883841b40d005802800f2068030016809203c01c0090036005,13,0x5050ec604586d31730194c36306fb0f7e32fa661ccbf1976⟩,
⟨1077,0x34de0f107083681900c1058024410e07903400a4042018,57,0xb521f501afc5be1046102220480d3952a1220197833e067e0b641aac58408f9121623f422908140eda0640029033910f222580c10081001a4e5032313c51e6c59dc95b92ed18fc65c0cb698033118661ccbf197632e265b8bf918072fe86044bf884351d4413e46138024⟩,
⟨1077,0x3c41c20c806082c015009104381e40d0018,39,0x5cc473d0e7732402e503b106f60860194470d1730040e37d82d905a410ba10d4caf8bd30b8e3df800693940c8c309c75100242cee13e495b92ed06da31f8cc3997e32ec65c4cb7017d⟩,
⟨1707,0x6b240f205a02480c405c02400f006c032005,14,0x1f28647003404980fa01631b18661ccbf19760224180819c0081⟩,
⟨1890,0xd37892c0f206803001240800290108064020005,32,0x10e09281f297d407045fccbfa04410cdc1ae4355814806d006080080646278a372cc01811202341808020033801021860bef198732fc65d8cb8996e⟩,
⟨1891,0xd37892c1900790340168032005,35,0x338c1f60e15003434f83ed818806500c7c2c48f5603e8187c0310634040e36307bf197032da60a4c3c81120670020408d06020c3031f8bef198732fc65d8cb8996e⟩,
⟨2696,0x4cc24b0a805200f407003401800b00490080034010005,7,0xfb47c2045c1a7c0ca004e809c⟩,
⟨2030,0x69bc4cc24b10c08342a007a03c81c00d006002f01500920400120064020005,36,0xaee2d483f70c481a962d9c7a88d3e151617f46710eb603e607d400b0a88305261e4c46011204945f5002003380102046830106182fbc661ccbf19760020372ccb8996e⟩,
⟨3027,0x1b50d91899c43010007883681a00c105802800f407903401800bc05802a0100070017,18,0x7838b522b222d9c7a88ebd326c2b3c5630b940b081624ae28f3630f26230cc3997e⟩,
⟨381,0x1e20e106403041600a8048821c0f2068,50,0x75b05fd03101f943f70bd304945f50c2017f62fe65fd0220867c0cfc1ae46d00e070ec6010008d06180670180821a98792fbc661ccbf0dcb32ec660ccb88c7e32de65b80be836d25da4adc27c8010010200343230c271d44009079b1677⟩,
⟨877,0x34dc24b06402a013009003c81a0030005,43,0x95c62b032606502b3c0fa0da61b9436282d78ca532fc61d8c1397dc303c661c63e980030025ff4c01997101ba0acc25a046c0b8c01d444b05b20b481714cb0085f32c63df8008197032d86598caf85c7⟩,
⟨1077,0x34de24b06401e40aa04e02380a4010005,24,0x700607c1f282570034058c1bc819010f222580c10010010219186e59803330e65f8cbb197132dc04580fa0c7e⟩,
⟨2030,0x24b07883841900c105802a01200790340168030005,57,0xece14da564851319341728083cc8f192019fe39e807d96fe08d82c20b8e85c60b8216902e285c832c0217842e84351a7835c819303281c3401880fa0da61b50081c6530d8c1efc309c751167732be171ccc1996f067431f8040982930f2661ccbf197632e265b81b69394⟩,
⟨2030,0x12583c41c20c806082c015009003c81a0030005,25,0x4ae08d823a00c808960b182c2042e865e0cdc1ae42d885b20fdc600ccc3997e32ec65c463f196e06da4e5032313c5⟩,
⟨2280,0x69b84960db04c02400d005801c00a4032005,6,0xbee1801026a06a43dd9963⟩,
⟨3027,0x69b04960a804c02400d005801c00a4032005,9,0x4d8029811b0c00195e2fb6657c56d9966⟩,
⟨3098,0x8c81e40d00550248064010005,10,0xaf9877304c08ecbee17db002018606cd01f4⟩,
⟨3169,0xda76b1f37424b04801e40d005a02c012405202100f0034010005,11,0x6008c1400dd00c60f681ed846c0c960f7c32313c5⟩,
⟨3169,0x1baad37092c15009804801e40d005a02480a4032005,28,0x4945f48008801418c201040200c1a03e83668cc10d8a1e9465d0718997032d82f4c47401820020044830119630674020430c197e⟩,
⟨3169,0xdd569b84960a804c02400f206802d0124032005,17,0xc1a1b140b2ccb817570f7a657ccb6085f10c23184cbf01120c040ce80408618⟩,
⟨3632,0x364617809401e40d005802480e006e029013809002e008,3,0x1d402bc02fe⟩,
⟨3645,0x6f5f37424b04801a00b004902200c404802100f0050010005,9,0x46c0c960f701ef832a003419189e29829⟩,
⟨3651,0x6eaf647a6ece883c41c20da06683041600a003c81a00c80580248100070029013809002e008,17,0x16742dee5bc87d08f511eaa1fec757194e17282890718167730062b38c3c9987⟩,
⟨1707,0x34dc24b07883841820b005402400f206802d0124032005,35,0x36280fa0e4319fc07cc0fa8e3d0d5601480a601480304217ccb807bb0f7a1f00cb602b60082010056d98032fbc661c6308618067402049ca0646184e04483011963⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨3651,0x34dc24b06402a013009003c81a00b405802400a4032005,31,0x147012788f90af01fec470861f00a405200de82b630f2600cbef0506330e3698cbf05ee1b1865d8cb88c7d17a6004032301120c04060819b8081⟩,
⟨3651,0x1a6e125832015009804801e40d005a02400a4032005,15,0x1360236036432bc661c3de995f32fc659831406261c860204cb80c7f⟩,
⟨1707,0x1a6e12583c41c20c806082c015009003c81a00b4005,15,0x2cc236197632bc65c43de995f18fa217c4308e430d563df89ca07ee⟩,
⟨3664,0x14803901a00b004902200e006e0290108064022005,7,0xf6c008832a0224060819b8081⟩,
⟨1707,0xd37092c1e20e106403041600a804801e40d0005,77,0x7ea124857201bf8b9e01525bc866e0fa016ce3d444ed0b4215161fe02fe8ebc1d5007d4728024a33040ad80208cfe32e81860c3b18272fb80298c2f17d23014661c63e980230006004bff17fd300665c406e99700566220819b818232d811b0345885f32cc382032f066e1c0a1ae47048db71b4037f835599630020020432313c5184e3a8879b1287250c044830107ee⟩,
⟨1890,0x69bc49607903401800920400148084032005,7,0x12800d4076206d002043010618⟩,
⟨3664,0x6f5c0d0058024811004802100a0044010005,4,0x7b60ca800d1829⟩,
⟨3681,0xfd07883b01ca0e106d03341880c105802800c004c,15,0x5b7873d159119f0647c67d993431fc6534ca616422de4592cb3b96eb⟩,
⟨3683,0x34de24b07883841b40c105802800f4079034016009204501c005c022005,25,0x4e103f8162462b0acf1ea23e847308ebd1d6c07d46220ea230f2083c67f80fb3052661ccbf198332de65d8cb8996e⟩,
⟨381,0xf107083201820b0054021c0f2068,40,0x159e16243f284e11ca00ca8731846c1c1021743b107c0056c0104c3c98292fbc661ccbf19760cfc381c30c033a32e21d8c63f196e0d56180808907ee02fa020400693940c8c309c7510024⟩,
⟨1707,0x125832015c0ac054026012007903400c0030005,12,0xb82216442e8314067465c463f196e32be0db42e38081⟩,
⟨2030,0xd3766e84960f1064030416209803c81a0032005,19,0x568c3dd01bd00821860bee0c7d300265c40a605ee066e219404089c025b02ebc6138602⟩,
⟨381,0x7883841900c1054021c0f2068,22,0x34588590cbc1ae470483680ec61fb80e286020d565584aa012d8138005f4040800d272819189e28024⟩,
⟨1707,0x1baad37092c2300f005402600f206802c0124030005,34,0x62b0257159e0c981941876304e6078c0018012ffa067c0fa0da61b9421f46c505af1e4665f8008197032d865982e285a40b64658c44b033910be657c2e38081⟩,
⟨1039,0x6f5f4dc24b078032015009803c8124030005,14,0x366840f1e4c21f40cf980332cc217ccaf85c70b8a16902d91963⟩,
⟨1039,0x69b84960f006402a01300790340124030005,19,0x5f6c3558ca53000067c43e8f23330e103c7bf197032d8659842f995f0b8e16902d91963⟩,
⟨1707,0xd4e83841b40c105d02e0160091044021c0f20710340198088024,16,0x28903f5c7d092e70fb408c0757000d278a009095b8f4b330e65f8cbb1971⟩,
⟨1741,0x69b81c20c806082c015009104381e40d0018,56,0x13c2592c7d40fa11e5a3eac1e08ab711c220483e306ab21a4572040a0a2400ee01a81a807e810e20becc3c980310fa661c6d40f3d1e4c65f8b980d8c1e965ec8cbb197118fa103c6fb0896030417042d905a40b8a217ccb18f7e001a309c012017d32cc657c2e39394⟩,
⟨2161,0x1a6f03c81c40b404901c00c4014008,4,0x13502acc1488f7e⟩,
⟨2161,0x34de24b06402a013007903880a403000a,16,0x130c19b82d90871067221e444b0646278a31f8c01998732fc65d8cb8996e⟩,
⟨2169,0xd3783200f207102d00e0010005,13,0x7db031035bc18f82911efc02040fa0d8c32e265b85598c7e⟩,
⟨2169,0xd3783841b40c805d02c014009b048821c0f207103401800b4038,32,0x1cf43f649738230189030a06440d3c1c720d4043c97351f503cb47d58ab3305232980fa0d8c1c34081c63f0f7e330e65f8cbb000d2e6037d8cb8996e⟩,
⟨657,0x34de26612583e01c20dc06d030416e0b005001c40d005a0248110014008,22,0xc900e7a17285bf87c58d3c191e32486b903280522309c7511829330e65f8cbb0ca62e6037d8cb8996e⟩,
⟨3683,0x6a744cc0e106e03681ae0c105d02c012208804381c40a2049,16,0x2dfc39e87c58d3c1fb2323c6490c881ae44f147510024256e65f8cbb1971⟩,
⟨657,0x1c20c806082c015009104381e40d0018,55,0x39e87ec8fab2dfc4ba46e70d3c18ac31206140e630d560d401488a2915ea28d457c07e210f25cc070d01f4161037d81038ca61b1817042d905a40b8a217443898793052661c793197e32ec65c463f196e0d9a3df8040800d278a3a88012017d256e657c2e39394⟩,
⟨1741,0x69b84960c10588260122018,5,0x5c125a4658ccaf85c7⟩,
⟨657,0xe1064030415009104381e40d0018,17,0x5c110a021744388f2632ec65c4cb706cd0522657c2e38081001a4e50012017d⟩,
⟨3683,0x33a024b04c01e40d00550248090032005,13,0x65116901a301f400410080306832301120c040ce00408618⟩,
⟨3687,0x1baa12583c01b409803801680a8005,3,0x35fc1120f25⟩,
⟨3738,0x6eab6459d007803841820a8048821c0f206802d0124052019,43,0x3eac72212e71b9c34f45140d000b1007f86e0856f03e635e800a86d0159c0fa008d004030ec609cbee180030025ff80a609b91cce65b0cb80d8a1cc65d5c9ca0ea2004804483010338010218600c1000d⟩,
⟨3742,0x1b4ed3767444960e106d82c014007903881a00b404902000a4032005,24,0x2b8a2c547d58c921ae42b040319876304e6000c00814c10fa2c989f993c50c04658c19c00810c3065c0cb61966⟩,
⟨3743,0x4d81d00c004001d80e004802100f006c028010,6,0xbfa84410a34194c3350b0a⟩,
⟨3738,0xdd56c8b4dc0f007083041600a8048821c0f206802d0124052019,38,0x32886480a5c5f7cbff17fd029821f474f8041008030680fa0da61b143a78cc119741e4665c0cb619661d344e5032313c5184e3a8801204f9256e04483010338010218600c1000d⟩,
⟨1985,0x3645a6cce804001f00e106082dc1600af053028013e08e0438160062021,16,0x2f265d8c92489a931c450e8c9c87c1172a2dcc5cd0c272eae0090a1415c8⟩,
⟨3742,0xdd584041c20c103c81a00b0038,3,0x2b4cb3c8fab⟩,
⟨1985,0xdebec8b3a010007083041600a8048821c0f206802d0124052019,36,0xf8228a00928d6132d807d4cb810450034362836803e81cc62ca0bab8f7e27284adc08901820080009056718790eda053002097de0c04186019c008110280634c01800d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨3743,0xdebec8b4dd9d1133092c2000e106d82c014009102d01240800240108078032005,15,0x28900100b1507be4bb832513f30c8c4f14cb18338010265c0cb61966⟩,
⟨1985,0x6c8b4dc0f007083041600a8048821c0f206802d0124052019,35,0xf94470801a02c607d06c50e9f32e065b0cb307c11d3c15f00c6814802980468020804030065f78cc38e9a272819186138024256e04483010338010218600c1000d⟩,
⟨3738,0xd9183c00f206802480a4032005,19,0x3ab81bc8065065a26a03fe0ace031a61e4c149803330e0538793197e0c040ce00408618⟩,
⟨3743,0x8540c005802000e003c01c00c8040010005,4,0x8820104bfa97dc⟩,
⟨1985,0x1a6e07803841820b0054024410e0790340124052019,55,0x2d485b38f510d7e5fd840888120ff6069c2208eb8008207d4bef001a330e0f947910f2511c221f40c681480298604cc00987731143a7ccb9997032d8659832f066e0cf819f835c8e091b401f0474d01820c8c4f146138ea2004813e40890602067002040068618⟩,
⟨351,0x6c8b58f9d012582a01300790340124032005,26,0xaf8eac304861d029880270ca21a300c403e8008201007318c1a03e836986c50f490c8c04483010338010218607049757⟩,
⟨2919,0xd9184001e00e106803341820a004f825811c07903401800b0037,14,0x725943a285a5bc87d40fa11e5a29f45428f7e1e4c61e4cc3997e⟩,
⟨3744,0xd91eb234dc10007803841820b0054027c12c09104381e40e406802c012405002400e8050018008,36,0x13e23f5cc6c9763287464f05ce0b9a16e62e50a1595c810502d9c76e92e71d5c33f80fa804800343df800693c5184e3a8895b996c10c258d8bab885f0048661ccbf1045⟩,
⟨1985,0xd3703c01c20c105802a012208703c81a0092019,42,0x62b03261d5c2b3c0c281880fca3a8010386510da01a3056703e800820100c3c98292fbc3a78cc3997e02be162871899702eae3824cb6085f10c21f0430c03381efc02049ca0646004804480068602⟩,
⟨3602,0xd7a6b1f4d812907083041600a8048821c0f206802c0158052019,25,0xe12208a3eac12506d00b06046002018762fb85f48c0018012ffa600c0080024256e1808cbd9973066e02040069966⟩,
⟨3602,0x1b2207083201820b0054024410e0790340168090029,42,0x12785760ff60460c3c97de0a38661c47c8f2511c4221c0290148029838486d30dca1b1437d40eb0b282eae659863e99710c5065d80081394004805f4089060232e665c063f8182066e02040068291⟩,
⟨3602,0x7083201820b0054024410e0790340168090029,33,0x23c0af01fec30f81631b4c3630cb880520230189863e987930065f78443886f10d8661c0a70f2632fc38480080646004805f43010182066e02040068291⟩,
⟨3602,0x69b81c20c806082c015009104381e40d0029,14,0xdf0f2632ec65c463e99661c123848006939400481f04148817d⟩,
⟨3744,0x674049611808003fc1bc0c1058028012208703c8160032008,11,0xbb8a1690450b141b4015b0040184e04480068602⟩,
⟨3804,0xd64e9b84fc0e106d03041600a805002040f20770388190080028,19,0x6538b1d8b941e5c20a05148a8b1d7a3adc7d599831e7a5ec87a5964b1f423cb0cbf1976⟩,
⟨1707,0x34dc0e106403041600a8048821c0f2068,53,0x15c52b90338c35582151d803b70b7d0e391c3414dc03b807306a03a8030f973530f25f787d419871e583cb47d58da61e4c65f85618d8c32ec1898b9819712eae3824b1b195b18fa217c4308e120f823df89e28c271d4400900be92b7022400343010291⟩,
⟨1985,0x12588142f012008c01e40d006002d01580920400148064020005,19,0x440fa03df1aec09282208ace008004d408d061800201918089060203040cdc04097d2⟩,
⟨3602,0x1a6c1258304162091,3,0x58d89699966⟩,
⟨1707,0x1a6e07083201820a8048821c0f2068,33,0x4410d72010009a87c10c6231f470918762fea5f70cc3997130006004bfe9803066e17b80a6044e1b9227003558f7e010200346138ea2004813e43010291⟩,
⟨1985,0x1a6f0bc04d81fe0fd07083041600a003c81a00a004902000dc032005,30,0xc738b9c329c1fac4ed163b101c31582fe8cff1d7a3ad80f9806506540cb4cc1996f0670020474f06180c0460a4cc3997e32ec65c4cb7164b⟩,
⟨657,0x7083201820a8048821c0f2068,65,0x19201cf42e50b8096f22b8a34f067f8c8f191032186b907c11f423ea053e8a7e04945f50bf9844110a0010408d068b2fbc181874f1987301c61dc74d0f2632fc3a7ccbb065e0cdc19f835c8e091b6e381c30c0338330665c43b18c7e32de65b8355860205224adc27c80100102003432313c5184e3a88012017d⟩,
⟨1707,0x92c1e00c8054026012007903400a4030005,7,0x65d8793197110e265b81b68081⟩,
⟨2161,0xd37092c1e00c805402601200790340168052005,24,0x3e8362871e99700298010009a996c30065f784740bd3330e3a6830c0c611c86060844b0112066e1aac0409963⟩,
⟨1585,0x69b84960f006402a013009003c81a0052005,65,0x8f8048223c462409651d7029f40ce0298065a07d404e024a3304138007b80fb023418c479e0f2018fa61d8c3417cf304e5f70c2f17d22f8a661c6c3997032e26000bff98012ffc5ff4c01997932d811b02f7014c029c659870408820cbc38246db8da01bfc21c4cb18f7e002019189e29286112c0cdc3558081⟩,
⟨1585,0x4960f006402a013009003c81a0052005,7,0x65d874d197118fc65b831886ab⟩,
⟨1707,0x4960f006402a013009003c81a0030005,15,0x3fc7930ca632ec65c42360c7e32dc17182d9036d1efc658042e8631⟩,
⟨2161,0x69b73a024b06402a013009003c81a0032005,13,0xc7d32e2057ccbb00b308d8657870487bd32be3df8cb8196c⟩,
⟨381,0x3841900c1054021c0f2068,59,0x639c5cf994e2ba85720b3a15c52de4592cb7b178e01de3e8475e8f2c1e5a03e40e6806506b660a427004c91d3c661c793197e08d865d87040e050cdc19dc33d867e0c300ce8cc199710ec631f8cb7996e10be21c430106ab10c22174318829102fa020400693940c8c4f146138024⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨657,0x1b2207083201820a8048821c0f2029,73,0x16f2241e3e849100f7915b4549c7d4057e28503a8028e0cfe05dc50d4822865003ec1b402c50e9f002828a06d303e8008004600ba8eac1d50351c0eb0d8a0c503d243230ea21df858d8704975728b6044830104f9030422e045b0337010200342e3995f13ac4e50bef1879330e318c45e8baf18fa65c44670c27004859dc97688ca32e031fc453017d⟩,
⟨2161,0x19d0125846013007902c00f4052005,10,0x3460650008005d43230602066e02042e3995f⟩,
⟨3169,0x6eaf4dd9fcce803c41d00e106082c015009104381e407a01e,15,0x4b78a1595c82aa83e8409c88f60d5e194035f06d00d1819180120b45⟩,
⟨313,0x4601e20ef07083681b00c105802a014009d048821c0f4079014808003e019,19,0x3e10bb38e641cb264805148b9406b804e404093c5184e3a880120112001a1808b3b92ed⟩,
⟨313,0x7083201820a8048821c0f2029,63,0x549caa8156f2f083ea05ab06590cb004e4aca95960ec81a7c3530c611bca37b043885281e823d00461829132ce4bb4b3b8b06175e6230bef0eb4119431f4cc3997032e2318c63f88ce114c22d845c08bd030419189e28c271d443bf077916362eae2ca0a2d80240224003430105c732be27580be9394⟩,
⟨657,0x1babce804001fc0f107403681a00c105d02c015a09104081e80f2040,15,0x59207c1961f3294650c5c31932326264d8aca95541f423de47d41547⟩,
⟨657,0x33fd9d008c03841820b0054024410e0790348160092028,48,0x28743a80148881f03062b642940f411d5c3628c3c81260ca0661c368068c25da59dccba004000823c88cc10338198a32c46578cba1efc02043230c271df858d8704975728b60090089000d0c04171ccaf939432e665c0cb60861⟩,
⟨1892,0x6d4353ba40cfee7402300e106082c012208703c81a40b0008,51,0x3e847308f792dea290c5b28a251f5033fc75e8eb705dc2dcc75001f618803110a1a9045007c1b40346058a00800ad83230c271d445d5ca2d8112001a18082e3995f27285cc0cad96771dfc3df86d30d8c1c120090c081879330e65f8cbb1971⟩,
⟨313,0x3841900c1054024410e079,49,0x17311cee39e870d05371fb201dc1a807643306661c97696771e7a65f8b980efe1e9665d8cb88c7d052218987788ef01062218443001391efc4f146138ea232b658d8704975728b665a0cad0ef2004804482e3995f13ac05f49ca000d⟩,
⟨657,0x1a6ed36674049611001e80c004e02000f0044010005,7,0x108014b08e201201af83460b28⟩,
⟨1196,0x4960e1064030415009003c81a4052005,54,0x67f0e640124648014b0b940d3e106425606a6052214a06f600de2cee062815a00f315b613605d788ca30065f78be88c7d32e0661ccb88c7f18c6233845308bd030419186138ea21de43824bab945b32c0658408906020f7a01ac236195e0b8e657c4eb1394⟩,
⟨313,0x1c20c806082a010e079,17,0xf20c4c3bc443084ac08d804e430105c732bc3824caf89d602fa00349ca0024⟩,
⟨381,0x1a6e07903c41c20c1054824410e018,15,0x3f742e0100521024bb4a76195f0b8e4adc81592c30b82658c9ca0024⟩,
⟨1196,0x34dc10007c03841bc0d406082a413e09c04b024410e018,32,0x25d85e24a5b0fd726044264a2314820b845098ada131a324663341770b7316e42e689e28c2729d8657c2e392b720564b0c2e285c132c64e500121045⟩,
⟨1892,0xdeb69b81c20d706082a412208703c81a00b005502200e003c018,30,0x29706b630e83e8056816791f5612b0a1a90d00d781b382c68f7e0c8c4f14012197b32e665c0cb6196632be171c9ca19631b50369808b000d⟩,
⟨3169,0x37adb4ed6469bb3a210007083681820bc05d02a412208703a01c40d005a02c0154092008,33,0xd180fa4062075e16401f40343070d052e304833f803192e71ae43f5ca23143e16e44f14613802429d865eccb9997032d8659895b902b258604580fa000d⟩,
⟨3399,0xdeb6d3b645a6ece883841b40c105d02a413a09104381e40e206802d0124070008,37,0x11422b8a41e06480cfe00c63430c13052e30ec61d07d00fa715a059e4b3d0fab18c253b0cbd9973258665d86518da6022c07d010e8df527283a88cb8196c32cc00900069408⟩,
⟨3645,0x1b4ed9085e40e206802c01540a004f0268124088024,8,0x1a301f4875c0c4818506098c3b1874⟩,
⟨3651,0x37adb4ed646a6c2000e106d035c1820ba054827412208703c81c40d005802a8124070024,45,0x11c521864b188a113552b8a39eca0c8e822e6a3e807d38f2c1e5a2b4071e8cfe1a765be897392e91ae4647c7eb98e631c66388c66944617344f146138ea2004853b0cbd997332e04adc81592c31b4c07d00069408⟩,
⟨1892,0x37adbaad9169b81c20c1054824410e0790340124070018,61,0xfd5313a2e5c8a390d122843f747eb907825ce33f8686052e30e83e8056816792cf43eac72180731a8e50202e006f60ec84f1461394ec32f665cc95b902b25861704cbb0ca31b4c04580fa171f1b500874751000d1bea16c82e2996300483c8c0be97b0330465d0cb8196c32cc657c2e39394⟩,
⟨3399,0x6d3b591a9b0a404001c20dc06d035c1740b0050026c12208804381a00c005a02c0124088008,9,0xe7a1fb25bf86b90d3b00c60ca00069970⟩,
⟨1196,0x6c8b4dc10007c03841820a9048821c03c018,24,0x95850d486806bc0d9c163432313c52e3e36a010e8ea2001a37d42d905c532c60090cb8196c32cc657c2e39394⟩,
⟨1892,0x1baad9169b81c20c1054824410e0790340124070018,50,0x75c021618ac33f861412e71ae43f5ca2314080b801bd82560fab159e2b40c3c98290ec86608cba0f231efc4f14a761973256e40ac96185c132ec328c6d301f4043a37d42e28ea20b64658c012000d02fa5ec0cb8196c32cc657c2e39394⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1892,0xd9169b81c20c1054824410e0790340124070018,63,0x471486192c6228457147cc089026aa33f873d92e7323e3f5cc7318e331c45be8a230e392e6a50207d405c01eac1bd8c668e1a159e2b402560b9a040461e474f19870ec83df89e28c2729d84adc81592c30b8265d86518da62e3e36a010e8ea2001a37d42d905c532c60090cb8196c32cc657c2e39394⟩,
⟨1196,0x6c8b4dc10007c03841820a9048821c06c018,26,0x2e006f6141012b095b902b258645088690a242e3e36a010e8ea2001a37d42d905c532c60090cb8196c32cc657c2e39394⟩,
⟨3651,0x69bb3a222506082a4136096048821c074036,8,0x1608427050498cd20564b0c8a10a24⟩,
⟨1196,0x6c8b4dc0e106082a412208703c81a0092018,37,0x12ee27e83f68ca28e432cf212b04f610d2211228905148a350ec85c7c6d4021d1bea3df800693c51d4465c0cb6196632be171c95b902b258617142d205b20b82658c9ca0024⟩,
⟨1892,0x34dc24b0e004001820b80580280130018,4,0xb8451185ce0c27⟩,
⟨2540,0x1b23d3767444fc0f006602d80f2058,7,0x2a147970a242b8a3df8cbf0f26⟩,
⟨3681,0xd3703841820a9048821c0f206802c0124070018,47,0x24143ec01f51d903af4cc194840fcc23d479e91c521382e9c8a109ec1e4c5be897692e725d23f5c3b218cd17343a78567000d278a309ca76195f0b8e4adc81592c30b8a65a058385a40b82658c9ca002430f2661ccbf04ac⟩,
⟨3804,0xd91e9b84fc1a80cf06403180f807903841980c1054824410e064027812403c018,38,0x3f90eae15263d049228f8421a2205051215c52132427091591892304411435e06ce0b1a19189e2802429d865c0cb6196632be171c9ca12b720564b0ccb1997d330e65f8793017d⟩,
⟨3807,0x6c8f4dd9d113f092c1980b603c81c40d006402c813c07001f,12,0xdc81ba47cc0de6146628c87970a242b8a6230cc3997e⟩,
⟨3804,0xd3704001c20c1054824410e0790340124070018,60,0x2f1e4924bbb9046290854ac8e292c62138450876f8edc042c33f869d96fa25ce4ba4c50989431723f5cc7298e631c66388c66876416e42e6800693c5184e53b095b902b25862c1c2d205c1330e65f86530f7e1e4c05f46550e611bec17142d91963004865c0cb6196632be171c9ca04ac⟩,
⟨3681,0x69b81c20c1054824410e0790340124070018,34,0x7560edb041c35e85728fa11f502b8cb3c967a1f563b70793017d1954326464b0e611efc0034cb8196c32cc657c2e38df60b8a16c8cb180242728661ccbf04ac⟩,
⟨3804,0x1a6e12584001e40c105b82a4140098048821c06c018,30,0xbc7977724925210a9592c62092471484e18e531c6638872198cd0ec82dc85cd13c5184e53b0caf85c720564b0c2e28b070b481704cb19142⟩,
⟨3807,0x1b2303f81e40ee064,3,0x3ab876d8f40⟩,
⟨1196,0x34dc0e106082a412208703c81a0092018,36,0x160842705cb98cd1fae3f687d18fa11f5059e4b3d0edc211228a457b8a3515d43984cbf197d09583df89e28c2729d8657c2e392b720564b0c2e285a40b82658c9ca0024⟩,
⟨381,0x6a774dc100070830415209104381e40d0018,45,0xa8a1e5c2890ae291422132521075e8ec004605be897392e91fae63343b20b9a001a4f1461394ec32be171c95b902b258617142e08da61b1816c8cb1802427283c980be99831e7a3d2cbd91879330e65f8cbb1971⟩,
⟨381,0x1a6e070832018209104381e40d0018,38,0x7218fda21a43e8c5120a291f423ea055496792cf405f4cc18f3d32fc5cc07a597b232ec65c463e84ac1bec17042d905a40b8a658c9e2802432cc657c2e39394256e40ac9618139⟩,
⟨1196,0x4961e108003041700b00500244110087,7,0x51187f018e7312e6288c8d9920⟩,
⟨3681,0x1a9d0f004001c20db050026c1220790340180092005,18,0x1180c481e4c34f00fe12ed25ce4ba46b90ca61cbc381c7bf1829330e65f8cbb1971⟩,
⟨3828,0x2000e106803201820ba05b024410e0790340160070018,33,0xa7d1f42288ca1d85b21fae21e49ca1879330e65f878c1003319a2e6873084ac18fc3a889e2800d184e009095b94ec20564b0ccbb17b232e265b80be8139⟩,
⟨3828,0x10007083401900c105b024410e0790340160070018,46,0x9ef94941f42471470d0a7d2098081c511943e2314510834005b10b8258bcaa30ef41efc4e503231879330e65f878c1003319a2e6873084ac18fc3a889e2800d184e009095b94ec20564b0ccbb17b232e265b80be8139⟩,
⟨3939,0xd37892c36c1a808003401820b70548280122087,21,0x179126725df4a97104929085228c719196238a511884e108b2284422480194ec32e265b881592c3⟩,
⟨3828,0x4001c20d0064030412208703c81a0070018,41,0xa901ce638d05118f7d0cfc16c873b8ca61bd83bd0ae28f631efc4e50323196f32fc6364a8b9003319a2e6873084ac18fc3a889e2800d184e009095b94ec20564b0cbd9197632e265b80be8139⟩,
⟨4157,0x353a0e106882440f20710340124036005,22,0x1e506770cf432980fd806a18900c9c0f9823019fe34f097392e91ae43df8c149836330e65f8cbb1971⟩,
⟨2929,0x100070832018209104381e40d0018,42,0x2e0140816e2511870d0fd7040e17042d90a23146a3bd07b1903d1e30400cc6698d9173439842560f7e001a4e5032313c5184e3a8801214ec256e40ac961813918fc5ec8cc3997e32ec65c4cb7017d⟩,
⟨381,0x70832018209104381e40d0018,28,0x194c19f46e70ed61dbe3ad81070fa11f503c98b3c967a2cee3eac5b8988c30f2661ccbf197632e231f8cb7017d1efc00343230024⟩,
⟨2929,0xf004001c20dc06b8340140060,3,0x5cc473d0e77⟩,
⟨3828,0x8200f207403401600ac04902200e0010006,8,0x4ae31581940326159e607cc121874⟩,
⟨3939,0x37adac710487f02000e906082a412008103c81800ba05a02a8124022005,20,0xd32029801781881d785900b258fa01e583c54cbd9973068604580fa18491c346608cba1987⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨3939,0x3645a6ed20674443a1fc0f004001c20da06082e81520a0048021c0f206802d0124070011,53,0x156e2a565288bbf1031290445645b911361ec65aa073d97351f4e3d587ab8acf15a061dccc3982730520ca86b90b711c3414b877a001032f665ccc6683431946369808b01f4043a36bc11197b01734309ca7614d627280034751002432e065b0cb30df5⟩,
⟨2888,0xd646a6c1c20dd04e81e40b00550248090022005,7,0x24867f0b48281c38681a18116⟩,
⟨2888,0xd9169b82000e106082a412008703c81a0092018,81,0x96a0b36660834c8f1532e861a8053052e30923e9ccc39827304860a41950d7216e22d204f094080d784f185011136141a43488a10a24146a1f887b18daf03e804586d30da80446087465197b01bea65d87bf000d278a3a88cbd997332e065b0cb305b2160e1690c6c98cd1734309c2e298b9315a6388ca518e3323e63983b214d60b82657c2e385c829d800901a1846c0b8c6580cb19394⟩,
⟨3939,0xd4d892c3c01d80cd04001f00f307083201740a90500260098040,13,0x16fa1a023968ae28cfe26bc2e9cbd917ae2e745cac9e28ea2⟩,
⟨4221,0x6d43647a6e0fe04001c20c105482400f207203881a00b40580248100030005,27,0x58ecb258cfe1f42363075e8f2c03e8019418e80f709c0166ccb6196632be171c1a180fb08d81718cb01963272860a4cc3997e⟩,
⟨4221,0x34dc10007903841820a9048021c0f20720340160092018,34,0x558548226c3c6083e99831e7a00342d9046c0b8c6580cb40b070b4863345cd0c270b8a6528c71876429ac1704caf85c70b90658ca7600242728661ccbf0b48⟩,
⟨4221,0x69b82000e1064030410e0790340160092018,59,0x55d478f8f180b360a6021416e52df434f80fe009d19c413845148a3519fc2b387a58f4120fa3d8c07d8f7e001a65c0cb6196631ce64345cd0c270b8a62b4c71191f31cc1d90a6b05c132be171c2e414ec00480d0c23605c632c0658c9ca197c2fa260a4c3c998732fc2d200be8139⟩,
⟨4222,0x3647ac70f804001e40ec06802c0152070,4,0x2b2a3c7c78c197c⟩,
⟨4230,0x1b23d6469b84601f00f006682000f207083681b00d006082e81520a004d82400c0049020006c030005,33,0xe6a1cde1b387d082991a34166c83f0f02079e024826e81f31c3433f873b8e5b32e065b0cb314d632be171c1a1846c0b8c6580cb193942fa260d8cc3997e⟩,
⟨4288,0x6c8f5919d10d403c81c20d105d02e01600a904381c0092011,15,0x2a067f07e62dd6152089b0f1f1e300034cb8196c32cc65f0cc3997e⟩,
⟨4391,0x3757ac8cdd668f2ec2210f006682000f207083681b00d106082e814009b03c81c40d006002600c0022008,19,0xfc014d920528101b389e3143a2e4425747390cd919fc65b0cb3195f31685f44cc38d72⟩,
⟨2888,0x34dc100070832018208703c81a0092018,75,0x482890c0f022dca259469d8423082823d447088ee03061f9802406bc0b1a0a6414c0092224e166c8600d72210c32a86530dec20fa61b0be8998732fc2d201a18f7e001a19189e28ea232e065b0cb30df60b6411b02e3196002fa65a058385a431ce63345cd0c270b8a62b4c71189431c6647cc73193431ca1d90a6b05c132be171c2e4196329d804e40121394⟩,
⟨2562,0x353ba6e11286781c20dd06082a410e0790340160090018,40,0x1404289053e8fa10b803198b79140e22b233fc75e81f603f214cc70d0f7e29d86598a6b05c132be171cc668da6022c36302d9196300484e5000699831e7a3d2cbd91879330e65f8cbb1971⟩,
⟨4221,0x6b1f53a1fc0d404001c20dc06883041600a904381d00e0068,19,0x85c67f8ebd29285bac8ac91361e3e3c6000694ec32f865f8cbb19831e7a3d2cbd91971⟩,
⟨4230,0xdd589f84521fe0fe04001fe0f607903841bc0dc06683041600a9050021c0f804c,12,0x2ca45e3caea11352eee5714b1d164b19c63e840120fa9⟩,
⟨4230,0xd4e88a44421fe0f004001c20dc06b83501820b0054828010e07903881a0098030,26,0x6a50eb712de25887960fa6210c5ccc73d972212ba34f0b7d16e519fe6528cbf19761e7a3d2cbd919711ae42dc47510024⟩,
⟨2562,0x1a9dd3704001c20c1054824010e0790340160090018,53,0x164022b2592c75e8fa1042c2240843059b20fa2dc4501000d1d4465c0cb6196631ca63345cd0c273172653cc71194a31c6647cc73076429ac1704caf85c70b9053b0b980df60b8a36a06d30d8c0b64658c0121394330e65f8cbb19831e7a3d2cbd91971⟩,
⟨4288,0x1ac9118078033410007083681b00d706a03401740a004d81e40d0060,17,0xa291c6c2a407d096fa28325bf87d413c61cf0396c7398e6b16e25ec8cbf1976⟩,
⟨4391,0x6a774dd9d10d404001c20da06882e81700b0054828010e0700220100028011,20,0x124006867f83500fcc5bac5b911361e3e3c60006997032d86598bd9197c330e65f8cbb1971⟩,
⟨4392,0x6a7446022911087f83c019a08003841b00d706a03041740b0054828010e07903881a0098030,8,0x1cb8421867f93c51d440090bd91971⟩,
⟨2562,0x1a6e08003841900c104381e40d0018,79,0x489c90c120a11ea23b80e18e721cf65c887d4178722b252104b20ebd1d6e0858894059b224e35c88600d9b187637b0501186c306c660ccc381161b503cf4cbf17301b183d2cbd9197632e231f45a4191f3128653cc5698cd31ce6394c7318e331c42e683b2000d278a309c75114ec32cc17206fb05b20b8a5358caf85c7027211b02e3196002fa65a058385a40b82658c9ca0024⟩,
⟨2888,0xd63892c2020f207083040f207203801a00b405802a8124022005,20,0x19b63e2c69f04e10650018c4480a2930523e8453819871e3e3c3c75119732cee59e41a181f4⟩,
⟨1215,0x3645a6e12584041c20c105482400f206802c0124030005,30,0xcba1987330460a425f80f70b362d200fa021d1e925ec06fa8c271d4465cccb8196c32cc657c2e385c50b6411b02e3196032c64e50b3d1679⟩,
⟨1215,0x1a6e12584041c20c105482400f206802c0124030005,25,0xf41167837384b48aeb30f213802cd8fa815a6661c6e78f2632fc12fc613846c0b8c6580cb193941f5659dcb3d1679⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨1215,0xd37092c2020e106082a41200790340124030005,32,0x19c434f87a0895b12bc25a451484e00b363ea05380f26194a328c25f8f7e184e65c0cb6196632be171c2d9046c0b8c6580cb193941f5659dcb3d1679⟩,
⟨1215,0xd3703841900c104381e40d0018,34,0x7c584f1098625a4514859b1f502a38793197e1e9665d8cb88c7d097e59e4b3d16771f56280823605c632c0658c0068c271d44009009c996632be171c9ca017d⟩,
⟨2562,0x353a24b08003c41d00e106d82e01600a904c024010e06802c0124080018,29,0x1136174655d866d8cff1a7c03ec19401f408d80d386c6068427e617102e29439282e381c0068646278a3a88bd91829330e65f8cbb1971⟩,
⟨2876,0x358fa9d08003841b80da06b83041520a004381d00e0068,18,0x83e8b71319a6538c900b9a2878309c751002429d83c60a6d0f1f32f865d8bd91971⟩,
⟨2562,0x353a100070830415209004381e40e006802d0160092018,45,0xb8f27b4639cc59158619fe34f007d832808d80d382df942528042cf070d01f41b4c5cc01038d8c1bec3df800693c53052661ccbf0a0229b43c7ccb8196c32cc657c2e3997c1e3065d8bd9197129d8309c0121394⟩,
⟨2562,0x36a1a9d08003841820a9048021c0f20700340160092018,42,0x498952512225208c9b1159226c41f8abb020f2dd633fc07d846c0b18197833706b90b6216c850114da1e3e3c600068646278a0090a76197032d86598caf85c727285ec8cbe1829330e65f8cbb1971⟩,
⟨2888,0x6eaf37624b11884001c20da06082c01520a003c81c40d0058,9,0xa7d1f42288ca1d8b9431ce309cc3c9987⟩,
⟨2979,0x69bc3f81a808003201820b0054822010e07903881980b4024,23,0x5250b3a11c51e043e848a187db04183b3875b14ec1e8e363070d020718fc3df8cc3997e32ec65c4cb7000d⟩,
⟨2888,0x69bf37610007083681900c1058028010e07903881a00b4058,43,0x5b947970d3c1a7c37385148c4818ac29b45d1807306a007f01478d7216e26538c900b48319a2e680408c271d440090a760139305261e46d30e1a040e31f87bf198732fc65d8006971d1b503630cb8996e⟩,
⟨4221,0x92c1c20c105082400e2010,3,0x117ca129402⟩,
⟨2888,0x2000e1064030410e07903401680b0018,25,0x45f0d041a004310b4820fa658023085c608d803fc00693940c8c4f1401208db1404660ccb78c7e32dc12fc0be8139⟩,
⟨2562,0x100070832018208703c81a00b0018,31,0x3bc7960f2d06b613e027004cc08d8163032f066e0d7216c85a40a02010200349ca0646278a009009c817d18fc660ccb7997e32ec65c4cb704bf⟩,
⟨2888,0x1b50d63ea7737624b08003841b40c105d02a414007a03c81c00d005c0250124022005,19,0x83c07c907e09c23e14c9b0ba828782e5861394ec10c4236c78c0f1f32f865d8bd91971⟩,
⟨2984,0x4960e106082840b6018,4,0xb605094a011394⟩,
⟨4392,0x69bc4fe24b08003fc1c20da06c03401820b005482800e206802480c0022005,23,0x25442160fa1014050ec3bc18e7324039e0b8096fa1a7c309c75114ec2fa261b0cc3997e32ec65c4cb704e0⟩,
⟨4392,0x34df976133092c2000e106d03601a00c105802a414009003d01e40e206802e0124060005,21,0x19201c681de0688072d19c444a06138ea229d865bcbe8998732fc65d8cb8996e1e6c0734270046c⟩,
⟨381,0x8003841900c104381e40d0018,54,0x1938eb61a7808580f996e519c044a007c84f809c013305a40ba8068611b02c608620cbc19b833b867e0d7216c42d90e070cf432986f60a021efc003432313c50048236c09c997032d86598caf85c7272805f463f198332de60a4cc3997e32ec65c4cb704bf⟩,
⟨381,0x3841900c104381e40d0018,28,0x194c19f46e70ed61dbe3ad81070fa11f503c98b3c967a2cee3eac0be988c30f2661ccbf197632e231f8cb704bf1efc00343230024⟩,
⟨1215,0x19d10f804001ce0b005781e40d20490120050022005,18,0x54198719fc65d0ac599821d6e55b46628caf19943df8cb9997032d8659877e0edd⟩,
⟨2562,0x4001c20c8060821c0f2018,50,0xacb1127188055b47720eb71dfc3d2ccbb197118fa12fca958edd29041f98236149a0a9044d82dd1031319a64d85b90b9628783df80068c2729d83bf077819660b9017142e31960160e1690a6b05c132c60090caf85c7272804e4779017d⟩,
⟨381,0x1c20c8060821c0f2018,12,0x18fa65c46618efe2cee28080be996632be171c7bf1394⟩,
⟨2562,0x1a6e12587802000f8070836c1900b00500260122040,14,0x57d98e72b8a644097713601cbc397c59313f32eae4f147511963⟩,
⟨2888,0xd4030417a0ba0548280122087,10,0x8c594a920984264a041547291a53b081592c3⟩,
⟨4392,0x358e0f003801a00b40580280124010005,5,0x1829330e018c7918f22⟩,
⟨4393,0x4960e106d034413009103c81c00d005a0248100032005,27,0x110402580400586399cbfb17dd330e60a0c121829065007cc6800d3d22504bb497392e91ae43a8808906020670020430c04f9⟩,
⟨4405,0x49610006d03401820ba0548280122087,10,0xa230fd716904f1481598cd1734309c96194ec⟩,
⟨4611,0xdd56b1c3500b8054824410e070,4,0x21463c8ccba1973⟩,
⟨4393,0x34dc10007083681820a9048821c0f20700340168092019,46,0x6c38f1803e80560010001a2fbc661c90183f00fcc40e88e490991c8665c0c50904c209265b0c73118a32cc510834016362a8c2c9489a91291bec4e5032313c502240ce0040800d205663345cd0c2700484b0ca7612b7⟩,
⟨4393,0x1a6e08003841b40c1054824410e07903801a0092019,36,0x3e60ca867f182932ec661c793120325da4b9c6b919701fae65b0345868632cc197835c8e09225219189e283380102003430c1963205663345cd0c2700484b0ca7612b7⟩,
⟨3169,0xdd56b1f4dc10007083681820ba054824410e0790340168092019,39,0x1a303288c610a606098c1481f41b4c01001618063043a0184cc10df532ec3d28cba197e2728191875101120c040ce0040800d0c3044a45a418cd1734309c96194ec1ae444d495b8024⟩,
⟨4664,0x37ae0ce06601e40d005a0280124032005,19,0x312066c0d741b1807cc0fa0585159c01940fe032a023461e4c1497de0c040ce00408618⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨3169,0x34dc10007083681820ba054824410e0790340168092019,45,0x588159e35d83f2804b002a2b3822083e800800b0c08d18772fec5f74c1398283048608c194196603e665b06800d3d32e03184cc3923825ce4ba46b911352728309c75100240224180819c0081001a186027c92b7⟩,
⟨4728,0x1e80db06a01f00e106403041760a9048821c0e206802c0124028008,38,0xc14001906540fc00f9903a1924340497715c5209c5e44b5994840fcc5be88e490993142412082618e6231451089f013dc27bc1a00aa3000d0c8c4f1401214ec256e40ac9618f36⟩,
⟨3169,0x34dc100070832018209104381e40d0049,52,0x2d665e3ca4212490d10548084c92c621384508ae28f8416e45be8c7198e20cbc19f835c8e0925ce4ba4a230c61226a2d2093c0f362252648cc6698d91734280825612c320564adc7bf13940c8c4f14613802429d804e408903380102003430c017d⟩,
⟨89,0x34dc24b080036c1900c105482601200790340124032005,47,0x3e80ac38f151e483d4467f04e01ae4016407d997400c235d8c3b9826330e3d24cbb197018345f70bed97d82fbc02cccb600b208d85358cb307bb2eaa4fbc34213f32eae381c7bf0646278a180819c00810c30658c9439286⟩,
⟨4393,0x3755ac7d37092c2000da06803041740b0054828013009004381e40e00680300168092019,24,0x2a4c55b473195960fcc5dfcc9b021d226c4564a1e114b330437d478a8f2532e865f80069286319a2e6861394ec⟩,
⟨4729,0x1bd7d7b6b1f4dd9d10f007602000f307083401900a905002600f20600248100032005,15,0x8086c20e1a0ade39dc512135e174e5ce8b958f7e02345f783010618⟩,
⟨4779,0x1a6ece888c035010007903c41a00ba05c02c0152087,9,0x15262ada5208bbc9596226c4564a8a9936⟩,
⟨4393,0xd63e9b82000e106803201820ba058028010e07903801a00b4049,36,0x1c342dc429a01f4046605686fa8f26255649e4c9007780f7a0b0cbef198722523a8808906020670020430c18cd321a2e6861394ec1bec0164630817d027200909ca000d⟩,
⟨4830,0x69b049622506d02a413009003c81a00c005a0248100032005,26,0xae28cdb174e5eb869f022309bc35d816c80fb159c11b0c3b982632bc3068bee17db2fb0657c56d99660c040ce00408618⟩,
⟨4914,0x353624b0d403841b40d105c02c0152098048021c0f20700340168092019,34,0x1f7052e002a1f48c120da603e61f9875e0063043a33f889b1159330437d4cbb0f1532e865f8cc392382dd65bf08940d721d44044819c0081001a18609431970⟩,
⟨4919,0x69bb4da24b06d032017609804801e40d006002d0124032005,16,0x1bea08740598c1a08d80104b1a87ba1efc180819c00810c30658ccb8196c⟩,
⟨4393,0x1a6e08003841900c1058028010e07903801a00b4049,18,0x8949332319a65c0cb6133725bc2e68a760c2700b204e4630817d1d4400909ca000d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<102 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7a00f001d8039007000dc01b0035006800cc0190031052200c0017802e005a00b00158e5000543a7c01480281510009c0130025004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xfa01f003d807a00f201e003b807600ea01d0039807200e201c0037806e00da01b0035806a00d201a0033806600ca0190031806200c244a0030005f00bc017402e005b00b4016002b8056086a015402a005300a40144028004f009c013402580490090011c02300450088306802180420082010001f803e else 0x17802ec05d00b9017002dc05a80b4016602c805880b0015e02b805680ac015602a805484bf0150029c05300a50146028848901070140027c04f009d0138026c04d00990130025c04b00950128024c04900910120023c047008d0118022c04500890110021c3618086010a021004180820102020003f807e)) else (if page<4 then 0x1f803ec07d00f901f003dc07b00f501e803cc07900f101e003bc07700ed01d803ac07500e901d0039c07300e501c8038c07100e101c0037c06f00dd01b8036c06d00d901b0035c06b00d501a8034c06900d101a0033c06700cd0198032c06500c90190031c06300c50188030c06100c1018002fc05f00bd else (if page<5 then 0x27a04f009d813a025004e009b8136026a04d0099852a026204c0097012d025804ac0950129024e18c0093036d0d56103c092012302440484090011f023c047408e0e310234046408c0117022c045408a011302240444088010e021a0430085810a0212042008301050208040c0810101020003fc07f00fd else 0x2d805ac0b5016902d0059c0b3016502c840f40b1816202c21fb83b1815f00b2058099b923802bc05740ae015b02b449e496f012502b205600ab87c102ac055474d015402a605480a888e817a605400a7814e029a05300a5814a029205200a38146028a398c3b101440286050821e003a0282050009f813e))) else (if page<9 then (if page<7 then 0x35406a40d401a7034c06940d201a3034406840d0019f033c06740ce019b033406640cc0197032c06540ca0193032406440c8018f031c06340c6018b031406240c40187030c06140c20183030406040c0017f02fc0130322017c02f605e80bc817802ee05d80ba817402e612180b9017102e005bc0b7016d else (if page<8 then 0x3d607a80f481e803ce07980f281e403c607880f001df03bc07740ee01db03b407640ec01d503a8074c0e901d103a0073c0e701cd0398072c0e501c90390071c0e301c50388070c0e101c1038006fc31881be037a06f00dd81ba037206e00db81b6036a06d00d981b2036206c00d781ae035a06b00d58871 else 0x450089c11302250448088c11102210440087c10f0e67043a087010d821a0432086010b8216042a0850448021304240844108020f041c0834106020b041408247308208040e0818102820404060808100820003fe07f80fe81fc03f607e80fc81f803ee07d80fa81f403e607c80f881f003de07b80f681ec)) else (if page<10 then 0x4d0099c133026504c8098c131026104c0097c12f025d04b8096c12d025904b0095c12b025504a8094c129025104a0093c127024d0498092c12502490490091c12302450488090c1210241048008fc11f023d047808ec77a023a047208e011b8236046a08cc1190231046008bc117022d045808ac1150229 else (if page<11 then 0x5520aa015382a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a50149829205200a3c147028d05180a2c145028905100a1c143028505080a0c1410281050009fc13f027d04f809ec13d027904f009dc13b027504e809cc139027104e009bc137026d04d809ac1350269 else 0x5ca0b9017182e205c00b7c16f02dd05b80b6c75002da05b20b6016b8d6105ac0b5416a02d305a40b4471802d0059e0b3893c02cd025e0b3016582ca05920b2016382c6058a0b1016182c205820b0015f82be057a0af015d82ba05720ae015b82b6056a0ad015982b205620ac015782ae055a0ab015582aa)))) else (if page<18 then (if page<15 then (if page<13 then 0x64c0c94192032306440c84190031f063c0c7418e031b06340c6418c0317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307060c0c14182030306040c0418002ff05fc0bf417e02fb05f40be417c02f705ec0bd417a02f305e40bc417802ef05da0bb017582ea05d20ba017382e6 else (if page<14 then 0x6ca0d901b1836206c20d801af835e06ba12341ae035b06b40d641ac035706ac0d541aa035306a40d441a8034f069c0d341a6034b06940d241a40347068c0d141a2034306840d041a0033f067a0cf019d833a06720ce019b8336066a0cd0199833206620cc0197832e065a0cb06a3832b06540ca41940327 else 0x74c0e941d203a307440e841d0039f073c0e741ce039b07340e641cc0397072c0e541ca039307240e441c8038f071c0e341c6038b07140e241c40387070c0e141c2038307040e041c0037f06fc0df41be037b06f40de41bc037706ec0dd41ba037306e40dc41b8036f06dc0db01b5836a06d20da01b38366)) else (if page<16 then 0x7cc0f941f203e307c40f841f003df07bc0f741ee03db07b40f641ec03d707ac0f541ea03d307a40f441e803cf079c0f341e603cb07940f241e403c7078c0f141e203c307840f041e003bf077c0ef41de03bb07740ee41dc03b7076c0ed41da03b307640ec41d803af075c0eb41d603ab07540ea41d403a7 else (if page<17 then 0x84e10982128424084610882108420083e107820e841c0836106820c8418082e105820a8414082610482088410081c1034206040b081410242040407080c101420204030804100420003ff07fc0ff41fe03fb07f40fe41fc03f707ec0fd41fa03f307e40fc41f803ef07dc0fb41f603eb07d40fa41f403e7 else 0x8d211a0233846608ca1190231846208c2118083e845f08bc117422e045b08b4116422c045708ac115422a045308a41144228044f089c1134226044b089411242240447088c111422204430884110421f843e087a10ec21d0439087010dc21b0434086610c82188430085e10b8216842c085610a82148428))) else (if page<21 then (if page<19 then 0x95412a425404a7094c129425204a309441284250049f093c127424e049b0934126424c0497092c125424a049309241244248048f091c1230245848a0912122024384850908120c2410481090011fc23f047d08f811ec23d047908f011dc23b0475224e11d0239847208e211c0237846e08da11b0235846a else (if page<20 then 0x9d813ac27504e909d0139c27304e509c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d509a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c50988130c26104c1098012f825e84bc097612e825c84b8096e12d825a84b4096612c825884b0095e12b825684ab else 0xa5814ac29485280a4e149829285240a46148829085200a3e147828e851c0a36146828c85180a2e145828a85140a26144828885100a1e1438286850c0a16142828485080a0e141828285040a061408280850009fe13f817084fd09f813ec27d04f909f013dc27b04f509e813cc27904f109e013bc27704ed)) else (if page<23 then (if page<22 then 0xad815ac2b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2ab05550aa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a105410a8014fc29f053d0a7814ec29d05390a7014dc29b05350a6814cc29905310a6014bc297052d else 0xb5816ac2d505a90b50169c2d305a50b48168c76e05a20b4216802cf859e0b3a16702cd859a0b32165c2cb05950b28164c2c905910b20163c2c7058d0b18162c2c505890b10161c2c305850b08160c2c105810b0015fc2bf057d0af815ec2bd05790af015dc2bb05750ae815cc2b905710ae015bc2b7056d) else (if page<24 then 0xbc8178c2f105e10bc0177c2ef05dd0bb8176c2ed05d90bb0175c2eb06000baa17502e985d20ba217402e785ce0b9a17302e585ca0b9217202e385c60b8a17102e185c20b821d902e005bf0b7c16f42de06cd0b7616e82dc85b80b6e16d80be8a04117416d42da05b30f3c2ea02d905b10b6016bc2d705ad else 0xc4c189431206230c441884310061f0c3c187430e061b0c34186430c06170c2c185430a06130c241844308060f0c1c1834306060b0c14182030386060c0a181030186020c0217fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f50be817cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f305e5))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then 0xcd219a033386660cca199033186620cc2198032f865e0cba197032d865a0cb2196032b86560caa195032986520ca21940327864e0c9a1930325864a0c92192032386460c8a190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b06350c6818cc319062f0c5c18b4316062b0c5418a43140627 else (if page<27 then 0xd521aa035386a60d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d321a6034b86960d2a1a5034986920d221a40347868e0d1a1a30345868a0d121a2034386860d0a1a1034186820d021a0033f867e0cfa19f033d867a0cf219e033b86760cea19d033986720ce219c0337866e0cda19b0335866a else 0xdd81bac37506e90dd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cc0d961b2836486c80d8e1b1836286c40d841b0436006bf0d7c1af435e06bb0d741ae435c06b70d6c1ad435a06b30d641ac435806af0d5c1ab435606aa)) else (if page<29 then 0xe581cac39507290e501c9c39307250e481c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b07150e281c4c38907110e201c3c387070d0e181c2c38507090e101c1c38307050e081c0c38107010e001bfc37f06fd0df81bec37d06f90df01bdc37b06f50de81bcc37906f10de01bbc37706ed else (if page<30 then 0xee41dc43b8076f0eda1db03b5876a0ed21da03b387660ec21d803af875e0eba1d703ad875a0eb21d603ab87560eaa1d503a987520ea21d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc39907310e601cbc397072d else 0xf661ec83d887b00f5e1eb83d687ac0f561ea83d487a80f4e1e983d287a40f461e883d087a00f3e1e743ce079b0f341e643cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c6078b0f141e243c407870f0c1e143c207830f041e043c0077f0efc1df43be077b0ef41de43bc07770eec1dd43ba0773))) else (if page<34 then (if page<32 then 0xfe41fc43f807ef0fda1fb03f587ea0fd21fa03f387e60fca1f903f187e20fc21f803ef87de0fba1f705d187db0eca1f683ec87d80fae1f583ea87d40fa61f4871e87d10fa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c3e107c00f7e1ef83de87bc0f761ee83dc87b80f6e1ed83da87b4 else (if page<33 then 0x106620c84188830105e20b8416882b105420a44140827104c2094412082310442084410081f103c207440e081b1034206440c0817102c205440a081310242044408080f101c2034406080b101420244040807100c201440208031004200440007ff0ffc1ff43fe07fb0ff41fe43fc07f70fec1fd43fa07f3 else 0x10e821cc439087010de21b8436886c10d621a8434886810ce2198432886410c62188430886010be217842e885c10b6216842c885810ae215842a885410a621484288850109e2138426884c109621284248848108e21184228844108621084208840107e20f841e883c107620e841c8838106e20d841a8834)) else (if page<36 then (if page<35 then 0x116c22d445a08b3116422c445808af115c22b445608ab115422a445408a7114c229445208a311442284450089f113c227444e089b1134226444c0897112c225444a089311242244447888e111a2230445888a111222204438886110a221044188821102220043f887e10fa21f043d887a10f021dc43b0875 else 0x11f223e047b88f611ea23d047988f211e223c047788ee11da23b047588ea11d2239c47308e511c8238c47108e111c0237c46f08dd11b8236c46d08d911b0235c46b08d511a8234c46908d111a0233c46708cd1198232c46508c91190231c46308c41186230846088c0117e22f845e88bc117622e445c08b7) else (if page<37 then 0x127424e449c0937126c24d449a0933126424c4498092f125c24b4496092b125424a44940927124c2494492092312442484490091f123c247448e091b1234246448c0917122c245448a091312222440487890e121a2430485890a121224204838906120a241048189021202240047f88fe11fa23f047d88fa else 0x12f225e04bb897612ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af895e12ba25704ad895a12b225604ab895612aa42184aa095312a425444a8094f129c25344a6094b129425244a40947128c25144a20943128425044a0093f127c24f449e093b)))) else (if page<44 then (if page<41 then (if page<39 then 0x137426e44dc09b7136c26d44da09b3136426c44d809af135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44bd897a else (if page<40 then 0x13f627e84fc89f813ee27d84fa89f413e627c84f889f013de27b84f689eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee0e4313b627684ec89d813ae27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb else 0x147a28f051d8a3a147228e051b8a36146a28d05198a32146228c05178a2e145a28b05158a2a145228a05138a26144a28905118a221442288050f8a1e143a287050d8a1a1432286050b8a16142a28505098a12142228405078a0e141a28305058a0a141228205038a06140a280c5008a0013fe27f84fe89fc)) else (if page<42 then 0x14f82d9c53d8a7a14f229e053b8a7614ea29d05398a7214e229c05378a6e14da29b05358a6a14d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a5114a0293c5270a4d1498292c5250a491490291c5230a451488290c5210a410094290051f8a3e else (if page<43 then 0x15782aec55d0ab915702adc55b0ab515682acc5590ab10ea02ac05578aae155a2ab05558aaa15522aa05538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9a15322a6054b8a96152a2a505498a9215222a405478a8e151a2a305458a8a15122a1c5430a8515082a0c5410a81150029fc53f0a7d else 0x15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba00508ae715cc2b945720ae315c42b845700adf15bc2b7456e087915b62b6856c8ad815ae2b5856a8ad41d3c2b4c5690ad115a02b3c5670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac115802afc55f0abd))) else (if page<47 then (if page<45 then 0x16742ce459c0b37166c2cd459a0b3316642cc45980b2f165c2cb45960b2b16542ca45940b27164c2c945920b2316442c845900b1f163c2c7458e0b1b16342c6458c0b17162c2c505898b1216222c405878b0e161a2c305858b0a16122c205838b06160a2c105818b0216022c0057f8afe15fa2bf057d8afa else (if page<46 then 0x16f80bb85bd8b7a16f22de05bb8b7616ea2dd05b98b7216e02dbc5b70b6d16d82dac5b50b6916d02d987b18b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d3c5a70b4d16982d2c5a50b49168e2d185a28b4416862d085a08b40167e2cf859e8b3b else 0x17782eec5dd0bb917702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba9174e2e985d28ba417442e845d00b9f173c2e745ce0b9b17342e645cc0b97172c2c545ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b8417062e085c08b8016fe28085bf0b7d)) else (if page<49 then (if page<48 then 0x17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf217e22fc05f78bee17da2fb05f58bea17d22fa05f38be617ca2f905f18be217c22f805ef8bde17ba2f705ed8bda17b22f605eb8bd617aa2f505e90bd117a02f3c5e70bcd17982f2c5e50bc917902f1c5e30bc517882f0c5e10bc117802efc5df0bbd else 0x187c30f461e0c3b187430e461c0c37186c30d461a0c33186430c46180c2f185c30b46160c2b185430a46140c27184c30946120c23184430846100c1f183c307460e0c1b1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06180a30106018c02180230005ff8bfe) else (if page<50 then 0x18fe31f863e8c7c18f631e863c8c7818ee31d863a8c7418e631c86388c7018de31b86368c6c18d631a86348c6818ce31986328c6418c631886300c5f18bc317462e0c5b18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346260c4b189431246240c47188c31146220c43188431046200c3f else 0x197a32f065d8cba197232e065b8cb6196a32d06598cb218c232c46580caf195c32b48948cac195632a86548ca8194e32986528ca4194632886508ca0193e327864e8c9c1936326864c8c98192e325864a8c94192632486488c90191e32386468c8c191632286448c88190e32186428c84190632086408c80)))))) else (if page<76 then (if page<63 then (if page<57 then (if page<54 then (if page<52 then 0x19fa33f067d8cfa19f233e067b8cf619ea33d06798cf219e233c06778cee19da33b06758cea19d233a06738ce619ca33906718ce219c2338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd219a233406678cce199a33306658cca199233206638cc6198a33106618cc21982330065f8cbe else (if page<53 then 0x1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b06958d2a1a5234a06938d261a4a34906918d221a42348068f8d1e1a3a347068d8d1a1a32346068b8d161a2a34506898d121a2234406878d0e1a1a34306858d0a1a1234206838d061a0a34106818d021a02340067f8cfe else 0x1afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b00d5f1abc35746ae0d5b1ab435646ac0d571aac35546aa0d531aa435446a80d4f1a9c35346a60d4b1a9435246a40d461a8a35106a18d421a82350069f8d3e)) else (if page<55 then 0x1b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4636886d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d80 else (if page<56 then 0x1bfa37f04be0dfb1bf437e46fc0df71bec37d46fa0df31be437c46f80def1bdc37b46f60deb1bd437a46f40de71bcc37946f20de31bc437846f00ddf1bbc37746ee0ddb1bb437646ec0dd71bac37546ea0dd31ba437446e809ec1b9e37386e68dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc0 else 0x1c7e38f871e06091c7638e871c8e381c6e38d871a8e341c6638c87178e2e1c5a38b07158e2a1c5238a07138e261c4a43007120e231c4438847100e1f1c3c387470e0e1b1c34386470c0e171c2c385470a0e131c2238407078e0e1c1a38307058e0a1c1238207038e061c0a38107018e021c0238006ff8dfe))) else (if page<60 then (if page<58 then 0x1d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d05b88e731ce439c47380e6f1cdc39b47360e6b088039a87348e681ccc39947320e621cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394c7290e511c9e39387268e4c1c9639287248e481c8e39187228e441c8439047200598 else (if page<59 then 0x1d863b087608ec01d7e3af875e8ebc1dbe3aec75d0eb91d703adc75b0eb51d683acc7590eb11d603abc7570ead1d583aac7550ea91d503a9c7530ea51d483a8c7510ea11d3a3a7074d8e991d30029074b8e961d2a3a507498e921d223a407478e8e1d1a3a307458e8a1d123a207438e861d0a3a107418e82 else 0x1e043c047800eff1dfc3bf477e0efb1df43be477c0ef71dec3bd47798ef21de23bc04eb0eef1ddc3bb47760eeb016c3ba87748ee81dce3b987728ee41dc63b887708ee00edc2cf076f0edd1db63b6876c8ed81dae3b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b287648ec81d8e3b187628ec4)) else (if page<61 then 0x1e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f351e683ccc7990f311e603cbc7970f2d1e583cac7950f291e503c9c7930f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f191e303c5c83f0f161e2a480c78a0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f03 else (if page<62 then 0x1efc3df409c8f7c1ef6075c7bd0f791ef03ddc7bb0f751ee83dcc7b90f711ee03dbc7b70f6d1ed83dac7b50f691ed03d9c7b30f651ec83d887b08f601ebe3d787ae8f5c1eb63d680878f591eb03d5c7ab0f551ea83d4c7a90f511ea03d3c7a70f4d1e983d2c7a50f491e903d1c7a30f451e883d0c7a10f41 else 0x1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf1f5c3eb47d60fab1f543ea47d40fa71f4c3e947d20fa31f443e847d00f9f1f3c3e747ce0f9b1f343e647cc0f971f2c3e547ca0f931f243e447c80f8f1f1c3e347c60f8b1f143e247c40f871f0c3e147c20f831f043e047c00f7f)))) else (if page<69 then (if page<66 then (if page<64 then 0x1ff83fec7fd0ff91ff03fdc7fb0ff51fe83fcc7f90ff11fe03fbc7f70fed1fd83fac7f50fe91fd03f9c7f30fe51fc83f8c7f10fe11fc03f7c2560fde1fba3f707ed8fda1fb23f607eb8fd614d23f547ea0fd31fa43f447e80fcf1f9c3f347e60fcb1f943f247e40fc71f8c3f147e20fc31f843f047e00fbf else (if page<65 then 0x207640e881c9038206e40d881a9034206640c88189030205e40b8816902c205640a88149028204e40988129024204640888109020203e407880e901c2036406880c9018202e405880a901420264048808833e2020403c807100d2018402c80510092010401c80310052008400c801100120003ffc7ff0ffd else 0x20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c833106520c8418c831106120c0417c82f105d20b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d2098412c82510492090411c82310452088410c8211041208040fc81f103c)) else (if page<67 then 0x217442e485c10b7216c42d485a10b3216442c485810af215c20b085690ac215642a885490a8214e429885290a42146428885090a0213e427884e909c2136426884c88c52130425c84b10952128424c84910912120423c847108d211844d45a4108b211442248441087210a4210841908221020784840107f else (if page<68 then 0x21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e821ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090bf217c42f485e10bb else 0x227e44f889e913c227644e889c9138226e44d889a1133226444c4898112f225c44b4896112b225444988929124224644888909120223e447888e911c2236446888c9118222e445888a9114222644488889110221e4438886910c221644288849108220e4418882910422064408880910021fe43f887e90fc))) else (if page<72 then (if page<70 then 0x22f845ec8bd117922f045dc8bb002422ea45d08b9917222e245c08b7813222dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f22bc45748ae115b22b445648ac115722ac45548aa1153255645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a09140 else (if page<71 then 0x237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0233e46788ce919c233646688cc811b2330465c8cb11952328464c8c911912320463c8c7118d2318462c8c511892310461c8c311852308460c8c11181230045fc8bf117d else 0x23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e023be47788ee91dc23b647688ec91d823ae47588ea91d423a647488e891d0239e47388e691cc239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc)) else (if page<74 then (if page<73 then 0x247a48f091d923a247248dc91b1235246848cc9191231246048bc917122d245848ac91512292450489c91312252448488c91112212440487c90f121d2438486c90d12192430485c90b12152428484c90912112420483c907120d2418482c90512092410481c903120524084808900920023fe47f88fe91fc else 0x24fe49f893e927c24f649e893b927624ea49d0939927224e249c0937926e24da49b0935926a24d249a0933926624ca4990931926224c2498092f925e24ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a249249209239246248a491092192422482490091f923e) else (if page<75 then 0x25804afc95f12bd25784aec95d12b925704adc95b12b525684acc95912b125604abc95712ad25584aa895492a8254e4a9895292a425464a8895092a0253e4a7894e929c25364a6894c9298252e4a5894a929425264a489489290251e4a38946928c25164a289449288250e4a18942928425064a089409280 else 0x26004bfc97f12fd25f84bec97d12f925f04bdc97b12f525e84bcc97912f125e04bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96e92dc25b6384896d12d925b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c1))))) else (if page<89 then (if page<82 then (if page<79 then (if page<77 then 0x26844d049a0133f267c4cf499e133b26744ce499c1336266a4cd0999933126604cbc997132d26584cac995132926504c9c993132526484c8c991132126404c7c98f131d26384c6c98d131926304c5c98b131526284c4c989131126204c3c987130d26184c2c985130926104c1c983130526084c0c9811301 else (if page<78 then 0x27024e009bf937e26fa4df09bd937a26f24de09bb937626ea4dd09b9937226e24dc09b7936e26da4db09b5936a26d24da09b3936626ca4d909b1936226c24d809af935e26ba4d700eb135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a21343 else 0x27824f009df93be277a4ef09dd93ba27724ee09db93b6276a4ed09d993b227624ec09d793ae275a4eb09d593aa27524ea09d393a6274a4e909d193a227424e809cf939e273a4e709cd939a27324e609cb9396272a4e509c9939227224e409c7938e271a4e309c5938a27124e209c39386270a4e109c19382)) else (if page<80 then 0x280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee27da4fb09f593ea27d24fa09f393e627ca4f909f193e227c24f809ef93de27ba4f709ed93da27b24f609eb93d627aa4f509e993d227a24f409e793ce279a4f309e593ca27924f209e393c6278a4f109e193c2 else (if page<81 then 0x28845104a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402 else 0x290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d28985128a249448288e5118a229444))) else (if page<85 then (if page<83 then 0x298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486 else (if page<84 then 0x2a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6 else 0x2a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a839506)) else (if page<87 then (if page<86 then 0x2b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa39546 else 0x2b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac39586) else (if page<88 then 0x2c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c6 else 0x2c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b041607)))) else (if page<95 then (if page<92 then (if page<90 then 0x2d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b241647 else (if page<91 then 0x2d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b449688 else 0x2e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c8)) else (if page<93 then 0x2e8c5d14ba217432e8408d0ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b849708 else (if page<94 then 0x2f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba8974f2e9c5d34ba6174b2e945d24ba41747 else 0x2f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc49788))) else (if page<98 then (if page<96 then 0x3010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c8 else (if page<97 then 0x30946124c241847308c6114c22184330846104c20183f307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a181230226040c07980d3018602cc051809 else 0x31166224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b)) else (if page<100 then (if page<99 then 0x31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c else 0x32166428c849908320e6418c82990432066408c80990031fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc) else (if page<101 then 0x32966528ca49948328e6518ca2994432866508ca09940327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918322e6458c8a991432266448c889910321e6438c86990c else 0x330e6618cc2998433066608cc0998032fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6994c))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 60, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6524) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6536, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank67606) j)) : ∀ i<6524, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
