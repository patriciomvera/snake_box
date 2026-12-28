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
    let pair : Nat × Nat := if page<102 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2f32ff55018b100807320f090203c4041c19040303c8041c09100c06022f8501eb04400c307f090107201f0c0303c0082418040303c00829130403019d5b2eab02bb552b4020080501c3041910040432de6859060f0a060632de0266670205030708080a0401f630e601c0160a09070f0803019d5b30e6018040160a10010e0a0302019c2f8502bb01d30d0907020d0a0336f21c25030503c520020518031d07040402e933c6710704040801020c0a031b02a201d920010f040b0803048632a9640a0c0614070436ef100f0520030d070436fb182403090309070203b50818081a020309080301b5030903211808080804080b025b33a10401a4040c03030609021b01fb0801ce0a0808080f3903050c0203ad04030c3d050303b1010703ad04031138050336ee04350305040321140321060336f22d0803041d060301b55b34ed1112130b0d080303b00451030402bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e0510060401f631ce181e2218180c08040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c030905011868601807090305073f01050c0137a401020402040300,576) else (if page<2 then (0x2a101a9480107100313080233db01d71c050730060333fb01b6014107100f0702019d31a801e802080707090f09031c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e070301cf140d030531b8297e180406018732ff020832a701e0020701a70a020733d70180080e0208060435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c07022d329c018d3001cf051c010e11300b0236d7032404282506023484671040392f060330a403834f2407071e070333c609073048070a070b0d120e0c0304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a40201018090203b1030809270503070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d03150702018732e718686018070908072e130c0201a011130c300503028d432eac02eb064238080f111f0b03019c31e128561107020f08210a0401c0201807040302b3019f2139040402b301c0201906050336e31c03112702021103050a00,549) else (0x1c0e1b010205033a03d61a02010c060201fc030309040201c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200b040301b632f5306e3a0504019f2138030433b101b7071921050401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c07042d329801c101f00b043507030630040803041507032fe101f01937013610200805378a010603c0010603bc042510040331863b040801991c0c070301c13b03030402ae0201e01a020109030c09012c5b34ce09080e1a090e0907090b0d0102e9019d2eea03e80b2401020f020408041b0e0301c020100f04030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f10040336a04338040117070c080208010231c604172107018806033c01031c01030c01032f8502b301e11e080408070136e6052b1421050203db2fb103a310542018070201bb061a2404033381500190030533ad01cf111c03110602110e050c140b0d070231880180043d3b080c070230a40482020601b433fb01b629120e15070333ad01cf111c03090807021b02bb1601b119100f070330fa01b60c36070901060809030a09080305039b3a080715030507080106010133d973450107071f0702049d329c0204081f10200a0710160c02019d5b30e601801f280f0a10011505050d00,560))) else (if page<4 then (0x35b219010e040301e0100b0404032d32cf01806022050433d1700c060138060232d10180700c0606060301d709100f0533060231863b0410018c050333ef0f020634e24f01190f083007025b01f72f8502b301801f192808032f8502b3018040202706023192743b1804042ffd01f90f09100f060432c51b03cd0214100807191f0a0236e605300f040336eb2b11031c050233fb300801c7040301af0848030301cf210b042005035a33de205137050434a601b730030401c027020431e121380718081807035b019d329b7c040401f83291473f040401b5019d32d8073811060301b5019d32df38030e060308130908040332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040402a338284f41050501c03008030401c1300707040336f22d0b04180502018732ff38019f09110e0821090331861f1c0401a11c0603019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a1708032f8502bb01c106191006036001900f091820010f080302bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050333ac101001a1040501c0011f030501c10619030502e9019d32d11f110f07030710010e0c02019f1c44030334e8200204019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c03040301e11c020c0c050600,545) else (if page<5 then (0x19f30020501b718020533b101be11030501c00f12030431a27a060838200117080336de24190a12050302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018040402bd33a54f11310e060432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f180106060204872f8503ea0c38050336f60c14240403028e34e80722180304070232892d2211310e090203090337820c2c020214060130a30383020802db28201008171150080230a302db2820101f111f31090202a5328804082f202907022f9002f8041f14240f1a080231884f350704311b2108130a0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f08092208020601900a060107010612210a02318a01800858180a0602328a5d030117010207080230fc02f132101f110e020f300a0301c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201b901e0080f0508030930080a02623707071a1a02040121020f0c010201f72f8502b3206001870702319368184057050232f7080f41073f490702018733cf58080b090201053f0a022d2f33f1026319060433fe17020501a70a0707020f060334b30198010e380c050700,597) else (0x38c044106090c0602038c0441060e07060236da250335040303ad0403082d050301c708111c04033191247428251a0a070808030b0201bb061a22040301bb061f1d0218060133d160100309062f070233bc10401808091f2e080236de241a03140916070101c0201c0304039538040612030315080101b42eef02da290710191f114f0a0230a403834f110e4106025b01f72f8503a3101f060530a302cb25130718110817111f0b0331b8019f181804030130a202f1120d230817110806110c0336890253110e0a0730080201e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be0614060301e12f59019d2ff10801d80d1211081f09081f1917110430a12602cb311108171108061109270d0232c46e0c06402e21070201f92f8503ea0921050301c10e1203032f8502d80192200a050331f74237021c2011102711180709091e0f022d35b0090718081117080236d70711112e050334b377111f2005032d33fb01b7030533fb420273040533f930018601300504182018030330a302f043030830a103a310082810200f080301c00120030410570a4f270a0e070334b3774903042d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c12614041005022f8503b31f11130c250b080230a403d21108170917080809022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080333d20e040e040733d20e0c062f112e1a080301b55b01f72f8502eb0188210704019f22020501b70a2003040187339d021c124e041b070a19170714050f00,610)))) else (if page<9 then (if page<7 then (0x29059019d31e170030c21070f110b0230a302a34d4b2830060334970807110f050201c11e02042e33e77c0417050401ef010701bd2001b61a080712070301b5019d32b926013007030e090230a402f10179300503019d30f12030501f08191f062b0b0331d601ea6901af040402a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030432fd28580827050433df01f8020501c01f020501885b34ed0208070811080330fc019008292f050402850804032d050403860d010219060707052d33b1280201c60f2404110904048631d97b0507370208080302e9019d32e0091b0c07020107070b0202a301af301a040331a93001873a04042d33f901df12080624070101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e13080236da28020603a024020636fa081904060e1f07015b01f72f8503831a06101f11480a0201f92f8503b31f302906022d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060331850185241802021c0401170a02019d5b30e672020c2f180f0a0a0302eb33ec03300c0a07100802318a018040200f05035c02fd31d9780f19170a0e0903328a260e0c17110709080230b724740c1c251a0a0708081b0c0136de180c0c2c050236e313090314050301bb140c240402000636eb3c0204038c0c350c031018050800,588) else (if page<8 then (0x34a2200840381f060231865b20083d1b0602318a0180083817050232b206083809020c070201f92f8502b301804f050333d4371803032f8502b30180400f083c0701432d32900a1e37210702328908182f2108103b08012ebb02a728018008100f3005370a012fac028c183f1811401808330a0131b87a060859050201f92f8503b337040303db31d45b09082f2a07023293441b12040233ce06084f040333ce010631b87a0640170a060231b86f0b0e1f31093208012e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a93030081878080230b71b02ff4c0601080938090201f730cf0180103137060230a402cd0184010809182008022f853f02fc03053192740c2f1805032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a93030206711070231f320700804024331d9021c1f061a0a072b0a0101805b150c030917070201b333c50f110f38042c080336e6240c14040236da301d0328050103ad30ce3017100801a0070202db2820100817113f080201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f0702019d2f8602d3370709212027090331b8018037030432f003e70718040401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c050334e8070a072005021f01402830050332f003a641071424060304872ee903f6102005032f8502b301804017050331b80180400116050301b728081804022f8502b301801f211b1424050900,617) else (0x32f326020c670953070102b343020402db1b3d41040201b632fc20401822060232df02db1642281906022602b31842040402f63d380952050101b42d5a2f338c08403d06510a01338e08085428050202ba33bd145324050236da1804090350060132df02db1642281606032e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090133a31812025a18040849090136da15020433af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336da0421030436e31309030805022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012806022d34b2042054111f070236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f1015033818070231bd01e01f063b050a181108170b0202e833f21c070403028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de010503941d07030336da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c010304040202349511020240050136e3080403040333d9770d060121060203a4180403113f060133d23037030331e231280718050335c103023b112017203c050a00,523))) else (if page<10 then (0x31d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0c0335b10a130507300f0201070a0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c0380601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c0702038f050c10020d050c3009020291022e0208050501e102060205051c070230b630024e304f0504081002120c030201de020e020d0504080210260201c601090608030d0f0b1024020206110031c204052801c305012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e10205318958042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c050800,587) else (if page<11 then (0x2eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a060201895b30fc02cd1e064218031c073a0708090f010a290609060516070201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f28082104045b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f0803348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080231a2183f0a072a2e170a1e0a033001a70907180821070401c0011f18040401c021020507070a10170a1707080301c01722030401c0201801060f020808000e0103060240030102a301c11e19072206013e01030e0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d06013801020801023e01031e01030e020803010401011e0102300103101002020e02020133fe1903050741060231a9300180103008072101070a00,489) else (0x2eea1b02bb166a1f41070330a102bb01804020100602019d31911871373f0a0707090a0235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d01328a183f0a071102150801019d5a30df586805032f8502b31801211d11100f0a0e213f0d0230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060210019f070a040a061d0e050b0b0201895b30fc02cd041a60031c090f290c0333d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e0011701020411070133ab5001af11100f11010e02030d0f0d0101b22c040e050e060201c0201807040301e0180304030e0601320e01b01719070612180a1609100f350f0231bc03ee112c040f060432f003f33803075a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f1110060402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a10080e0220190b04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c06015b019d2f8603a32f3f060330e002cb20510f0729070230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150505019d30e16001900f091f0f0a100a0336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d10030c09080800,655))))) else (if page<18 then (if page<15 then (if page<13 then (0x1e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d050232f701940f0c050c30070136d70711020c020807122f0a0135a30e0119040536d70f0a0f08071907025c2d34a9780f09100807080a07280d01348701bf02080720060201e1170106051b0602029033cb7c072105052d33a95001a80711100f110f0a02039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c030040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b032d33a95001a807210f20080333ae297738040433ae2901882718050331bc03f02e11040435ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a70e23030501af30020607051c0f081106044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027030608018720110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142118080800,542) else (if page<14 then (0x32f004b7020536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f06012f8602b27709404406024330df7a064f1101170c090201c12e0907040332d4620e7018050501e0010e090106050a080133ef0f190f191f060234a601af112718050333fe3a020401c0270a030401b70930010e050334a601af1127110504019d31a901af08092e0a0718090201f00807030213060235901d04387f0702180f090201b70c1e1e0807060131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad02040847050218084003012d31f11302b4110f121806080a5e0c03400103041c0240203e021e080101cb2fa1018801b63a0107019708025f01031030020220200202380810030140020e030138010230100202100808030101c0201008070501400206030120100f0184040501328c010531b101051008473f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070101e010020501e30d0807033e060101862d32d3481f0502031d0a10050a09011f0806020f140333fe19020501e010020501e10f0807040301e0100906040301e001180204053c080800,497) else (0x33ad01bb25030501c020020501cf1c02181c050401d101f93f0a071003070301e11b010204033501f901e0030702fb5e020702ae01aa1c0218021a0201090a0201fc03030608050101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090101c020100f03020c070036c6010134e3010133b0010132bd010130010122010101801d020110010101fc03040e040101e01e01090b0501040101020b02002ef002d13207230204081f17024e0c0132dc50301f280502038320181f160a080702019f2f8503b32721073f070103860d0102023330070131f3120e78040201f9010d010918160a080231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c027203040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f08013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e3380710050201b7181217040301c0012e09070f0a0700,481))) else (if page<16 then (0x1001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf7e026b06170702027e6010020d0603018060100c03050302bd60120a02010907022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c030306380701048631d908420234060c2513220b0134b02403641009020405170a0236e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad010603a5010603a00106039d01060398300c0309180601542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060133fa0920030533fa1a0807051b1507022ed801ac01825e031b0109050307670c03048931e1045c41050304872d31b604702d06032d30db1f1c04019c21070331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b210309080c0700,470) else (if page<17 then (0x2001031001030208020201f00f043804014001021001020220020108010201bd4101180401201010030140010320010302040c0301329c0608413709060104040803012f8502cc0231330201860702451731e202087d290702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100e020f04000180600d060c023f070133a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c0109070201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b060140200d0300,428) else (0x31ad4002020382200b02137906012f8501bb01af141d280602318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac02f06a03022eac03ad022b040202ea202011040303ad020c1f6105012eef02ea404604022eef03aa083e4b050101e0100f03023c060101e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a27050132ae01801f08194808200801038a10086f0c050301c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd096818040201c0300f030301c0350204020a02290a09060201c03f03020418060134e7030840301f11070131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b04032ef002ca2028180713070403bb0a68030301c0201f03020c060131e110019903022eef02ea4003032eef038a200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070231cc200f091a6a060301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e02400301018008380f0400,501)))) else (if page<21 then (if page<19 then (0x36f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090232bd61020c09085a061f0504380c0232bb7010124e1f09013709020180600718051329070202ff2d2eac02cf0c10601f07201a0b026e2f8502bb6858050402a132200717014f20080302a5328604480f09081008026001900f091f1a0f070233fe21020536ef180f18040302e9019d32e0091816110703309f01a90f300a0e090f080132dc01af180f0a11060240010320020e030132d05c643e0d050101c708300321050201c00f3003061b0602019d31913001900f28080a1a090230df03d10408070c060236eb3c03090705022004020202e933c618103f0a0605379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902120e0a18040302060202040408030101bd12111f090506012f019d30a901a81f0709170208070919172c042c110201bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180100600,531) else (if page<20 then (0x1b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03012c5b32ff01cf08090e1108025b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080132ac245b20081949070231f06f1009170a26070133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e0908050259019d31a9357a3f02080709020206020201c0300b0303040418030136d830110e010915110800,418) else (0x36e313090308093007013585064d2d3c0424070136ee042a030123060136e4010534d4010503a10105039637020432fc7d033404045e019101f807050c2c070407061b1c040401c30402180414060236e3390301130502039535030404040395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a090507025e04038c0736040f0203100a0132ac245c5f081a070107100a020c3303020406020c040c0a010711070903110c1b080201bb061f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080301e00b0218041405070333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070101c0201c0303060601028e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090231a76977201005025e04018d01f807112a02040f0503080d0201e32d34c7071148060301ef382801980721171110070a024028170505180605080101be1d021c010207070201c02018070302140700368f0101018001012ed41c038a5060050103db328f045c50050104892fd901c91f0c05070f1a19270b0202eb2fda1b5101fc0254070502eb2fda1b02cd0202523709084f0b0130fe02ca10304818074908011b02d1018903031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f1040110900,566))) else (if page<23 then (if page<22 then (0x380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070201804d022f04044001883601051c1e060418600b05018040380601051c07014201b60711012906010e090232f11b03d2123007071308010180403807040301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040336fc1d030417050336fc010701be1d030912050301bd12110f0f0109070101c0201e030403aa1d030912010504080134e807221807031607000180010130a901c02e02080722070231d21603071007080a0802041c02720401600101080102044002012801012401011e0101100101380802013288018302023c0102040415030001872d0187019e2d5b2fce01af490722730c0132ef01020c2120101a12140803410d01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c0106039901060395010603901804031130140700,456) else (0x19d31a9681810301f31080101e0051a030301e0180711040201e01f020501f807020512060103020c30070133cd1051030232a738312804012eef03b3020302f0435d23040130a302cb0e310a0e0908070a511e0c01019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f060233d6084f07091906012f85028b43250b370e083f030608180d0130a303a317086110060130fa01a20204183f0a0710090203f12ef002ca3f040607100807090149020103060e0408140131e120018503023288010431db047c030231df40037a040340107302040501329f035d20040231d90c0804030c1f7d0804329f010631dc037a020103180700019d5a30f83e0227018107010180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020238082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870602170900,469)) else (if page<24 then (0x30a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f110703107040071812071008022f8602a3101c018b1d2b09070901028b01ff03020c110602028b01ff050c01100602081801c00303400103200202022f31970298271711380a0e421701060d0108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d011907002f851a02d0091b01a506012f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c040230a3038a02022505022eef039023030230a3018b01c03f0908100808022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a2010040230a3038a10190705022f8501b301c01709220579080131fb18087104012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030119073a0303019d2eeb02f40109071808111f0a042eeb02f510180811120d0a0e610b0101f92f850204028f432eac02f279050201b52eef02f21069050202d12f8602da21070811100206070a27480e0102ea20204604022eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c180700,562) else (0x33a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c03015b30fc02f1423e01053b080101f80106121e0502348101042f33d4019a03032001030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040233ef0708090720060234c2087803030851271f040232f70187161a0402590e2018040234b377221628050132be0e0377392706012ef003a33737210501329118020333ae0612030333b80e6f030240010208200201348818103060050334ab08701f2a050201ff050d1e12050201a0070a0720050331b2018d0208291d060330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f31040201872d31bc03a6483818070210010230a402db01c0030335bc03072a040330fe03d24108040301c01f1207071006010830481f07120f070132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f0303202008190400,454)))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then (0x180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c0202030102b001c0201e04024331dc020431df40020431bc207d030301c0201c0303200c020e02011b070004b1010101c0201c030181050134d4350321040136dd010503920105038f0105038b3c030918050131b2018d0208291d0a1706090101bd0a160a18050201c007160a1701051a080033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805010232cf01f807110e06025a33d77908100741070134af13018703022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e7671f0140190600,444) else (if page<27 then (0x1cf102003150c06012020040301018061021c03063803080104ac010230e203ee11074205020180601f060b310602338f6030072a0502038d0242030436d8023f03041806022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b027105022ef002ca2047080a690702019d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c070108181b0300,459) else (0x8083003013e0220030134e8437e0a080d23070201fe0109052211060201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020201ff02160626050301061e1d030418070136da221d030913060132ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f0303202002030132bd6f20044d1f093808020180601f090906290702019d319101804048050401c03f06030810011f080032b2010232870102173285018003012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01e01050438060101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101c03f020501fe0105040810060134b1100f0301039023084f20031e07000180010134e801031c0440030103f0010204023e030134d66b0407390501200103040838030120010304100202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f0701028b01c718201113060110101d0300,474))) else (if page<29 then (0x35af3c473804032d34e347030530060301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f300404338a02b0042c02085620080402a532860408400f09070334b8757c3f0405018a34a5040187040635b03b450a30050535af010734b07d0207359815019b030634a5047720040601c31c2003052d35ad018b0918030c030609030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c5738200a070335aa08380180040534a3060878370505070301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230cd0199100f300a0e090801308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030102043c0301200103020838030120010302100202040c301f0400,528) else (if page<30 then (0x40021e0301018001034004020202021c0301018a01020180010340100202020e0202040c0202080810030113381070040233840847090847190721090002e9019d329118101860070130a402ca1f204859060132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f401107203909015f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f09013709010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101b543319742021c3007032d33e960220e0706020180601f0a0806290701018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c070135f760031c06031a070335f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a018008391f0502432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e050517070135f7630c10061d030a11090132e102c908018841050202e933c610121e38060230a102bb01802f18050330e6018043041910200700,599) else (0x32b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020430a402f043030428082f030231e40718050c2d060203b101041028020231f0054a0a040340031518030726070203c401032540020120043c0301040438030120100202020e0202040c0202080830030131d702f21e7a04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502432fdf01b7090f1101170708500b02712dfe03bb030332b20e020332860104329c020c03032eef03b30204329c060204328801050204084f04022f8602ca20291e080a070332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f030320202003010701090e02170181070202b1261903050c03140a030c09080803019d309101c046030770070234e70b0769040233862d0b0721481f07010180021e210400,396)))) else (if page<34 then (if page<32 then (0x36e1050a180623060136e1010603a20106039e0106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e010108040321019b05022d34a107111020018f07023c010238080202040425030030f35401a83807110721010e080b0c360e0133a74f0d0710310601028e31d901f00f21203c0c02220a0236da0c09030434e04d0190030536e3010603a40106039d010603990106039501060390080403210502039d0403101105022d33a802880910030501020405200c0136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060202cd3e050330050401b70a260a0e050231c2027701051c1d1108035c2d31ba01ef5001a8071130080a0301af12020501b70a300707050235aa1237030434c90f053408010605080101c0300807030224070001c03f0307040302ca430607018f05010180010102d0182a0678050132fd40080b020c060232b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01018b01c018271805042704141809670601270414180a66060131c330204740210600,496) else (if page<33 then (0x32911868030201b433c30c04590502019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa107613040133b209710303370920510612060130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0130e101c829060802021d080431fe01c828010e090315160a080b0132cf30100183040233977902026f32aa205906050132d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e010917060210010230080202020802013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f05027032a0043b0408500414090230100202300e0202380802023801030801f702051a082707030806020301030c212001270600,410) else (0x36d70106038d071230040336a03707142e070707014330e570503807051b1424120b02400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e70502041607056c0a0133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090134aa0731192105023288380401050203190c015f0b0133c6225e0301348819210f50050131fa104148040101e15b7131f01008081031070809400d0101f008020506020703023c06012eac038a10563305015a33a026182f1029070101cb30a901c0032e303f07022d5901f731e9070702212f010a0c04250e0201f0080721040201f00f02050609020501f80703021c20060132fa310a1307045819080132fd407118280500,499))) else (if page<36 then (if page<35 then (0x10010308043c030132ee103060040232ac018047183805012ef003bb0a0d1e32060133ef0106018732cf01f80711050433cf08701008070731080134af020c6407070218080235a307070c0e2f060135a30721012e05012d35b8020301e334de020334860103358c010433d70187020310010335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee0830040233d41f180303308803ee081020050235aa08091017050233cf0801800f180818070135a301020c082b02130801319c435f0302400102081002015c2d33a90180780a023c080201b632f134480721060333cb04086a061018200f09015c2d33f82b02047807420902018d01f90608090e2307022d33a901f80721050301f807120f040334d231780e0e0c21070235a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e7070841050230a402a301af301905022d34a30711101a070529024f080c0234923707420707290700,471) else (0xc040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b01800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a75f020234aa092f19211e060235b2721d030235d3010334d0010333f6010334b301045d34b1020433d701040377020301b633a54f10040231d908780f040234b3010401e333d5027e040335aa070903022d35b0020334d8010333fe010331d9018702030134a93057040308010335b1010434a901860108040201e334ce090740050110010308023e290400,401)) else (if page<37 then (0x4330b701a2021c050431907f2008190504432fdf58682001170711080a0430b85868170a1e1101073f0a03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a7010901882d34a3027c07080918180107300d00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a200602070132d7780870081004171d012f0b003390010232d301024332d102024332cf0180030101f00e010938050101f00f020401fe01091820050131d76b3f030232c2132c030232c2142b0c0401338a01044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c01023010042d0400,406) else (0x31bb0304080903110c0801900a0131c2310f0189040131f3120e78040133d0381921570501018858338e1040115007012d592d32ab018f100849080401862d32ab018f0407339f1d1040110f09070201f00f03020438060132ac018047183105015b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130f408231e01e01f05050313110709190e08091c1c130130891b02cf7c010e28070231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c0780843041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f040234a5021b682117060201ff030607040401ff030904110f060230e601802f14040811070101f730e1019f0838110f092e0a0a012f86028a019f08191f29070232f37c0708091818070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607020180403f03020408070131f32071030232840f280742050235aa080801b0040335ad023c7f0a07300700,600))))) else (if page<44 then (if page<41 then (if page<39 then (0x33ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a303902b030330a303a3020418181f0302019d018831b0030431fa17101018050233c6221540040110043c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a030203d9010502bc019d31e1486705022fa002ba35030205175f080235ba48184f040230a303a322030333c6180a4504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f03031030020231f201d429020c0c24070201bb440908101b060234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c6373007090501400808030134a2202048380a06310800,413) else (if page<40 then (0x1cb38071704043c01071e21070704053f070304090712070201b7182603057a01b71b230a050401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0131f006030f2907392a080133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a100a030302040105020a060a090305040105020a060109560a02071127030205070722470a023e01b70a07070907120e1110180a0d01712fb2019501f5030c0c105c0902019d2fac02e4180e05050a4d04360b00018001014201014001010a010101a50802014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040436f8010503ad04020436fa021d030336fc100d030905012d33eb018d02200e3b07080201804f20030501805f10090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56310900,532) else (0x1020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e070204010201fe01061b031d0304080130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c0600206348818103069050333d401f807111020060201f8030413020a02041c0902018933a901f807110718070333a90188700709180f11080235ab027c07110d1d030301370b0004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c070960080131b601c03828015f060102b2232005110603070a560a0102e70707070310060302cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f070710050302b803152a17071251360900,541))) else (if page<42 then (0x8105a0620050334a3100f11030c21010908151108080e025b33cf0f2020292607035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a040401f807070a070702041d090135aa2020483005022d33a901f80721050333d473071110050301ff050d0f0f0502338649781f0a0e12070132f95506570402338c42061f3805025b01870233c90185080927080232f30183081020050201fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d060201ff0e0a0c040333ef01021f02011a070234a20f31482105032d33a901ff080404348821780e011906035c2d33a901807818060434a24048030535a3010633ab01072d33a901f807110504019907070a040433ab01ff020633d801857a080910060334a57e07130e050333cd01831809040301e332cf018078180e0217080234a50185180a160502018d01f801060809121508023485018006731e0c14070235aa1818030333e76007190611060335a307020535a406210f040301ff081a0e080a0601400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e04035d2d34a02020410f161d0902420180360710020f1a080201fe01110d0a19060201fe0111170811060231d901ff211a0630071008091703070d0135aa1030481e1d0205080135901b027c0e050435a4020b013604370700,547) else (if page<43 then (0x1fb04080911050234a24048030401f9020421040318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073005020199071020040233ef071f030301e332cf7a027c07110e110902019d07031e040333ab01ff030e020e060301ff03110d040334b201800870100f07020f110a0132a4200180410f0f050c080103f17130cd3c1818103f0909015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af010238080180030140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b30f0840040334b3171030194906012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030135ad020183030335aa1030030435aa202048040335ad018104113105010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134a2103069040234ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b072106022d35a4060819050201fb0408091021370700,511) else (0x2bf32f07c010c0233043a090001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020030101ff0c1014140501329b0e67030202f0331057040238080201040101019d31de7a3f0139060032c63007290710210a4e090131bf0450280a05022f32cf01970810311807033e0a0131f501880f084019070938090131f501882848071031070135af7c07030e050201f80703020c050231d9780d030301f807060b30050101cb30d90180302028070513290a0133a748071f040233ef07031504035a34c9020633ef0106018732cf01f8071107070702338e07120e0a10050a0a0e08090806220f0130a102b301800838050201f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030435aa202048040435af7c07030435a30106110403339e3111710e050301f80705030401ff03020c040301ff060b0303018831bd1b02ce2c08381808090a0333ab01f8070a0710060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a307080b0e050201ff030e030d05022d5b32b301ff0918203007090535a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07110e02200a0131b801800839040201f807050c040335802d01830809111f380800,525)))) else (if page<47 then (if page<45 then (0x35af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc0303011d050201fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206016a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b070235a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101807c03030301807e020401fc02012120050131ba081870091816070132ca02022013050131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e03709180851063a0800,519) else (if page<46 then (0xe3011010906120702221d030e100109084e0901019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a07091801470b01019d2fd502023801c003041f021e020711263a100132a7102831040101ff0302040830060110070220071107120e10290b012ed44302b34828202107010110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c1020060105650214040130d06b083e019a080512190e1109084c0c4010000180010102043c030103f001020404380301040c02020808300301019d329b096c040230a103a20266040240400202023e023f040001fe01050408050201fe010c053005015b32c8018e2226280106030d2b0b0135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f11070134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005015b31d902c901880339060138010132df02ce0183030e2b0601404002023c040201018001034002023d04002f33ff0184067203030e303c0a00,562) else (0x1f90611110e08060134b21001800303104828101807060133ef0711101106410700048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e12013c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b650901030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b07050401fd0f3005020218070201c03f030e04035d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a426190702080603019d2f8602cb1f060b19070431ac01c03f030502b126190a040426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040207029d071f19071a070330f301f92620040501993f050202180f070207110e0217071f0a080230a36b01e00817061318100807510c011001b0102f06031018080233ae18100850400600,536))) else (if page<49 then (if page<48 then (0x41c0202318a018008170403081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f3039070201b630a102db2750191f070101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f06022e33fb081006591116080234d00105018732cf01ff11070719070134cc0c0c0c040235af7d0c120818060133d40104318a018008380402318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c030534881d018303045c32fc0185730705042d33a901f9030533d801857406040435ab027e0511050333d77106090805032d33a901f8070a0710070201990711020e050234a77c07070e0c17070101fb0411030301ff05030911050234b3010501e332cf018602772101160801318a0180082f040334cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070135af01891203035d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f0c06012d32ab335301ff0513095710250b0c0133ef071f030333d10197071104022f8502b3018040040334a506780e040434a70183071a040301ff0503190f08410700,524) else (0x31a701cf0809110a463208022001020801020410020160200202700103101002027c0408030133f006021d11050210100202100c020218010308080202180103080103040404030101d127020301e01008040345060007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c0301400878030140100202020e0202040c020231a937290707090602080870030140200202021e0202041c02021010600301202858030101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810493f06015b34b60864023e060103105f04040202023c030134a30e6f08040202060202040438030135d806185f0937060135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d35aa0302033006012f33ff018a7503010d2b080103d931d95047040235d80677030331cd02830816401a200702021e20410400,405)) else (if page<50 then (0x33d2010233a701022f33a50180030134a906122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e40080131a701e00e0a37120602338e092807090f0a070201b5338c290807090f03073f0a0132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07013384403703032f338c092807090f0a1509034031060228050135e2202f090721060101f008020506020703021c06013393014039090f060133964045030201e0180703040612060103020c070132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a01802012001020801020210020160200202101002021008080301018004040301100e0202180802022d328402a7080642570703180103080103020602470400018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411450500,428) else (0x32fd284f070905022d35b0020333fe010333cf010432f50187020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820060132ee1f1907300a0e111f090110010308021e030110010308041c030134b177070207051b070132ee1f19071110190e09080e110c0130fc02d813483f050234f901032f33d47a030302eb2542200402101002021808020233d1010401e333cf019e030333d413018603035b34ce020433e7671f030335bf010434e801045b34e60204348e010433cf0197020434da3037070110060101f801061111050201f80712060a050220010308020e03013680361c0d04012001030804020233e9630c19030c06011b02cc02018c04031b02d10189030331d86b01ff063b072807031b03cc020c04031b03d109200402081802021b02d1019903031b03cc021c0403101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f01019104015b35870180480400,391))))))) else (if page<76 then (if page<63 then (if page<57 then (if page<54 then (if page<52 then (0x2d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070132ad1802e5083875060101db150c03031d060301e7090c0309171c070231fa0201de100216270703031107150309081f0c450a012d31cf4001a01c0606181c090202b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c30400b0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd02300601181b03d1030218038666030230b71b02ea1057050230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050104010202100201602004030101f00c030301701002020c0202030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020331d90801870302019d31d9503f04025b01b333c6030434aa50221d040235d301032d35a8020333f6010331e17710030232f50878030335b250300f040233cf06027e040335aa0104038c070920490500,533) else (if page<53 then (0x33f8010233cf01022d33cd0180030101e0100e01050478070101f30d0304020801090c1f0203480d016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e0601380a070201f00e01054102390701020c090a0f0247380801018633a3200807110807220f2a0b0101f00e0109184e060003b20102039a010202fd01021c01030c040180030110027e0301200103100878030120010310400202083840030101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f410116200802601c020210100202700103100c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf01804c0400,444) else (0x35c601035b34ed020333d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f03021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a0010220020e03012004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030102040c03012001030208080301600103021e020210100202700103020e024f040004b14e0200,350))) else (if page<55 then (0x6022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f302018003012f33e60810311f250701038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d0302349901850202349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c025b319702c80711073110010e230b02329401e01f0908032d013f0a02540c00,399) else (if page<56 then (0x2eac03a3102716050135af7c0f0c0a05015b028d2eef02da210719100f0a27050c011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f07010a07070907122e070108021e03010804020202021c030108100202020e0202040c10030130a403833037040260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d001045b34ce020433f6010433d47a18070159060032e102c91078040201b5019d2ed3038e24163d21080134a22068041d050101f807030e1005012ef01b018801a70f31181020180a0201ff030509070958070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722570800,424) else (0x5b319702c80e1138060301a001901f090f19100f0803011e0a0737080a070201b430bf02bf170a0741070302b00e010907090f070502b00e0a0709080729180903011e05020b150a10050a0901270d0134c20103135a26030118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0130fc02d3186804023395016118040134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060135ca6707010809060131995046019a1f0702010304161a052211081001045a20030335ca6e0c0204600600018001010404180301080810030103f1172ed902ea1f025e025f090001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b060234cc0103041c0403012001032eea03e7051902025d070035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e050131d940103604012eef1a02e120100f09012c09010202200301185b0200,498)))) else (if page<60 then (if page<58 then (0x33ef01045b33ed0110040202e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b060402b00e1109010a2d013f09010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d08010401dc041b0304020434043c0b0101e01f060338050301e01f060b040401ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706400208310801011e09080f2106051f03020c121e0109082e0a0132b101be2317071106021f0302043807030e2809015b33c7180a0202030a04200a033818020301020b0a07090807120707220c020711070c050711181909021f0908010e0a1818080231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702bf1711380a27600900,601) else (if page<59 then (0xc0102080802020404020102650200339e420183030134e801022d34bf02022d34bd0180030135a406021304012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c0402018833d7018003035d34b10c740a0264070031c2019802010386010202ea018002012008780301080870030130fe02d208161a600601083840030101b534a5047720050102021c030101cd2ed803b21f040235ab027b08040202060202040418030102e9019d329118370502280102020e0202040c02020808106104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c600600,359) else (0x180010104020e03010408080301040c046d040033d1010301e333cf08018704010180010102bd32fd020301e32b33a408285f060135b208480302019d31d93003032e01e033ac03040328203f0401019d32890f2030050133d70277030233a7010332d451020332fa2b4f03023289202f10040135b2082850040235b23020300f050108020e03010804020202020c030131d908483609050101e333cf0187030233cf050182030232fa2b5703020808020231d602d30828071039070302d12f8502d3080f08402107090235aa0104039407010804011004020202020469040002e92059030131e01018080b06110e0a0e110b012a339d1f05020316180919130408680e0001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e010208080202060267030001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01010801020c0408030104020a0208680402020e04650c00,409))) else (if page<61 then (0x401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040134af020a0274050131c21f0169040130ff01f001132319013f08013591010335b1010433ce10020334b1094003025d34b8202004025c31d701f00e061c200739090135ba60020201e333de401920050101e3329f01f00f180a17070134a9087803025b34ba71030235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c0301040408030133d40240160402020e026f0400,435) else (if page<62 then (0x180010101e133ad0f04085c0601190719210e05011c03c9020232e1038b3e030232e102ca0e0109180f0908101f0b0232e1018a01c00f58081008080102020479040035b00102358701022d358502022f3583020234ab0102018934a902025b5b33cf030203ac31d90180030101b633cf067a040133cf12026c040101895a33de0303015a33d6030431e00820030230fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e10080133e8203a0302339520111012050231ff01d0101008030441010f780b0001800101020602770400018001012f3583067508050104020603012d31f502f0040609151b0802040102023e3c02040204070108020275040035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040101f72f8501b301cf11180726080108730200,447) else (0x1c0300807040201c0010538060121040102cb26190908101a07013f05050711050328170a0710010613080101c020180711050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f0b080101c020100f040201c0201e0109050101c020100f040201c02018030301c030020401e01008070305010e012120071a07020186090001800181020031d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a2046050101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da20401705011b01b201bf110f0a100f0a0d7a0b00,504))))) else (if page<69 then (if page<66 then (if page<64 then (0x1b12e020807050301f10703042105020804030d090204251c09020a350505070709011709022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c00137030401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a03041a0501040611030408030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f0807083008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f102086a01e13f090810060401c00f120f0f0503019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050704019d2fa002d70a0f070a1002030a0b03029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e1221040402290705091308070302cb0f09180f09180f03060a02550401d205051404070438050b020b0c2f0703041d040101870a0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e022032070135aa01020c0918202a08012eef039d022604012eef02da40080402010202350b042301860800,529) else (if page<65 then (0x19f1031030501c020020501af121f030501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e01006050198070e0c040501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f01990711100f0604019107071a040602b007070a1008071130090230bf02b00f09100506010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020632fb0108018801b60207019f0a3003050289010730a901087901c02e020807210101870900,459) else (0x1a8202307070709010e0902028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f3005030702dc0205018d0401cb0424050331d0281703071e060301af121f0304180217030409100f08110504281703070717060302ac22370304080f041d040402d9082003050708090729050609100f110810060402e120070907050302ca20410304100f39030412200703040b1d100106050302ca49020501d70a1a04040302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a090633050301e0031b0102070603038902081a0403050a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af181910040422070818090f060332fa29080a0e10080703200b05070305030701870900,489))) else (if page<67 then (0x210707050b05030185019f07183a050401b201bf1029040401c020020505051008071118070401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504041b1b680401d317020c08040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e06021b01a201af080a100f0704081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f00807030213060231d802cb0e010907061208055538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007036001900f09073106056001900f091820030d08030f05230305190f20030402cb260a0f07050501e7040311040401913f0a03050707310307050504060e03042d34c0020807090f1907090f070201c31a020501bd0a160a180503019f1038030401af1120030501102908070a060331df1018080b0608090803019f1e2a030501c0200717010e0a01870800,515) else (if page<68 then (0x2b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c9010602bd01061001b038030502cd010601e901061001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301c033020401b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e05042101fd020903130220051701060c0201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e010906010908025b32e001cf013306080703060102070d02060204110404050304030e1f060302d3061a1e0106030f080107070a1f121e050d01870900,421) else (0x2ba0503071e230602080d100f2005030117020807081807035b32e001d03304020f07032d32f901df030501af30020501f0030c0907090f070502ab1802080a0e0208071907031f090101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c040201c0350a050c07060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f010417011807010c10030503042c070232f002070509110703130a13160c0101c020020501d7091e010513060101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602029e1e0a0e121e06021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e050302d40e2a07050906032d32fb01c038040402c9070829040432a101df19030401c031020502d9210205073012030501cd01db02060e10019f3b070707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061217071201870900,493)))) else (if page<72 then (if page<70 then (0x180103080802021e01030e010306024003015a33951102023e060101e0100807053d060102e920020234a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b00f09030d080707032d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e12050301b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302b00e010907090f070402bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c110304030c0c0920040604019d2fa1018801a80e01211602080a03070402a5030701c107073b04040a0e02080712060401f2010701c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070133d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba05090118291f01870800,474) else (if page<71 then (0x2f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050302c9010601bf1001b0102f050402b401071001b0102807090711080102c9102f030501a201b20e310e050502c42807030d050301c038020418070804290504029c3f030e100706031f1a0303091504030e0901380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a060301bb019609111f020f10010e0a02018d0401bc04120a04100b0902308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336090201b72c040c03030603030a080b01019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001e0070c080442060110104001870400,550) else (0x1db2103030608060101c020100f040301cf1810080302018c07000201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c03011030020220100202380810030140040c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050120040401890400328101d10f1003050741080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102b13f030e07030618080101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906045b02d02eac2302d02018071101880a00,482))) else (if page<74 then (if page<73 then (0x1c0201f030401e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c050202f404030904030803018e0900101002021b02d1092004030c044003012001031001030408020202063803014001021001020420020101c00b10081c050108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e03010206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c0303063807010402a606022e02052e0801030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b24040d0501019f1c41030401c020020501c11f1c0309050201c0201f030608018c0700,412) else (0x1c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030120010310043c03014001021001020220020101c01f110f051d06010818020101fe01091b040240010320010302040c0301040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001cf0e21040501b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e1605051f03020408121e0704019f1e2a170109060201e0031b01020706021902f302072d02df041a01030608018e0900,454)) else (if page<75 then (0x31c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100305029107090f04042f8502e3100305071910080201c03f0505080f06020e2908030213090f080140010320020e0301030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f30030223060202d9170a1e04021018020230bc02be12030732fa0a0806020f2007032f8502f32708040330200410040201fb04030d040240010320010301c0201908040202d92117030302d908180810050301bf1001c0171805041001b01028070907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c01900700,451) else (0x2a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040202cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d12903032001031008020202060202040438030132cd40020220200202018731fa020330a1010401f72eac038a03032f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020402dc070920040101f0030c091b1d1f070140010310021e030140010310041c030101ff090310251b0601319802c927030308040321031806022fd81b4f01fd020903090c20130b0201e130be02e80f020f06027901e702080e0502400103019d31f62a0303100103019d32970908040233c907181819071801910800,412)))))) else (if page<89 then (if page<82 then (if page<79 then (if page<77 then (0x2aa010602a71806011105020703040a0a0402040e300a010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a380602241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090201b70c1d180403100f1907030607070202cb28170321040301960800600101080102044002012801012401011e01011001013808020140010304020603013c0102380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad3804060e1001940700,432) else (if page<78 then (0x2018020202a8021e1d0a0e0308080102bc1d020301e107070119050301e107111038050202bd10080729050201e1030c1504030d28080202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d9210e030302d928020402b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d7101811072906015b01f72f8502f52e10060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f03020401980700200102080102024002011030020103c010020133b518080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af180601113001960700,446) else (0x2b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070102b20241050902120701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c0301338e180202338e0612030231f302b007071811060220010308010301b53393020402af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060120010201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a200801990500,402))) else (if page<80 then (0x60019c0328280d03070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b3010602a7010602a31c02011130019a0700,423) else (if page<81 then (0x18b01ff060308050201c11e2005050710070121171803024e01fd3f051305025b01f62eea370c641801a80f30090f0c021a02b118270404018b01c31c2011070901a008001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128060101ff0504152022060102ea2102023e022003014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c060102b41c03080927060140010204200201100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d0309070601202004019d0400,421) else (0x40802013c0102380802020404020102bf010302b445020202c03d020302cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090102b81138030301c0012f010707060201c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c030120080202040438030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f03020408300701018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f030204081001a00800,432)))) else (if page<85 then (if page<83 then (0x2d31f202b8030e2a0707070901010e09181908060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e0202380103080802023801030806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e040434a30e01050616180807090201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380801a50300,392) else (if page<84 then (0x2e30c1028a0228050234e301032d34b8020333e0010310010334b1010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090502437c01b7092702070f080102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e0201291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f041908020289180705140502328801cb0806012f060301e130be02e8030401cf29110303080403210404150318090c0806022d32aa028011270a070701a90900,428) else (0x304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a17101010060102e3010402e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e01a90700,417))) else (if page<87 then (if page<86 then (0x32b301f00e010919060301ff05040118050301f00f09031605035b32b101f00f091801021d09017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c091305030c0602040809100b040811080132ef0f050718040c0d0801030c0903090c140702030c090304141107025b34a1030c0c090c070d0c0a0101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01ad0200,457) else (0x3b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202041c02020818200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb30070904010206080301020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a0b060206080a0f0820060101f00f0504191f060101f00f03061b050201f3010601f0030c030532b301f0010d010907140802030309090c0c03070202b00e010919021d01b00800,432)) else (if page<88 then (0x2a50713020c0502042501f8030601e1010601c9010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a0a0601083802023e010302a607031502190208080101fe0105011b05030501050c070320070201fe01061c021d060201fe01051c0719060201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917060302b707111808090101b70800,489) else (0x1fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc03180414050201fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f85010201f72eac039003010202400301040103022020030102f520080e04013c0402010402020101fc0102110729060201fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f807030202013908012501f803040701020235090101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d2001b80700,510))))) else (if page<95 then (if page<92 then (if page<90 then (0x1e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c010701f808090e0217060101fc0311130414060101ff04081014050201ff0c1c080c050131d101f8070817110801c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c2901bc0700,420) else (if page<91 then (0x2b7010502ac0718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e0208030110100202100e020218010308080202080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200206030110100202100c020218010308080202180103080103040404030101e0100c0301c50500,320) else (0x4040801d1040001f00f0302041806016b01e01f0302040801d008000e0220030110010302081803011e0210030120040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f011001c90500,363))) else (if page<93 then (0x40c100301081808030120040202020204030133d001045b33ce18030302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f80601111001d60600080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b004031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c03012008020202060801d10400,328) else (if page<94 then (0x40402010201e5020002a608020234a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e10202338901022d358b020334b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c0402011e0102020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e1001d90400,356) else (0x1fd010101f9010101f6028f0200028c01010284010101fc010101f7028d02000288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080401e50400,301)))) else (if page<98 then (if page<96 then (0x1e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e302a1020035b8010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282028f0200,278) else (if page<97 then (0x1af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ca010101c6010101c1010101be02c7020001d0010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001c9010101c602bf020035a0010101e2010101d9010101d6010101d1010101ce02b7020001e802b10200,282) else (0x199010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f10200019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001ad010101a9010101a602df020001bb010101b8010101b302dd0200,280))) else (if page<100 then (if page<99 then (0x7303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019a01010195010101910101018e038f020001a40101019c01010197010101940101018f038d020001a8010101a4010101930389020001930101018f010101870381020034d802ff0200,276) else (0x4303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017703a90200,222)) else (if page<101 then (0x2701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014703d90200,216) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b03fd0200,263)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6524 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6524, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨6524,0x1b22d63892c2000e106d03401820b805802800f206802d0124032005,25,0xe713228386c3c2854105b209446d780460410369811d02332f5037d800813921d3a044c30e0352010618c45cf8c28⟩,
⟨6525,0x6f5f4dd9d1125883021c0ff07e82401020710300144092040010807802e005,18,0x20c08e81658163c2cb818104aa11582410c931ade35c04d68c8809e60040cab97ea⟩,
⟨6525,0xda86c8f537a6e12587f02000e106082400f207203881a00b405802b015009202100f005c010005,31,0x58d06800eb9040e019c1a1997d2c883ea47d10a8815022a0013097cb2f8035dc6bc0d791b183dfc0080c281d3a3cd4c0f186e32f665c83e49392⟩,
⟨358,0x34dc24b08003841a00c806082c01520a004801e40e206802d0124032005,40,0x1ce2386cb898547041036a0cbe99771e7808e80b3194232281e143e48ad100840b6408d986e2fac65eccb9197c022618701a900830c6264046fb996432c005945cf94e602de3a746141392⟩,
⟨6524,0xdd56b1c49622506d02600f207103401800b40500248100032005,40,0x33a02a475386af14de2a0022b066704c261b0bf68541307c5f28c0e181d303260601040da600840b6408d8065047408cc03199762f5037d87a4996832e4004032e01130c380d480418631⟩,
⟨357,0xd3704001c20c806082c014008703c81a00b4049,43,0x65dccbe8d7e32843cf02cc02080f0a00fc56882100686010816c811b30dc6078beb197b32f835c80b30cad32c865800b28df71d3a044c30e0352010618c45cf8c2802de32cc2e6917827240034a730f7d⟩,
⟨358,0x3755b21d3767444601a808003401740b805802a410e070,7,0x454cbd40f2432e46590cb0195a⟩,
⟨3245,0x1babda76c843f8100070833418207903b01a00b0038,10,0xb1996ea2c883e887a80eb815a42b24c37197b⟩,
⟨358,0x1a6e08003841a00c806082c014008703c81c00d0049,60,0x18ae3acc108006709e816706568d0032d43c9479391531e782da407f011b303c5f58cbd81661efe18701a900830c624a18c609901173e05bc2e69392001a380034a06a109043828659996032b4636cc5098d6327c635cc8998da0d381b387059957185053987be867402ca4f0c32e1178⟩,
⟨3245,0xdd569bb3a21c10d403841a20c105d02c015209004381e80e003a,21,0x113c161440d4adf914b20083e18cbb17a81e263c90cb41972278645e0a73128631b66590cb0195a⟩,
⟨6524,0x3643ac8d4d83841a20700320130092047,7,0x3acc75096e31892340066d9964⟩,
⟨358,0xd3704001c20c806082c014008703c81c00d0049,56,0x226c3c5c057996a32f865dc79e0b690420019c07f181e32f632b46b901661efe044c1a900830c624a18c609901173e05bc2e69392001a380034a04821c1432cccb0195a31426358c8998da0d38382c61414e61efa657058686a10ce81b38cab868402ca19709e19178⟩,
⟨3245,0x66e84961e00cf04001fe0e1068033c19a0c1050025811c05b,6,0xa060e061cf0491cb7c8e9d⟩,
⟨6525,0x37adbaadd4ec873741e00d4067829010007083401820b0054828010e07903881a00b605802480c0022008,37,0xf31b9c3cb07d40cad206240b48e491422b7e339069e8d401892315ca3f0eb31d703400108006701fc0034a7306940cb83828279996a32e465d8cb4196432c065687059178⟩,
⟨6526,0xdd56c8758e2090fe07802000fd07083681b20d006683041400790340180092005,15,0x3bfcb3187e004123b100ce97141d7039c4b1a16ea32e465d8cb41644⟩,
⟨6525,0x1bd6dd56ea76439ba110878033c10007083681a00c105802a414008703c81c40d005b02480c0032011,51,0xf8c04a82071a0065f87368fa81e583e845388a8004c2046cc3617d5304c5f28c0e181d30326060cbe80101d3a18701a90083001a18c4c608b9f185053986db86910d1a19d09e1865c327c13cccb517a832e465d8cb4196432c065687059178⟩,
⟨6525,0x1baadd4ec873742210fd078033c10007083681a00c105802a414008703c81c40d005b02480c0032011,51,0x5910b1f8f2e1f0832b469e8446066a3124bbf915a055c3acc75c0d000b3a0840050006701fc046cc0f17d62f9265f4cbb196a32d065c830e03520106003431898c1173e30a0a7306940d4219d09e1865c0d9c6590cb0195a1c1645e0c9f04f3⟩,
⟨3316,0x1ac8d3767443981ca0c605c01b40d006202400e2068028013c09804701d00c002200f,11,0x33d077f89112daa25ac4740440087e10b0cb0195a⟩,
⟨3316,0x6eaf591a6e12587803981ca0cf06302000e106d03401880c105002400f2071034016c0b0050026011c02e00f,26,0x7960dce1f5216706568ce41a7a350067a0d000d281a1032e13c309043828cab996032b4382c4d7986130dc65ec2ce8446⟩,
⟨3316,0xd3704001c20d006403041600a004381e40d0049,86,0xa0b8e062c7259109238fa21f523cac89b096a066c3ae40578eb232d433d0cbb84461e780ab85b48c450b3a0840050006701fc03e808d9861303c5f58be4997b32fa3dfc089861c06a4020c3189287250c6304c808b9f02de17349c9000d1c006580cad18ad314263a8c9b98d6311063c0c9f18d73226636834e0e0b185053987be995c161a1a8433a06ce0d0819709e189af09e605982410e0a02ca655c8bc0cb3⟩,
⟨6525,0x3755b21d4d85201c20d103c81a00b00500248044010005,11,0x31247598cdb0420019c07f196a32e465d8cb41964⟩,
⟨6526,0x6d3b643ac8d4d892c3f817808003f41c20d105e01e80f20580260124070017,8,0xb382ac86720eb82de458d0b6e8d00⟩,
⟨6525,0x1baad4d892c3f8100070834418209003d01e40e206802e015809404900f0064022005,37,0xeb82c6806741f180a9012a081ccbf16441f422a00130811b30d85f54c1317ca30386074c0c9818303c65f4cbb196a32d065c800801130c380d480418631250e4a18cb204f3⟩,
⟨6526,0xdd5eb234dd9d112587f02000e106883040f407903901c40d006402c013009204701d00e006002400b804401e00c,25,0xad21ea81670b360fa219c83bfc1ec96f212d63a9447416e1088010fc624842c1a00336ccb0195a09e66184c37197b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨357,0x69b82000e106403041600a004381e40d0049,85,0x14171c0c58e4b2212471f443ea4795913612d40cd875c80af1d6465a8cbf1977088c3cf01570b690334167410800a000ce03f807d011b30c26078beb17c932f665f467a04f3135e0598cae1913327c6284c568b0d31b4635cc6b196009041a8434e195a1c1419d0342068d0d221a503670e0b1b6e38000b2990131822e7c7bf865c278630a0a7301130c380d48041863132ae05bc65985cd1efa45e09c9000d⟩,
⟨358,0x19ba12583841b40c806082841200790340124032005,20,0x46637d8cb200b732c00118241195a0086515470394560f983dfc9c90e9d0c380d480418631⟩,
⟨2921,0xd37092c1b40c806082c415209804801e40d006002d0124032005,21,0xd7e016e01183e480f529a005b47bf861c06a4020c3188dc90904548ca5e14ba32c8658043908e2⟩,
⟨357,0x1a6e08003841900c104381e40d0049,20,0xd4221bc33a06ce1c162da40b2816602de32cccab800d272419709e18e9d22f023887be85cd⟩,
⟨358,0x100070832018209104381e40d0049,37,0x108e02ec0b9478b9004322e6304c668785173e4b088178f7f0cb830a0a730f7d1c1205c48bc17aa0f980b64beb197b32e465a8cb2996202ca18c41a900830226003430e05cd⟩,
⟨741,0x34de1f00d404001700b0054821c0f20700340160092008,23,0x35c83f3806704123b1076c07f41d725dd489b115a1e2e3c94006997732c65ea8c0f197b32e465a8cb29962⟩,
⟨2921,0xd37892c3f8100070830416009003c81c40d005b0248064020005,58,0x48b96340834165c2c782551a0235c064789ad191032180b016441f443ea45400a8815020984be617c02fd45fac705002a08ac12087bf801018503a74cbb99631b6e1b3834a06840ce84f0c32e180630dc046c3e602d92fac65eccb9196a32ca658831883520106044c30e0f35⟩,
⟨352,0x1a6f08003841820b0054824010e079034016c092019,46,0xb00a2b1f443ea46720f2b1e58350056d8c4918ae3ac4108006709e603f85b482e5328464a8c608785173e30a0a730e090d2819708bc1806303c61b83e602d92fac65eccb9196a32ca658831883520106044c006861c⟩,
⟨352,0x8003841900c104381e40d0049,41,0x16342878591075c8fa200ce340479584f301fc0dd02410f25109253504e2816002cc1f3016c981e2fac65eccb9196a32ee65940b8996332c405943188352010645e04710f7d0226003430e05cd⟩,
⟨357,0x3757b2208003841900c1058028012208703c81a00b4058,57,0x2722d4043588a10e792b7e386c7cc85460452082868016f22e5a497897312e81f522c308470f55165a58bc569995a0c70369863e824a046665946fb196a00203a74089800d0c381734cb20c7f31822e7c5c10fe1205e31f80b013921efe30a08bc14e61efa5f58c37197b⟩,
⟨358,0x34da1a8064030415209104381c80e0048,4,0x215065946330c7d⟩,
⟨741,0x8003841900c1058028012208703c81c00d0058,29,0xf2525d805948470e0b2c5e65680b30ad130dc65ec789061c0b9a659063f98c1173e2e087f0902f18fc05809c90f7f185045e0a730f7d⟩,
⟨2921,0xdeb6d3b58f9d012586782300e106082380f207103401680b00550268064010005,16,0x1e582b107d41869248e013437186a20b3a010816601130c3865bccb3820a⟩,
⟨3251,0xcfe668823209104681600aa04d01d0050010005,9,0x122011f81ad447f004d00385f441050409⟩,
⟨2921,0x1b4ed63e7f33a024b0cf038418209104702340f207103401680b00550268064010005,11,0x1003510b69008432cc32e01131b4c654c596820a⟩,
⟨3251,0x1bd6da76c873f99a210487f02000e905e024411a07403881a00b00550268110048014,13,0x7de12163ae047e163924403e8435a8d0e0d8e386c2a0996f⟩,
⟨3251,0xdeb6d3b58fa6ccfe09f844221d0fe06a02000e906b83301820bc05802a412208d04381e40e206803001680b005502680e0048014,22,0x86390d610a84b14adf8e801f423ea07958f2c158861a465988e232de659c8178da632a66568105000d⟩,
⟨357,0x1b2208003841900c1058028012208703c81a00b4058,69,0xa2a10a82a34a3f0eb31d7018e0115186e196601d45b49185312a62b4c6d18d731ac3400b79125e32b6510897312e832842c30846908e17142cb4b17995a214436bc63e8c801e7608e8119996502ca3d20bd40df632d43a744710113001a18702e6996732c831fcc608b9f17043f848178c7e02c04e487bf8c2822f053987be82e5⟩,
⟨2921,0x10007083401900c1058028012208703c81a00b4058,44,0x2dd43e88738922c15005ca081f09e032ca6254c44104c18fa6368c6b918d32b450fc34b162f2a802ca8847065c27863a745cf82e51bee2e087f0902f29cc3df463f0160185045e09c90f7f30dc65eccb90165⟩,
⟨3251,0x36479d113f06a01980c805c02c015209104381e40e40710340160090040,17,0xeb932ee51f875e0f3c213a091c5d5914218fa3740cad000d18fc3cd4cbd9972⟩,
⟨3316,0x3647ac813f07a03500e906603201600a904401e40e40710340160090005,19,0x2a207968a2a2b7e2150a3f16ab1db03aa41160c7d1a0065947bf88e218fe3cd4cbd9972⟩,
⟨357,0x8003841900c1058028012208703c81a00b4058,47,0x427486390d622845738adf8fa91e5a3cb0b940ac519e84000c6b98d628844234b178cb32de44b989740b6915a261b8cbd997202ca37dc006861c0b9a6304c8b8b9f17043f848178c7e02c04e487bf8c2822f053987be82e5⟩,
⟨357,0x4001c20c806082c014009104381e40d0058,33,0xcb32de431ec97312e816e83f64c6d86a10d38656833a06ce1c1638000b282e50cb84f0ccab98c1173e2e087f0902f18fc05809c90f7f185045e0a730f7d⟩,
⟨741,0x1ac70d403681700b0054822010e07903801680b2019,7,0x3c5c8028d870c8237dc31b863a⟩,
⟨2921,0xd403841b40c806082c012208703c81c00b2048,12,0x32b405987058e0005ca45e0a7305cd32c831fc8178f7d⟩,
⟨3251,0x6c8f4dda6cd1f09f844a22110e84001e40e906603041780ba05802a413009104401e40e40710340190080038,26,0x5751639151a3cb498e883b145456fc8d714a310a85e04bbf885728fc3ae4cbb8ea91e782388c60997232842e28cad14e6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨3251,0x4001c20c806082c014009104381e40d005a,63,0x55a0bb8924b2a4c215c96290a022843ea4adf8f2c1f0a2b9c7a00cb30458635cc6b0d002de44978a2112e625d061b8586108d211c65ec8028b8a165a58bccb90d8732b419043220df70c7e0034471061c32c831fc31b863a0b9a2da40b298c1173e2e087f0902f29cc3df463f0c2822f04e487bf8160⟩,
⟨357,0x2000e106403041600a0048821c0f2068,45,0x10a02b7e23ec7c289091a025bc80bb995c25cc4ba06b90b0d1fb231f4350869c32b419d0342068d0d221a503670e0b19662da40b298c1173e2e087f0902f1efe00349c9065c278630a08bc14e61efa655c63f0160⟩,
⟨2921,0x4960f806d832013009002d0120032005,11,0x65a8cb280b718fa1208cad07c72e9a5d3ccab8c7e⟩,
⟨3251,0x19d008003841900c1058028010e07903801a00b4058,47,0x45b47ab1521206e18e063e9771200808cccb2915a2874452cbd40df632d43c4c7920c8032e461b0cbd97d42fac03d424119522c5e654c74e861c32ce659063f98c1173e2da40b281600b9a4e480068f7f185045e0a730f7d⟩,
⟨3251,0x8003841900c1058028010e07903801a00b4058,38,0x1068eb90a94386ccbb915a32f63b686d30f3c1e2e65c8b940d8c1e945ea8cb5196518fa656865998c11bee2e7c5b48f7f272430a08bc14e61efa044c2e6800d32c831fc0b00165⟩,
⟨3251,0x4001c20c806082c014008703c81c00d0058,44,0x1eac2b24c37116d1d5265eca900ed81e4a65c8a3e17712f5465a881b913622b465945ba18db18cc31f4c6086a10d3865685cf86740d9c382c7048e00196619709e18c2822f053987be861c0b9a655c63f0160⟩,
⟨3316,0x33a024b08003841900c105802a414009003c81c40d005a02c0120032005,47,0x5ba873899131a0035c8c6d049505fc50e42708fa11b5e31f4795823a32ca2b10bd40df632d43200cb9186c2f8c65ecbea17d32fac03d4036848232a41f2459699531d3a1870cb7996732c831fc5cf8b6927243dfc61414e6⟩,
⟨3536,0x1a9d07e83841ba07902c0154028005,9,0x20a1a02151cb750e1b32f665c8cb51965⟩,
⟨3802,0x7f035010007e83941b80bc05c02c0152087,2,0xb1c915a⟩,
⟨2394,0x4001c20c806082c014008703c81a00b4058,52,0x136608144ad020d04563ae476d0dd03226650cc6c98da31ae6358a1e14392c883e88cbb997b1e5636986d40f3c32e45ca05628d8c1e945ea8cb5196518fa656867a18c11bee2e7c5b48f7f272430a08bc14e61efa044c006861c0b9a05800b28cb3⟩,
⟨3316,0x36a1b23cff674449623010e86a01e40e907202e01600a9044021c0f407903881a00b0038018005c022008,21,0x9411f60ab8282147c088c16708e4827015925a8c8a18eb92ee2004000697c930dc65eccb9059d⟩,
⟨2686,0x6c8f4dc10007903841a00cd06082c01520a0044021c0f2071034016c0b0038018005c022008,44,0x245038189068a7e2aa62898ad714a3209e45048a111c92f025dfca3f0cf420023a7479a869431822e7c70498d631ae636c34e0e0b18505398cae0b0d0d421b3833a19570d0819709e1917832ee3cf0700059d⟩,
⟨3245,0x6c8f37424b118078033c10007903901c20d0066830414008e03c81c40d005b02c0130070017,20,0x2de432b46720fa90b383d545650ac91db03ae4bb886940cb865dc79e0e0030dc65eccb9059d⟩,
⟨3316,0x7f02000fd072838419a0c1,2,0xb1a1644⟩,
⟨6525,0x6eac1f807903881a00b0038,3,0x3cac56b0fa2⟩,
⟨2686,0x1a9dd3704001c20d006082c01520a004381e40e206802d8160098038018005c022008,27,0x32b48168cf414fc3404c6d98ad31ac64f8c6b991331b41a703670e0b0ce84f0c32e1957185045e0a7317aa32fa65c8cb51965⟩,
⟨3245,0x1b50d6487f035019e0cd04001fa0e106082c015209604381e40e206802680c0022008,26,0x92393c6282e3ea4223163f1db45dfc8ad096a055c3ae47590095045813e800693c322f05398be4986132f665c8cb51644⟩,
⟨2394,0x2000e106403041600a004381e40d0058,56,0x1592167075c8ce219e829f86808cad32fa1674166186e2fac65dccbd8f3c32e45ea8cb5193e314262b4cb2806d31ae635863e98c109041a70cad0b9f135e382833a06940d9c382c7048e0012b432cc32e13c3185045e0a730f7d0226003430e05cd32ae31f80b00165⟩,
⟨741,0x1ac7d36092c2000da06082c01520a004c024010e07903801680b2019,31,0x4928c6c94262a4251080fa14912928456c41b102d206a3c5c79282e5001a2388b17995a31822e7c61414e61b0e37dc31b863a2fac65eccb90641⟩,
⟨2686,0xdd5e9b04961c008003841820b005482800f2068,11,0x55885478a2a2aa83e885cc9442174250e461414e6⟩,
⟨2686,0x2000e106403041600a004381e40d005a,44,0x1cb46284c6d98d614fc35c868002fe092a1384172806d09045f24ca90d8732f61f24596962f32a637dccb9195a16d21904322063f1efe00349c913c31d3a45e07be996418fe05800b28ded0c6e18e84ad05cd⟩,
⟨2703,0x6d4353ba6ece888c035010007083681740b805802a414008703801700b204a020006c028011,14,0x62101771d72122cb718d7222b4454c78b8f25001a65a8bd51965⟩,
⟨3245,0x1b7ed4e88c03c019a08003c01c20da06c03401740a004d81e40d0060,6,0x71317131efc39d4bd51965⟩,
⟨3251,0x6dfb53b9fece888843c01d008003841a20cc06403041600a905002400f407903881a00c005c02c8128036005,25,0x120d243651f847d94172c883ae473c89091dfe344811616f302ee34049418ded311065eccb9196a32ca65dc79a8d72⟩,
⟨357,0x10007083201820b0050021c0f2068,72,0x1e2242c3698eb911f64c4897e93241c0c5c68a1c09631a7c39bcb6e8cb31ae432b44d78f35151e65dccbd8f3c32e45ea8cb5195c31fa644cc5418a132ca2c34c6d98da31ae635863e98c109041a8434e195a173e382833a06840d1a1a4434a06ce1c1638247000a7e1bda25680b2865c278630a074e917829cc3df408985cd001a655c63f0160⟩,
⟨2394,0x24b07c03841900c10508120032005,13,0x196a32ca02dc63e848232b4515495b0e0728ac1f30cab8c7e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨352,0x4001c20c8060821c0f2068,31,0x2d86f607c610de041cbeb197b32e465a8cb2848218fa548c43914bc29744b080b2895a32ae659063f0c7f02c03dfc006939222f023887be85cd⟩,
⟨357,0x6eab3a024b07e03c013008003c81c00d005a02c0124032005,19,0x199c2a082d904a21a8802302081b4c08ec16882341efe004032e01130c380d48041974f⟩,
⟨571,0x33a024b04c02000f206802c014009204401c0050010005,10,0x3f9801515a61004c3617d530386074c0c8343⟩,
⟨721,0x1bd607f03f010007903881680b005602a013c07c037,9,0xb5d1aec61ec6a698681f502a10cb78d7f⟩,
⟨2686,0xdeb82000f206802d01600a004f02480dc010005,4,0x1892084019b981e⟩,
⟨721,0x69b02020e106803041600a9048821c0f206802d0160092019,49,0xabc02c40b4453f0d4019ba081c104023b192428a8adf92c531242da08cc8bad27e44978846993c31823f987ec9073278630a074e94e602265150b39035201065d3c586162f165a0594cad0ad70c3859c4b378fac22f04e48006902f⟩,
⟨571,0x34d810107083041600a9048821c0f206802d0160092019,22,0x6810233040e082011d92e61ae40b449c90e9d02263eb01a90083001a37d8ba7995a22f065c856b861c⟩,
⟨357,0x1a6c08083841820b0054821c0f206802d0160092019,24,0x5fc5f1827084f32fa612083e48adf04760594ca90b2d32a665689c911781f5859bcb388ad70c380d48041800d⟩,
⟨357,0x8083841820b0054821c0f206802d0160092019,46,0x36c016216ac165c5158ed21dae32406440ea30084046c03282222fa8606cc21987b1f423ea0cbb186c30d661a4c34186e32de3c887a49968156a659ccb2196002ca0d48041800d1d3a45e07d6166f2ce459c456b861c⟩,
⟨571,0x369dac8d4de7f32ec24b104848023010107083041600a904882200fa07903a01c40b005500c8040010005,28,0x8f8550497308fc1a0051f84870eff04143ae059c0541166a199c333045600840b6432e0c281d3a044c30e0fac28a8659ccb21875⟩,
⟨357,0xe1064030416008703c81a00b4058,75,0x3f588a390d522842eb4c488fd920f650183848fe425cc1ad43510d000d9634382a20079047640bc119995b01ec2b7c7a999731bec2c30ca917ec2fa83e84cb70b2d2e9e58bcca9986c30d261b879e8f2232ce656856217ae1e9a659063e8c8018fe0594cb29972158c2b5c7bf9392278630a074e917829cc3df4089800d0c3817347d6166f28a859c8b388160⟩,
⟨357,0x7083201820b004381e40d005a,61,0x5051ab412087c6093520f6383c47486b50d5a24183620b49022034004ea983f1d8208ac6bd8d7822843adc6f38f3f145428acc308fa21f522ba8548197b1e4a65c8ca90641165a654ccb2195a1b1831fc31f863a0c6e18c40b28e9d22f053987be8113001a18702e68fac2cde59c8b388160⟩,
⟨571,0x6ea442810107083040f20720340160092019,9,0x6341f303a9c7a80ec415a661b030e0fac⟩,
⟨721,0x92c2020e106403040f206802d8160032005,41,0xa7101e60984270011b00545f38bea023b1c140d48cab8c7d32c46594cbb196a32d03c90cb90ad70020020c6140e9d0c383eb0b378db70d9c1a1033a13c30cb8659c79e996432c065687058e00⟩,
⟨721,0x4961010708320182079034016c032005,18,0x75b8dfe1f522ba8792997232d4659463e863105a26568705861c1f5859bcb391671⟩,
⟨352,0x1c20c8060821c0f2068,33,0xf318fa2b0ccb28f2432e42b1856b9964090418fccb01523250c21c8a5e14ba258427140b2817105a259c4b39166f1f580580006917811c43df430e05cd⟩,
⟨357,0xd3604001c20c1054821c0f206902c0124070014,43,0x55bcb718d021e8a65a079200a9198065ecc6b19762fa25f40beb14420fe83ae02410adf250c456c89b115a257e6304a1d0b9b32a45158ba7962f32a621c8cad000d272430a08bc08e229cc3be46580cb8⟩,
⟨721,0x67401e40f107082e01600a904c021c04201e,3,0x420c37187c9⟩,
⟨2517,0xd3704001f00f107403841900c1054824410e021,12,0x211c1e045c112ec205e4e486141914287453508bc07cc⟩,
⟨357,0x8003841900c104381e40b0049,59,0x1984241004b01583400a9016e30fe85250a489153226c40d4c608b7417361f1c3e309d505a264a8a1d197b29a865a078f1976198e1f30cb3804205b265907778eee32c005947590352197032c86580f7f01064e4832e13c3185045e0a730f7d0226003430e05cd1df2655c7780160⟩,
⟨721,0x34d824b08003201820a9050026010e06902c0120070014,37,0xc411d700054640009432f623f0be897d628f81fd01b4848215be44d88ad11d6257e656cc608b0c17366548596974f2c5e654c439195a001a30a047114e61df2659ccb20c7f⟩,
⟨2517,0x69b73a024b08c04001f00c806082a41300870380160090038,14,0xb318c1090465480fa810732a60034614196418fe3d28cb28c7d⟩,
⟨358,0x69bb4da1e008003e01c20c806082c01520a0048821c0e0048,11,0x2e7cc608b8202cc4e48614117829cc3d28cb28c7d⟩,
⟨357,0x8003841900c104381e40b4058,54,0x241048b0cc2454c02007c61882010816c8eb906d2456880398c1173e2da40b309d5322850e8cbb997b1b4c535079e0ee032e4363077d8f4a32d4659463e8eef1ddc0b444ad01651efe4e4832e13c3185045e0a730f7d0226003430e05cd1df2655c7780160⟩,
⟨357,0x4001c20c8060821c0f205a,52,0xda614f02bf08fc14203b80165147c0fe840c481a836905ca1f24beb113623ac4afccbd995b31826334cb90b0c173618d4596974f2c5e6590439195a12b431fc31f8637195005947bf9392185045e047114e61efa044c006861c0b9a3be47780160⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨172,0x2000e1064030410e079,50,0x2458c4122a63b807590efb32d4659463e80ac2a403b60a3e07f40904525089b192a205e40d4c60943a16e82e6ca680eee0d4265687050e070ce81b387058e091c0005947bf865c278630a08bc14e61efa044c2e6800d1df2655c7780160⟩,
⟨357,0x34dc101070830415208703c81a4092019,42,0x7d211991456400c8240fa21f5229c881786e31e403ac03e4846600843c9879482d901ea2adc6660352199032e06590ca819603dfc041939222f02388a730113001a187077c8fac2cde5150b391671⟩,
⟨358,0x6eaf4d810107403841820a904381e40b0038,20,0x1f482148515902f150a2b7c9c913c311c45150b17974f32b445e07d496721f4459c4beb197b⟩,
⟨741,0x3c81d00e106082f81740b00548280122087,13,0xbad1fc66364c4418c2318062fc80190a1205e30a08bc14e6⟩,
⟨172,0xe1064030410e079,55,0x141017f059709c201b408f04820f920b945b40aff1e803b8079286350c6e0598beb17c90c9c65487d4997b165a5d3c705962f329e654c77b887232b4659063e8c7f02ca659477d96712ce45150b378fac01583bc077c81600c3817344710f7d22f04e487bf800d⟩,
⟨352,0x1baad6389281c007903401680b003c0148090028008,15,0xc14bfb852630d661a4c340a56182c14eccb38f7f15e42eec5159765⟩,
⟨357,0x22507c03801b60c8050026412c088,6,0xb5411b332026274b90172c⟩,
⟨358,0xd6369b03200d006082e813209104381c80d005802480dc052014,21,0x2071a040d049118d3f0026548482584091fc0466423d995a032e0d4c041800d0a1840b894e9296⟩,
⟨1163,0x6b1b4d80f106882440e405802480a403a005,7,0xf2c04d82071a044b9c6b90114⟩,
⟨358,0xd6369b04ce22408003c4182099048821c0e406802c012405201d,14,0x94f95c62aa805987f0048b145656fc817129602280034c4998d8⟩,
⟨1485,0x3c81cc0d005801e00e0048014,5,0x186d0a5e2b444ee8f3e⟩,
⟨2394,0x375424a11283201820a8050026411008703c81a00b405802480a404001d,47,0x43347658fa81d182b2c6d30c0e17fa61ac6bb007f2fee5fd0bfd1976035a3cec64b89932e643728b9596a826424ca099311b31fd66404c66989d1efe28ac86895bf05c80d4c04197650158173408a06c3032e00345790bbb⟩,
⟨2674,0x99c2f207903901a00780380148090028008,6,0x18297f70a4c61acc349868⟩,
⟨352,0xdd569b04941000640304150099048821c0f207003401680b0049,29,0xab117fa3a30792016612b405807bf902e252c1e4853905cd02281b0c35a905d2b7e654ccad03530106065c006886d15e42eecbb280ac⟩,
⟨358,0x1baad916b1c49417807001e40d0049,9,0xa2e182c3a20cb38f7f15e42eec5159765⟩,
⟨2394,0x69b049407903801a00b605802480dc0600290100074020005,22,0x23883410136028004f83c117fa6070c1a17df00fe5fe019581ad06a6020c2e681140d86065c5790bbb⟩,
⟨2686,0x13385e010007903901a00b003c0148074010005,7,0x20800260dce112e276451595bf⟩,
⟨352,0x1a6c12504001900c1054026412208703c81a00b0049,29,0x16012b43018cbd97fa035a267c53f0a720b9a045036186b50f2441742860af2177628acadf97650158654ccad019706a621b4041800d⟩,
⟨2394,0x20903e01800b404c02480f004802000e8044010005,6,0x1040cdc00620304c1f17de⟩,
⟨2686,0x35e422110483f41e20cd060827413205c02c0124010005,8,0x4c36642049661240864f8c54140d⟩,
⟨2686,0x1a6c12508942000f106403041500a004c821c0f206802d0160092026,82,0x2b4058613bc36c056595db1eac3b2c371911121964908ad915212ab654e8a2098d7315c29f86f7102d206a5aa47f592f932026334c4e8f7f15e4570886898012fe834080b3164416c057387d40bdb250e56fc357983e263e1ad44ad0b440f2029c47420e8632e465ec0748fa717bc61acbfb92862ff403b4c0e17f82fea0dc4515976501582eec241016032a40d4c041819710da0034ca9995a⟩,
⟨2686,0xd3609282000f106403041500a004c821c0f206802d0160092014,61,0x151c27bc556c91816e928824bec902193f31b062a453f140d263e1ad44ad05261f502d103c80bdb14e23a1074300e92b8456fc0cb8353250e5fd0bfa8ad115e43408076981c2ff00598cb9197b1f4e59105ef186b2fee4a18bfd037109040580ca9195332b428acbb280ac10da020c0068bbb⟩,
⟨2394,0x34d82090a004401820a103e016809804902080dc06002400c0044010005,11,0x25685a200f40b4e13b49b487cc0bc2654ccad17de⟩,
⟨2394,0x34d824a08003201820a804381e40d005a02c0124030014,39,0x29887920e841d0c29f8074895a032e0d4c26497f52f8e602cbfb197232f603b4c0e17f81f4e2f78c3597f7250c5fe81b8848202c01784ca9195332b428acbb280ac10da020c0068bbb⟩,
⟨1627,0x92838210007f83f41e40f106d03341820b70500274132087,22,0x32d924527bc1a6c81696612dd24bec7f5993e31506274c5098ad31ae6360c6b10d12c88573898f940d⟩,
⟨2686,0x3753b21d3609282000e0060828013208703c81a00b605802480a4028011,72,0x7b810a466f02ac1d8e1b8c20497782792481086593be31586340ca116e92c5a56c8a908b292ab654e8a20865b281a1ad4ae700a71f501e407918bdb14e2298879d8e841d0c03a4ae1195332b44344adf819706a61324bef18532fea5f1c5688af21a0403b4c0e17f802cc65c8cbd8fa72c882f78c3597f72ff40dc45159765010600345dd8e09⟩,
⟨2394,0x1a6c12504001900c1054021c0f206802c0124030014,23,0x29c2d387cc14fc256894392862fbc5fd41b8848202c01784ca9195332b428acbb280ac10da2eec041800d⟩,
⟨352,0xd3609282000c806082a010e0790340160092018,32,0x4dc29e819f834114de2b4808b055812b461acc0e18132fee5fe0bfa0371090405801a9886d0020020c0068af2177628acbb280ac32a41784ca9995a⟩,
⟨2394,0x8c044221d0c804001ec0f207883181820b005682a414c0a4050024411e087,5,0x121924164244a87992a⟩,
⟨2686,0x6c801c007903401680b0056024810403a005,7,0x148c1040bfd1afe3a305790114⟩,
⟨2703,0xd9083f81e0079034015808203e01e00dc060020,12,0x14a861a87d40f2432f6602cc04980f0e40303ccb78af2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨2748,0xd3609282000c8060824410e0790340160092018,57,0x40b0cc81b343828a7e1d182a3c4ad044604e85a80b990dca31866300b54129826424c9408a06c332082aa4ae7152916d03fac35a86e3138243b087690e421cc43ac3c9105d20c217588461296253a3dfc008000d177628ac86890320bc2654ccad114202c056fcbb280ac⟩,
⟨2763,0x3755a6c12504001f00f107003201820a90500264120087,35,0x5528bb615862280496013815102d405cc8b541321325464108d98feb3118548487690e621d62aa4aae95c621bc535087b8010001a28ac8689032228456fcbb29286⟩,
⟨820,0x6eab4d824a08003201820a9050026412008703c81a00b0049,24,0x6683a1052c80f309e630187488f14159665dccbd0f7f001a2eec515928606b81208ca9195313826568bb280ac⟩,
⟨2649,0x6eaf3a024a08003c41c00c1054828013209004381e40d0058,12,0xe7a1e647bd90de21ee2eecadf89c12eca603cc37197b⟩,
⟨2921,0x125047022010007e83e81f00f0066832017c0bc05d82dc1520a004c821c0780300100074022008,22,0xb5596332d4643e4c9e991504e44eec9dc84461c361a6c15600c1017a024c008000d21a240c88a115b2⟩,
⟨2921,0x3757b21d3609282000f006403041520a004c821c0f207002c0130092011,40,0x3136431c7f908410d6a2da4b1688702c8834088720fa21d103a187bd8c0f181a2d103c80bfd145a3c947bf8af2177628acca990d12b7e2388819035c13826568bb280ac2f925f8cc37197b⟩,
⟨823,0x69b049410006403041520a004c824010e07903401680b0049,22,0x19b833509e630185b48a5901fc6078cbd8334138200345dd8a2b2eca02b0943035c09046548ca9995a⟩,
⟨2946,0xd3605e41820a104c820006e011,5,0x4ed301c5f78c369869⟩,
⟨3223,0x3755b21d36030414209904001e40d005802480e006e011,6,0xcbb0f3b14e22b445c1145e⟩,
⟨3251,0x36f9ac6cbb08443e010007883a01600900340160092030010007c018005,12,0x2af835c869f8d020570032807f17c630364a181ae0482⟩,
⟨3965,0x1baa12505e01c007903401800b00550248074022005,16,0x33a3890018825114de08206d30d9a00202bc85dd8a2b2eca0d707189972⟩,
⟨712,0x3755a6c12508401c00c105082640f807903401800b40580248074022005,17,0x2c8303413c007f0cdc1efa03000ff186b2fc061005dd995306b81b8c9b6995a⟩,
⟨712,0x1baad3609282000e006082a4142099048021c0f206802d016009201d,35,0x6310ac011171a7e3408a8800ca01fc3c50be3181b180c0b2060b0c0d133e2ff464b945e1efe00345790a2b2b7e5d94943048232a4654c3e60c1b17761b8c9b6995a⟩,
⟨703,0xd3609282000c8060821c0f206802d0160092018,47,0x610466e18560410337800d00f0033023a421482ac057e303425304db01fc13b40ff02b609366078c0797e32f9265ec164009302281b0c37185a726da1f3019b800d177628acbb280ac0bc205801ae048215786548ca9995a⟩,
⟨712,0x69b049410006403041520a004c824010e07903901a00b0049,34,0x12c17be087e10ec7520210055c25b415880a000ce0cd42798c0616d203f8c30981e2f922964cbd8334138200400068bbb2eca02b0943035c09046548ca9995a⟩,
⟨352,0x69b0494100064030410e0790340160092018,49,0x1927318232cc88b899f2a20059879d8c9728bc65c878a186a32f61288bf017df2fc60ef437b00a70126045036186e30b4e4db460d87cc059036dc6d00e00057e12089430abc02c000345790bbb145656fcbb280ac32a41784ca9995a⟩,
⟨703,0x1ba907f038010007902d80f8076037010007c03a014,4,0x1f50148437a09db⟩,
⟨712,0xdd4e9b04940fe07002a0100079034016c09203e010007c03a005,11,0x1fc0d68988057e020c5790bbb14565d944368114⟩,
⟨712,0xd3609282000e0060824410e0790340164092018,40,0x5c63ea06f40c0e133e0b206f70d861d140b9008a06c306a6065cae70b680d6a1b8c436906c0f24417483085d6010600345790bbb2b7e5d942f0995332b437b464b0c99195665bc7460ca7⟩,
⟨820,0x23805b0208074022005,4,0x782024c24e8114⟩,
⟨823,0x9284581c008003c41c00c1050027c13a09b,8,0x2b3451009e4942c2b8456fcbb29406⟩,
⟨1186,0x1a6c12508b038019c09484001c00c1050027412809004001e40d005902480c0052020,37,0x40e08541bd8371833725f63c5068104a70b101d005dd8a2b2eca6544241195232a66568bf217c72ff0602cbfb016630d65fdc6bb0e3132e465ecbfd0ca719325fd064b1406⟩,
⟨1186,0x69b0494100070030415009604802000f206802c8124030005,73,0x26e087e0cf8157096d09e6025c78a0537066e082476212741c4851002b7142c04bc1e6425207800efc128897a12f626ce13b40080af22b8456fc6f6835c09c865780cb98012f94604cc0e17c72ff0602cc2e97f630d65fdca03131f0d6a0cd06bb0e3132e465ecbfd0ca719325fd064b17de2fea0dc44368a2b2eca020c241195217761784ca9995a⟩,
⟨1186,0x34d824a08003801820a804b02400f206802c8124030005,59,0x58b4ba9159a2dde5034a208d021f503c503a0194218323038603079025ec4d9c35985a709444c7ca0306b5066835d8718816632e461acbe397de32f65fdcbfc17f52fe85fe81b884e410da3dfc0418bbb14565708adf976532bc17846f68c96193265bc7460ca709046548ca9995a⟩,
⟨1335,0x6c8b5e60e003001680ac054,3,0x36186f70e8a⟩,
⟨1754,0x35e79d012507f02000f007002f017609004001e40ec06803001680ac05402480c0030006,37,0x5750db40978769162d0e123a98b20893930885f2c7620f54168c35e46bb8eff15d22b9c4b6096d30dc6184c0784f315d465ec79299720a6e2bc85dd8a2b2eca1208ca91953⟩,
⟨2649,0x1c40b60490208074022005,7,0x5f18bf002b60668024c24e835c⟩,
⟨2649,0x6eab4d824a11608741e00e006082f81780b2054826412008704001e40d006002d8124074030,34,0x7d4039f30dc2ba48638f5110824c7c35a8a5909e63a1078a0083001a2bc85dd996f1d181208ca9195332b4238899c91422b843d5886418cb21a256fcbb28e00⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1754,0x1a6c12504001c00c1050021c1000790340164092018,51,0x4f2449c9274168c1ad4574833430dc603cbf1997b14b21b687ab10c82b642ca8c65994210e0308861094d4313e626c9b90dea21f027040080af2177628acae10ded194e325864c8cab0904654847104a2059043442f0995332b456fcbb2800d⟩,
⟨191,0xd3609282000e0060821c1000790340164092018,62,0xb1f97821f423ae05900f941d083c5032b0670017e276c6bb197b09b65f74bf184a1127c13b41de86f632844ce4573809302281b0c371911623682e082d3936d183a307060d87cc0db42bc85dd8a2b2b8437b464b0c9932de3a30653848232a440c88a104a2059043442f0995332b40034adf9765⟩,
⟨1754,0x33a024a08003801820a904c824010e08103c81680b2049,39,0x55fc69f8d022a1e64a899c80ca0e801b8c88b11b42f924378a6a0f7b32f63c94cb9053719440034ae110d11bda329c64b0c9919561208ca9195320644508adf97650f20267c6030bbb⟩,
⟨2649,0xdd569b049410007c03801b00c806082a412008704081f80e006002d81580a8018,35,0x576c6c291af264246b07d4189f2fc6630c19a11170b4e3074a880acb29a83a2860a8f1432e400345dd95c221a265bc746048232a440c82f0995332b44508adf9765⟩,
⟨191,0x34d824a080032018208703c81a0092018,39,0x21048639339313617402d386b506685f8c7d48f7b32f6296436d0c0e180c02fc8a108e2094412081640c99192c329c6f6816021a217847bf800d17765708adf976501586548ca9995a⟩,
⟨191,0x1a6c12504001900c104381e40d0049,23,0x641083b935f0f3e05a414f0be603f429b031583520c46194405f995332b43dfc041800d177628acbb280ac⟩,
⟨352,0xdd56a6c4940c806082a013c099048821c0f206802d016009201d,50,0x54d09932e2e4c849940df61fd60594c4e98933122466482592e70e4034f468006f60dcc060c371980e30945f7860186be30da61b0c348e8832d4059860b13b432e43dfc0068af21456659ccb210d12b7e5d94056102e253a4a583618bbb⟩,
⟨712,0x358e17804001e40d005a02c0124082037,2,0x53e0a50⟩,
⟨1186,0x4941000640304150099048821c0f206802d016009201d,46,0x70d82162aa4365c990932b1bde3fac856993e02ca6274c6c98d731b03de4b220f2523623e887d48e881ef630346070c0617fa0b20c37197b02c03dfc0068bbb14566590cb000bf21a256fcbb2902e253a4a5883080ac⟩,
⟨1754,0x6eab58e24a07001e40d005b02c012403a014,16,0xa3019f0c2517de0d9a1af8c3618691d10059860b19721efe659c3618bbb⟩,
⟨2649,0xdd5eb1c4940e00608280100079034016009201d,19,0x1c804c986be16cc3d58b220e881b9c2b585280af2145656fcbb286c31776603cc37197b⟩,
⟨1186,0x24a08003201820a804c824410e079034016009201d,33,0x189508f663686b90f7901401024792886b035a0f047440e87180c267c3c80bfd14b26078bfd17e332f61b682510114001a02b05dd996432c002fc2861296⟩,
⟨1754,0x6eab58f9d107c0380150041,3,0x3a206019972⟩,
⟨2748,0x67442500e006082a01020790340124082005,5,0x86b035a3a1c4cf8bfd⟩,
⟨1186,0x12504001900c1054026412208703c81a00b0049,30,0xee899332ca3d58b22196a1b9c2b585280abc30dc5fe8cbd86da32a61ad42510f7f001a2bc85dd8a2b32c8658005f929620ba56fcbb280ac⟩,
⟨1186,0x9282000c8060826412208703c81a00b0049,46,0x5ec0e911f523a209da0a88181e256813816a02e646300b54129826424c94c821529155257388d98feb21d843b487210e621d642308a104a2252c4a7481710d11efe00400068bbb145656fcbb280ac32ce6590cb000bf⟩,
⟨2394,0x6b1f3a224a07003041500790340160092005,18,0x43581a21d6220805468ec41b9c2b4c55e186e2ff465ec36d0f7f15e42eec5159765⟩,
⟨2921,0x1ac8d4de68c2c00e0048823c10e0800308160092020,8,0xdcc34f4370904b2090655ccb11965⟩,
⟨3223,0x100066830416e0a9050024411c087,4,0x232e423081792c2⟩,
⟨3251,0x1b7cd9084001e20d006783341740b805802a4110087,3,0x4008abe1514⟩,
⟨3462,0xdd56a6c4941600a405002381000700304152098048821c10006802c012403a018,40,0x1400eec64589841e1832cc9728d3d134c1b982d486e12556325c5b48d0003061af808a06d1001a2eec51595c22b7e5d94cb399530bc240bc96119681e923a20cb2195732c46594cb51972⟩,
⟨3921,0x3645a9bcd18580290100070030416e0a9050024410e0800340160092020,17,0xd0f18a41d90108075d1ae434008cc8c9716d2003481792c232d43a20cb2108c⟩,
⟨3462,0x3755a9b12504001c00c104c024410e0790340160092018,51,0x77c7860d002188325c3e710d3209050b037086e80ef43d4495385a61b0c6550cab9962301c6128c0d985e2fbc6594c36986c30d661a4cbb17a81d1065a80b30f4932d03058cb90f7f17765708cb391422b7e5d94961095a32a61784cb2000d⟩,
⟨3965,0x37ae0e004001840b605802080f003a014,6,0x28c067c0d9a1af8bf1984c⟩,
⟨3921,0x353624a0800380182098048821c1000790340160092018,39,0x1b843740ffc1ea24a9c2d30f7d32a8655c7588a8d1eac3b105a305582c883a201640dce15a62b585280af2177628acadf9765205e4b084ad19530bc26590006981e309861b8cbd8d86⟩,
⟨1186,0x9282000c8060824410e0790340160092018,53,0xd73011605ec04d85a6047834009539593259e51008a7914e32a8591079e0f171e4a655c7d10fa91d0a3a207448e871ef630346070c0616881e405fe8f5115a261b8bf1997b1b0c4b084ad19530bc212880068af217765708adf976501586590cb000bf⟩,
⟨3462,0x1baad6385802900e005402400f206802c0124082005,21,0xdf800ca1d9825804f2096c1208ca919530db401e860b19671efe3a20cbb196832c46594cb51972⟩,
⟨3921,0x1b4ed63e68829011c04e02400d006102c0124082005,7,0x194279035c0668120835a9952⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨3921,0x1baad4d89282c014808e04001c00c1054826412008704001a00b0049,37,0x6b40904060c07f0d002b0034f437306e11ea21e5c7f9189f3188630c88b951421bc535081913b4001a2eecadf976532ce3a20bd4197632d06590caa195732c46594cb51972⟩,
⟨3921,0x1baad4d89282000e0060824010e0790340160092018,34,0x6fc00650ecc12c027904820bc00d583c48f511b0c6550cab99623094606cbef196530d861acc3499761d1065a80b31968182c65c87bf8083001a2eeccb39964⟩,
⟨4004,0x3757ac7cd109281c00c104001e40d00580248060022005,24,0xb4e264c39004b606682d987ab0b462c883a201640dce15a62b585280af2177628acadf97652fc6603cc37197b⟩,
⟨4227,0x8003fc1e20ee07603801a00c105e02e01600a0,4,0x31b664a8a209594⟩,
⟨4292,0x1a6e08003fc1fa0f106e03341820b705882a0134028,8,0x2dd26508b1693b710cc556ca9d1644⟩,
⟨47,0xdebeb23537a6ece809282000ff07e83c41c00c806082a013209002600f00600280100074010005,38,0x90d091119de00bcb1996610dc664f8c45936d324c64a8841959421885bf06b90d3d1c361a6c15a02b3018202f404986d114565708adf97652f925f8c241195232a65910b778d00⟩,
⟨6209,0x12507042000ff07e83e01e40f107003341900c10500274132087,8,0x2d52640432d936731b05708adf9765⟩,
⟨5241,0x9282000c806082a010e0790340160092018,74,0x982178628f25db0b7f10cb2df85b78c9418d01a7a6500c9e9942006e5ba4ad90b2a27bc2198862155b2a745100c20940d263e169c35a802f2dde59107928d001f443ea47428e881d123a1c7bd8c0d181c30184cf8b440f202ff47d200fe01d40d7086884820bc26548ca9895a1efe00345dd95c22b7e5d94cb217c92ff46078cbd8f510944658005f80ac⟩,
⟨4004,0x3757ac7cd109281c00c104802000f206802c0124030005,3,0x12087d21952⟩,
⟨6526,0x37afb21cd189282000e006082f815209904382000f2068030816c0b0049,27,0x1aac39e85630f981b8487b90de145a3a44c0785942b7e2d987be8558168c655c7588a8d1b9c28acbb28ec415a661b85790bbb⟩,
⟨4004,0x6eaf58e24a08003801820a9048021c1000790340160092018,32,0x9e426a4241073d0bc01e24cbf0fa432a85738cab8fa91d622a4c5468ec41d100b206e70ad314a000345790bbb145656fcbb29967301e6130c37197b⟩,
⟨6526,0xcbb044012005002480c004000c,3,0xd7015c0482⟩,
⟨1186,0x494100064030410e0790340160092018,62,0xaf1949c2ef85de88aa0e1b0780045035a18bf26d2445c2f0197e18b008400500d722b2651008a7914e29a86550b220f3c1e2e3c94cab8fa21f523a147440e871ef630346070c06133e1e405fe8fa4228451e4568986e303c5f8cbe4997b1ea212880068af217765708adf976501586590cb000bf⟩,
⟨669,0x3755ac712503800f206802c0064014008,11,0x180014e8e881e923058cb90f7f177628acbb29967⟩,
⟨1186,0x24a080032018208703c81a00b0049,21,0xdce0f20167009f811b30dc5f58cbd829d06a41288041800d15e42eec515976501586590cb000bf⟩,
⟨3921,0x1b50d91eb1f34426708003c81b40d8060824410e08003c81a0070018,30,0x75c8ec42a9a2ba4a8e1620152a2a48c4e955d2b9c5718ca1193c236641a094a1296205c434422a85e11efe28acadf997130dc65eccb9050c⟩,
⟨443,0x6bd758e24a07003041000790300124052005,8,0x38a06ec5dd8a2b2eca65eccb90e88⟩,
⟨4004,0x30416e0a904c824410e059,3,0x37a894b12c2⟩,
⟨1792,0x1ac8d4de9bb34619008f04701600a0048822010e05b02080dc04001d,17,0x4110e00199069e86e12096412022308f2230a026820483c102280034cab9953⟩,
⟨5241,0x364626708003c81e20e006082a414009d048821c0f2068,20,0x241c5538910147c152454a0a20944031b26304c6118c0214c544451595c232e44b0884515bf⟩,
⟨6527,0xda86c8c0fe079038816c082037,5,0xa6515166200cbd9972⟩,
⟨6528,0x1b50d91eb23537a6ecd189282000f207003041520a004c024410e079034016c040018,37,0xd00192e08ac762104c1d72431ca3f109d31826360c6b14412b9c3ea4cbf8f2528f21698380108c211400345dd8a2b2b846550cab97e32fd065eccb911422b7e5d9481792c2⟩,
⟨6528,0x1b50d91eb23537a6ecd189282000f20700304152098048821c100079034016c040018,31,0x10e447404110df437e06fd05180cc81bd804d06c30b521b8404581180b4c4aac9539980001a2eec515976532a8655cbf197e8301e65eccb91953⟩,
⟨6529,0xcdd09282000e006082c0138098048822010e021,11,0x4634aa007ce1fba4120a16079d177656fcbb287cc⟩,
⟨3921,0x6d43647ac8d4de9b8494100079038018209104382000f206802d8164050018,42,0x6800c9704563b108260eb9218e51f884e98c131b06358a2095ce1f5265fc792947933021f343e619801f484b08817914210d6654c7a8800d15e42eec51595c22b7e5d94cb20ded1c12655ccbd9972⟩,
⟨6528,0x1babdbeeb1f4dc24a0e004001e40e006082f01600a80500240100079034016c0b2020,19,0x1ce44c28ae9147a2a547d48b68288251007bf8af2177628acae115bf2eca603cc37197b⟩,
⟨6529,0x1babdbeeb1c1fc0f204001e40d005902080dc060020,10,0x39c8ae914962a547d48f7f15e4603cc37197b⟩,
⟨6530,0x1a9b12504001c00c1054021c1000790340164092020,60,0x104810a4482040e0dec24e43719131330234f401b85880e222714cc00a2b32e25f24bf4180f30dc01e8a0313672b8456fcbb298af25f24c7c35a8ded0b4e0cd024119521ea265dc79e0e301d0a3a2465117e332f665c87440bbb0bc2654c4358e870376362064b0c99194e65900068631⟩,
⟨6530,0x494100064030415008704001e40d0049,75,0x316019f14a02bc645181048ecc1d52352c69e91311f523c10cbf84d409e63c94a5b033724e81f38a1607990ef46608c5792f925ec4d9c98f940632341ad435985a70668434424105e132a4654c435807a1efe2eec51595c22b7e5d946f697e3303c65eccb90f510376362064b0c99001a65dc79e0e301d0a3a207448e87194e3288cb206310944658005f80ac⟩,
⟨6531,0x6c8f591a9bcd1030416e0a9050024010e08003c81a00b6059024810406e020,24,0x12c503415b0a331a003c943a006b529a8271419a035c1bd412082f09952001a2bc86f686312f925f8ccbd9972⟩,
⟨6532,0x1babdbeeb1f4dc0fe079026012008003c81a00b605902080dc040018,5,0x5ac147a66047d4997b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨6533,0x1ac7ce889282000e006082c01520a0048021c1000790340164092020,37,0x7110588138c78b914e28825738cc214060b4c0cd024105e006ac37a8041800d177628acae115bf2eca18c46510e8532e26550cab8e872f925f8cc07986132f665c87440ca7⟩,
⟨6534,0xff07e83681b00be05e02e016e0b20548280132087,11,0x4ce0aed93842190431cc65989f313643e08689142⟩,
⟨6531,0x353624a08003801820a9050021c1000790340164092020,52,0x9040b102f00356330c28ccad90f2533021c444378c22184253504e2998532a6660c0418af2177628acae115bf2eca37b4704997132a8655cbe4980f30c265eccb90f510376362064b0c99001a65dc79e0e301d0a3a207448e87194e3288cb20631⟩,
⟨6533,0x19a208e030414209002d8080030005,6,0x1e08093022812082d39952⟩,
⟨6535,0x1b7ed91eb1c49423008003f81e40e006082f0100079034016c0b2020,26,0x75c96402c403b1079389a615d265fccc08a9515243ea47bf8af2177628acbb28e0932e065c4cbb986e32f665c8c9e1942⟩,
⟨6536,0xdbf6c8f58e24a08003c81c00c105f02f01600a904c821c100079034016c0b2020,17,0x15db267046bc99090bf218e661c8da111620644344ae10ded1c124508adf9765⟩,
⟨6537,0xdbf6c8f591a9bd3709282000ff079038017c0b0054826012008704001e40d005b018808003e018,36,0x2f043ae4ac30ec41a7a2ba4215914f0b383e882088f171e4e158c4e609cf0ce0276c27185ac15e456fccb819772fd061b8cbd997209041780caa19570dec2eec5159765⟩,
⟨3123,0x1a9b12504001c00c1054821c1000790340164092020,59,0x681f78c330fe2155420700340e40162038899890dec1b849fe85a606681208cc205e006ac6620ca99985183a307060d998301062bc85dd8a2b2eca65c4caa19572f925f8cbf4180f30dc65eccb90f510376362064b0c99001a65dc79e0e301d0a3a207448e87194e3288cb20631⟩,
⟨6531,0xda86c8f58e1a807f03c81700b0054821c100079034016c082037,14,0x75c915a1d883c5c574997f152a3ea47bf8af232e261b8cbd9972⟩,
⟨6531,0x1a9b12504001c00c105802a410e08003c81a00b2049,62,0xb36172528203bfc9228957205a28cc27891c91e2e34f4863914e2262660cc9f18c1315a635cc6c18d60f9c434ca1604820f2a1e502f00dea15e428acae1195432ae6184cbd99721ea206ec6c40c9619320034cbb8f3c1c603a147440e891d0e329c65119640c624508adf97650f981de86198bbb⟩,
⟨6534,0x1fe0fd06d036017c0bc05c02dc15c0ac0548280132087,5,0x151a2b64626ccc310f8⟩,
⟨443,0x24a080032018208704001e40d0049,66,0x995964124de64f477f93b912ae4f24b1695b209e621bc24107950f281f242f019861f5265fc5198f25297852e86110c2129a8660c3bd07cc186666087a881bb001a2bc85dd8a2b2b8456fcbb28ded0c623a246c40c9619323824651195432ae3a1ccbb8f3c1d0a38c0c30997b32e43a2065384a201586590cb000bf⟩,
⟨47,0x24a08003201820a804381e40d0049,64,0x27bc566897b17522188510098f9942281a089032d86b50d6634000178740330a01e883605e132a4654c55e15c22b7e5d946f686311d0e3a247048ca232ee5f24bf1879016883dec0d6899f2ff465ec0068f27180c65c079e0e851c603ea460716441f4430340dd8bbb32e43a2065384a201586590cb000bf⟩,
⟨1627,0x1fe0da06c02f81700b705802a4132087,10,0xaed9338235e4c8485f90c7236840c88689142⟩,
⟨2748,0x3591a9bcd207c023810007e83c41d00c1058028413009102d8080030005,6,0x4d808b0b4c340095392cf⟩,
⟨47,0x12504001900c104381e40d0049,57,0x177c22a85614a0685a61a000cd03a004821578178032d9440229e4538a6a0f17005e59107d10fa91e4e3dec6068c0e180c267c3c801bb2fc65f24cbd99541e7865c8cb819571c1238c07428e881d123a1c6510631194e37b4251196432c002fc0068bbb2b8456fcbb280ac⟩,
⟨191,0xd3609282f210007002a013208704001e40e4068,33,0x3c600d82620539072002281b0c37b06b50dc61e4882e906109040dc4c0717f72fbc61b4c35986901062bc85dd8a2b2b7e5d94ca9195332b4065c436800d⟩,
⟨443,0x494100064030415008704001e40d0058,44,0x1326169cb2207f7112c3df456b197b10403d587620b460ab0320053e0dce15a6297005f8159114a21b47bf800d15e456fccb9996e32ce3a207a4196418fe654ccad0c7d32ca65a852f0bbb14565d94056002f⟩,
⟨1186,0xda76b1f4d824a0bc84001e40e006082a413208804382000c2038,28,0x90c2e084e087200d861ad47f9189f0dec1ba0c6186e323a84378a6a151027682eec51595bf2eca659cca9995a32f661b8c07186d⟩,
⟨2748,0x494100064030410e08003c81a00b4058,46,0x68685411b4c340003c8d76192e4aac14e8141022641203df8be60bc229b02510c8032f661a4c34186e14f8020c0068af22b7e3a20bd40be40376654ccad0c7d32ca65a852d8f4814bc659063f802f14565d940560bbb⟩,
⟨3123,0x369dac7d3609282000e006082a413208704001e40d0058,15,0x128852e0af232ce3a20bd40be432a6656852d8f4814bc28acbb28bbb⟩,
⟨2748,0x494100064030413208704001e40d0058,36,0xac81db037405940e0a1bd86e706e330dc6130bf410de32f63c9c6400c331d2256fc7440f3c2f503d20cb20c7f32b431f4cb2996a14bc2eec5159765015800bc0dd8abc⟩,
⟨443,0x24a080032018208704001e40d0058,33,0x18c110b263607fe085a2390422895592c228582f985360abc17c8450847101bb32a6656863e8a5b32ca3d20cb50a5e177628acadf97650158659063f802f⟩,
⟨1309,0x3753a6c12504001c00d806082a013209104382000f206102d81580a8020,23,0x1c804c4051d057e045036195ce16d01ad4371906c20ba41845790bbb145656fcbb2995332b4065c436800d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨2748,0xdeb6eab69db2112507002f014008003801820bc058028010007902c80c0052020,15,0x227454987391f502da0a2094401efe2bc85dd8a2b2b8456fcbb2996f⟩,
⟨3123,0xd36050023c08002d810406e030010007c02c011,3,0x103821506f6⟩,
⟨3921,0xdd56d3b643a6c12505e02000f1070030415009904382000f2068030816c0b2020,42,0x93a033715781b8c97b1367330a30cc98f94060b101ad4c0597de2fc801fcbfb17f52fe85fe827580ea09041474041800d15e428acae1196f1bda188c5dd90d12b7e5d946ce0db510da6548ca9995a⟩,
⟨4204,0xce809282000e004c821c0c2021,8,0x90412d83c90bbb2b7e5d94ca91953⟩,
⟨6530,0x6c88494100064030415009904382000f2068,32,0x1ea24ed0640197b2ff403a8241051d20d86548ca980bf10da656863e8db51b3865946eb8f481d1065a800680ac177665bccb3996418fe00bc6f681bb⟩,
⟨6531,0x1b23d3609282000e006082a013208704001e40d0020,31,0xf184c4006c20ba41843e983170ab012087548a3432a40dc40e2819732a621b4cad0083001a28acadf97652fc65fe8573986e32f665c85790bbb⟩,
⟨6534,0xd91eb241c008003c81a00b4038,2,0x7448ae3⟩,
⟨6531,0xd91e9b0494100070030415009904382000f2068,17,0x48232a41e481b89953330621b4cad0083001a2eec51595bf2eca5fe8cbd9972⟩,
⟨6538,0xd91eb1c4941000790380182099048821c100079034016c0b2020,17,0x19872b9c30948341294252c4a74adf97651bda3cf0573986e32f665c85790bbb⟩,
⟨6528,0x1b23d64eb1f4dd9a212504001c00c1054026410e08003c81a00b2020,50,0x5460b461d9424e486693c92b6449d0acd09c5319e660097b198726ce4c7c35986b510d60cd00750482330a0918ca9000d145657086f6862321a256fcbb299712fc65fe8c078f3c15ce61b8cbd99721e4a3a44744998a330c2bc85dd97aa⟩,
⟨6528,0xd91eb2758fa6e12504001c00c1054026410e08003c81a00b2020,42,0x9b48b1f0d680da42910b14062e15604c38990132427142410ea9146822001b881c5032e21acca999803314020c0068a2b2b7e5d94caa19571bda5f8cbfd0ae730dc65eccb917aa1d1266185790bbb⟩,
⟨6530,0x494100064030415009904382000f2068,20,0x10d62200836077a33003a24cb28c7d330666085dd8a2b2b7e5d940560c7e32c831fc01781bb⟩,
⟨6530,0x24a08003201820a804382000f2068,66,0xc4a8fdf31b435c8a2092a70ed23ea4b22008b139428f44e60aea13bc01b01b48482130e26483bd09a6138a2a34546031706e22200cc30e8932d43ac8c37184c2ff45f8ccb281c5032e65ec63e886b0db46568ca985e00bc266087bf8083001a2bc851595c22b7e5d94cb20c7f32a8655c63f002f0c4606ec5dd80ac⟩,
⟨703,0x1baad63e9b049410006c03201820a904c824010e08003c816c040018,33,0x4db0e40603415f81140d865f8432d86f60b4e661460e86e315964378a6a13b41efe00345790bbb14565708adf9765015865bccb38e0909046548ca9995a⟩,
⟨2763,0x364424a080032018209904382000f2068,45,0x1981218e3c8c420989b1844535035a90f8138237a819a19852fc665ec15f848232a441b0ca9995a18fa3a44cb28dd72f503a20cb5000d1456659ccb20c7f005e37b43118bbb11c443447d21982037656fcbb280ac⟩,
⟨6539,0x6c8f58fa6c12504001c00c1054826410e08003c81a00b2020,47,0x5dfcb138aea23945dcc7ab10c7219a4320cc098c2319656c89d99942313c626c4380c22184253509b910f8138237a8276848232a4654ccad0af2177628acae10ded11c4450886890321f4856fcbb299712fc6603ccbd9972⟩,
⟨6539,0x494100064030413208704001e40d0020,29,0x1988183a30706f514d41e4a3a4479e19861d125ea8cb28c7d331656fcbb280ac32c831fc01781bb33042b9cc37197b32e42b2c5790bbb⟩,
⟨2763,0x24a080032018209904382000f2068,29,0x8410f3051f4ca9877432b431f4cb28e891d224ecc79294d41bd41f30cc58acb1f4840c85dd95bf2eca02b0cb20c7f005e06ec4711982⟩,
⟨6539,0xcdd092823810005d02dc1600a004e026012208804381840b6018,8,0xdc205e47ee85a6001a2eeccaa05e1⟩,
⟨6540,0xd91e9b849410007903801820a9050026012208704001e40d006102d80c4040018,25,0x769139427304ed89841ae43c947ef9479331626484d30bbb32ae654c2f097e3309865eccb9102f25844230adf9765⟩,
⟨6540,0x358fa9dd3709282000e006082a4140098048821c1000790340164090020,41,0x247192e3b60826176e218e51f884e8c6631824538c6c18d628825738cc0998c2114003451595c2228456fcbb2995a15d0654c2f086231efe5ea8744998615e42eeccb8997b32e465a8cb292c2⟩,
⟨6540,0x1ac7d4ee9b84941000700304152098048821c1000790340164090020,20,0x2f2169837092a725566630006995432ae17843118e89330c2bc85dd97e332f665c8cb51965⟩,
⟨6541,0x1b7ed91e9bb34624a08003fc1c00c105802a414009d04382000f20680308120040011,41,0x151a12224908869924b11d01b842230f0401aa032405189750e2213f82718c66315a4538c6b1441001a28acae1195722846568574195315e42eec7bf97c9301e6184cbd99722b9c56fcbb29406⟩,
⟨6541,0x1b7ed91e9bb34624a08003fc1c00c1054828013a08704001e40d006102d8120040011,32,0x31624ff892110d30dc21118b1680c9014628cc27f0f250e2221bca6a09c5331a00345790bbb1456655c47119532f92603ccbd99722b9c56fcbb29406⟩,
⟨6542,0x1ac9d3709281fe0e005f02c0152098048021c10007903901780b604801f00c4040018,29,0xd722b26453c3b48fa218cc3c944e50b1d13b6138c2d60bbb2b7e5d94cad19530bc23a2479e17aa309865eccb9196a09041780caa1957⟩,
⟨6532,0xd63ea774dc24a08003801820a904c021c1000790340164090020,45,0x8e80852241020707200e221620cc707050dec1b849fe8c1b331a57380928482330866300068a2b2b7e5d942f0195432ae3a24cc319711e785ea857419530bc2188c5790bbb1efe5fa0c07986e32f665c8cb51965⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨443,0x12504001900c104382000f2068,56,0x2c7250408a717732e2a65083e715e32bb628cc535907728583ff079286e1258440bca3c908a0dd01e243c607cc330865dc7048f3c32e4661874497aa32d4659463e8ae832b4654c2f08acb3304188c0dd8f7f15e42eec51595bf2eca02b0cb20c7f32a8655c63f002f⟩,
⟨2069,0x1bd7d91e9b016e0a803c81c80d004101e00dc060005,12,0xa603b100388ea90648065c40a880510da1fdc57917fa⟩,
⟨2763,0x36fdb23d646a6f4d824a08e04402000fd07883a01c00c1054828413208702800c0040011,28,0x22fe5de869e885504e0032c70d98bf0dc607f888b90de206443440080bbb2b845910ca9995a11c44508adf976529a81118051800d⟩,
⟨47,0x9282000c8060821c0f2068,53,0x62317ca1784565850c08d435c8a209593229e4538a6a0f17102a654ccad0c7d2fc65f58be496441e786594cbd8fa21f523c947180e851d103a247bd8c16181a3038603099f16881e405fe81bb32ce659063f802f1efe00345dd8a2b2b8456fcbb280ac⟩,
⟨86,0x6b1f4d8267080830415007903901c00d00610248104040005,26,0x58a898830f61c546dc0a4b14f429b8c340fa11f50015854316742cea22880e6835310da3dfc0418a2b1f5865bccb38ca7⟩,
⟨352,0x6eab591a9bcd109282380c806082e815009c04c824410e07903401840b4049,18,0xc48919720ec4120680016003061ad400695bf2eca02b0ad50c1e005e2eec653902e⟩,
⟨86,0x6c8b58e24a0640304150099048821c0f206802d0124062020,59,0x1d8020b0c85209641202230d0004e041e8b53189432566278c4d905c02c03dfc00815aa32d44344ca9895a32c001587488f48001a40b84d30992154a28ac55a0af22fc861a0c25186c1f5059d49da197b32de659cc370dce1eac264cadf9765184c30785dd8ca71d1002b07d6002f⟩,
⟨86,0x3645ac712503201820a804c824410e0790340124062020,33,0xdf9166601587a98fa11f5059d0b3a93b430ea65ecc34986e1b9c3d584c989901efe56fcbb28fac183c30980178bbb2f5065bc6538e88015865cccb71967⟩,
⟨352,0x1baad916b1c49410107003041320790340124060020,15,0x292c3938fa82ce859d4c3713b402cc2bc85dd8a2b2eca3a20cb79967⟩,
⟨443,0x6eaf64210106081e40e006802c0124070037,5,0xa2d30dc2a44cbd8fac⟩,
⟨86,0xd916b1c4940c806082a013208703c81a0092020,20,0xac05806c30a322768606cc35816603763a44cb3802f14565d945790ca71d102eec056000d⟩,
⟨86,0x6c8b58e24a064030415009904381e40d0049,46,0x62c021004e035c883c11a0279262503d9189e3136412082e06e30d6a1ba035f07af00ac40b86c3181b146461ac9da01660376654c4ad0e91194e3a20cb38010001a2bc851595aa183c309c0178bbb21a256fcbb280ac⟩,
⟨352,0x13385e410007903401600780380148090028008,2,0x29b0a72⟩,
⟨352,0x36459a213383801820bc058028013208704001e40d00610248104062029,22,0x6b903430ab404580b0181b30d637387ab09931320269857915bf032e0d4c0418ca7090403a40069952⟩,
⟨352,0x36459a213383801820bc058028013208704001e40d00610248104052020,9,0x73d30d6602cbfb97f6035a0580653800d⟩,
⟨588,0x6c882020e006082dc0f2068030016009204101b80c4052005,34,0x1260e2430366160c09987b037861acc340bd911343738b3a16751d083d5844981bb10f4264c44489921efe00405790fac183c30981a980831d0c38c4cb78e8c⟩,
⟨588,0x3644101070030416e07903401800b004902080dc052005,14,0x7620896062206b41260f7f1f58065c1a980831c6265cccb70e8c⟩,
⟨2210,0xd90e9b02020f206082a00f206802d810406e031,12,0x145859d0b3a8f1f147c22244c4099215e43eb0436996f⟩,
⟨2670,0x3755b4ed9084a42020f106081e406e029,5,0x89a2ce859d47bf8fac⟩,
⟨2740,0x674032011e06c03341600a004c824410e05b02080dc040016,7,0x103837b04460dc6465c82f102e⟩,
⟨352,0x1b22d6309282020e006082a013208703c81a0092020,56,0xe162ad068101a81e1829b8c4992f9263e162074206b530d66070c0997e6301665ec03f97f72ff05fd019582fa035a1c2845105371956326464b0ded049838c47430e8c02c02bc851595bf2eca3eb0ad50c1e184c2eec0cb835310da020c006995232a66568cb01964⟩,
⟨2740,0x8602f008003c81c80d006102480dc052005,5,0xea80392225c53c0ca7⟩,
⟨86,0x364424a064030415009904381e40d0049,44,0x1c482a301110f531f4259e07d40a541e1865cc5370c9932de65b8742024c1d0c3a3055a0ae730d665ecbfc97f72fea5fd0bfd01ad0ef40580436996032c801587bf800d15e42eec51595bf2eca02b07d6002f⟩,
⟨352,0x12504041c00c806082a01300790340184092005,10,0x2f0995302d0256856c1964194e08085790bbb⟩,
⟨86,0x1b2212503201820a804381e40d0049,18,0x31885e10498654c436995a32c06590744016000ac00345dd8a2b2b7e5d94056002f⟩,
⟨86,0x12503201820a804381e40d0049,32,0x1f5265fcb3c197714663cf05288caa32c86580436839115ce3c94c3717fa1d162a44cbd8a5f14a465c802b0083001a2bc85dd8a2b2eca02b07d6002f⟩,
⟨352,0x6c8b58fa6c10c85f82020e006082a00fe07d03c81a00c204101e00dc062005,15,0x35f86dc0194162a276c451098815e43eb0cb397a8032e21b45258a93⟩,
⟨352,0x1b2212504041c00c806082a00f20680308160090005,39,0x149803887f706480580c3d8fa1168a61b4c34986830dc29b85498bdb19002f646e896742cea224c5790a2b2eca3eb0cb799672f503d20cb20c7f032e3a44452886d177631f4cb2996a⟩,
⟨588,0xdd569b04ce10107003201820a803c81a00c204802080c0048020,18,0x40c07270fee1f50b3a0a6e276832005790a2b2b7e3eb0cb7996732c831fc452886d⟩,
⟨2740,0xdd5eb1c4ce10106081e40e006802080c0052005,9,0xeb31e4221fc0e28a9132f628ac7d61967⟩,
⟨352,0xd9109282020e006403041500790340184090005,33,0x52600e261a4c3407f706481f503bf0a6e04984ed06400ab41144375c0b00e91114a065c4368c7d32ca3d20bd4196a15e42eec51597651f58659ccb20c7f⟩,
⟨352,0x12503201820a804381e40d0061,25,0x1965114c077443599530bc216b87488f252ff4188c548997b14be65c80b00f7f001a2eec5159765015800bc63f0056⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨86,0x9281900c1054021c0f2068,26,0x75487d6038a065c79297fa10da2a44cbd8c7d32e465947180e881d120580cb20c7f00ac00345dd8a2b2eca02b07d6002f⟩,
⟨352,0x3e01c00c806082f816e0b00548280132087,10,0x99096a82e563fac87c190421cc43b48729032⟩,
⟨588,0x1b7cd646a6f34616007f03e01ee0f107002e01520a604b024410e0800308160092020,11,0x5a98c958270317e2da4853902f00200034cb39964⟩,
⟨588,0xd4d84041ee0f107003041700a9053026012c08703c81a00c204902080dc062018,38,0x328a2c09e416b02410356049859d0b3a8f7f0106003457905e132de659c2f0195432ae6588cb2996a14a41de84c9181b30d66128c36197632d065ecc370dce1eac329c7d61964⟩,
⟨588,0x1a9b12504041c00c1054826010e0790340184092031,50,0x6bf019418a4276c3b302101352066c4c20c8b1e180930cbb19683094606ccbd986d30d861acc370dce153e3d584c989900ef457087d60c1e184c4508adf99671e906590cb1196532d42948515976532a617840b40ad8194e2bc85dd800d⟩,
⟨1318,0x33759a308083041520980438184082021,7,0x412037087ae0dd01e246139954⟩,
⟨2004,0xd6389282020f107003040f20680308124060020,15,0x1c9c525816617b23744b3a167515e4329c5290a2b2eca2eeccb79967⟩,
⟨358,0x1baad6389281e00e004001e40d006102480c0040005,25,0x26e189e3158629096d0ecc0840c25181b30bc604c645986c30d661a078601660020329ccb38f4814a428acbb28bbb⟩,
⟨358,0x125032018208703c81a00c2049,34,0x39e986e301e65ec0b307d40a4c0930cab99620bc265940b4196432d42b601010a52194e00345790a2b1f58058002b0c27183c2eecad5002f2b7e5d940560f7f⟩,
⟨588,0x1b2213383801900be05c02c01520a004c021c1000790340180092041,43,0x5aa87e91510290865ec42b92bf213a4908c3718c431643738c82079f0f2216705f20be626be04fc08d862b0c4617bc2f090d30e12654c536195a32c065907430e881efe00345790a2b11c44508adf8e8c⟩,
⟨358,0x9281900c104381e40d0049,39,0x3ea4b3c197f14662944cb2196032ee656879e195315ce17845fb8f2530dc18c46f68a9132f6297ccb9024c02cc2bc851595c21f58058002b0c27183c2eecad5002f2b7e5d940560f7f⟩,
⟨588,0x1bd6dd4edec49420907e03c80f207603400c8048014,8,0xa563d4c5a28fa11efe2bc85dd997b⟩,
⟨1871,0x6c8b58fa6c10c85f810007f03c81c40c205602080f80780370190090040005,7,0x28e46fd8d7e03281d3c579180e⟩,
⟨1871,0xd9109281900c104381e40d0061,69,0x418126a0e684c8090416201d3c12a8b4e1f503c30b3c167404985ef4c3d997b30d461b4c34986830dc37382c9059c0b1e165c1be850e016c050431581130c46178438487bf32a629b0cad0c7d32ca3d20bd4196a0020020c0068af214563eb00b00056184e30785dd95aa005e56fcbb280ac1efe65bccb9996e32ce659063f8166⟩,
⟨47,0x6c8c4940c8060821c0f2068,37,0xa6b2cf065dc5198f3c330c5ea8cb28c7d32b4654c57385e11e4a61b83118a9132f6297ccb90af214563eb00b00056184e30785dd95aa005e56fcbb280ac1efe659063f8166⟩,
⟨47,0x4940c8060821c0f2068,7,0x1d3c744002f32c831fc0b300ac⟩,
⟨86,0x369db21d36092c41220509402a00f2072034012406e005,16,0xfc0082476209011d4623a40de01a506500d4c0cb8b2d10da65680418a37⟩,
⟨358,0x92c2f207903901a009203a01b80c4052005,14,0x3f002091d8824047518399037806940cb808330d061a4bfb986b⟩,
⟨1871,0x1b4ed6385802900e004001a00c2058024806c022005,3,0x11c279035c⟩,
⟨358,0x12585e40f207203801a009204001b80c4020005,8,0x1206119c0b301a508c45fdcbff186b⟩,
⟨2004,0x3645ac70bc838010007d03401840b40580280124040005,10,0x6bf0da118a41d903b30210303661acc25186c⟩,
⟨2604,0x19d012586601820bd0500264110087,9,0x6e30d78434035a91ab280c4ca09c71953⟩,
⟨2655,0x1baad916b1c49610007883801820a804c821c1000790340184092037,57,0x5411b4c343c6bf0c4800f201c469e8d0000ca084097492e71ae43f64a210a2c1c1662748170b9f03c65d3cb17886b10e206d024201660e9e658002b184a30365fdcc35186c30d661a4c341976145c65a0006865c278630a0cab996232ca65a865399671e904e387488a37⟩,
⟨1210,0x1bd7d916b1c4960e004001e40d006102c010006e018,19,0x1124bf604ba1d4e19d0347067c0d9c2a347620a7c1b9c2b4cc37184c0cb84f0c7a40a37⟩,
⟨2655,0x6c8b58e24b08003801820a804c821c1000790340184092037,8,0x14be4ed0cbd84ba1850329ccb38651⟩,
⟨2885,0x1ac7d37092c2f20a803901a00c205802480dc022005,14,0x705886b00ca06e4279035c30d05fdcc0d986b32ec65a0cbd986e⟩,
⟨2885,0x6c8b58e24b0bc84001c00c1054026410e0790340184092037,63,0x45c49930ecb1b5e57387f58c49189056fc69e821025de4ba46b90fd931962e108170df631ac078cba78e0b2c5e51084358871036805982420b4532c00158cbb1644276865a0c0d97f71f503a60cbd986a30d661a4c34186e1efe00349e18c2832ae6588cb2996a194e3d20cb79967271c3a4474a0a5f⟩,
⟨3462,0x369dac7d36092c2000c105d02a014009904381e40e406802c012406e031,29,0x17f900ac6074c0c981800ca35c87ec9442145840b8c4e8482173e65481a9974f1c16654c275886d32b4020c00693c31850659c9c709c5⟩,
⟨4050,0xda76c8b58e24b0bc04a00f206802d016009203a01b80c4052005,18,0x1ff0399002a094408b82091d8835f87598316037806940081967146e065c1a98083⟩,
⟨5241,0x369dac8d63ea6c25210007c03c41c00c105c02c014008103f01a00c205a02c0124010005,17,0x16fc210634f4b778c871ae43400032805f2c8860707d40e982ff05fe8cb79967⟩,
⟨5802,0x369db22d63ea6c49617808003c41c00c105c028010207903401840b404901b80c4052005,24,0x4a214ac08b82091d88276c5880d7e1d663f4818b01bc28f23dfc008196a194e659c51b8e94138a065c1a98083⟩,
⟨5802,0x369db22d63ea6c49617808003c41c00c105d028013208704081e40d006102480dc062029,37,0x17ed303a112402f86791a0006e89738d721fb240b834e04c811181a1033a06ce1c1636dc6d00e092d540d4c041800d0cb84f0c614195732c46594cb50ca71e9019449c709c5⟩,
⟨6530,0xce8092c2000c105d02c014009904381840a2049,15,0x51087ec8a2c205c12082790d7227866548ca9989d173e5d3c614138e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨6141,0x3645ac7d4de74049610007883041740a004c821c0fc07c03801a00b005002480c4050010,36,0x2e5636bc4d70c482b7e34f47c092e91fb251081080b070ba228b0c0d186f205c5ff4bfd848208c400349e1996a0ca22cb4ca919531bec382cc4e8b9f2e9e30a09c709c5⟩,
⟨6532,0x1b4ed916b1c49617807e83c41b20c105d02e014007902c015c092037,10,0x75c0ba315644fa853d0dca278630a0cb38a37⟩,
⟨6532,0xda76c8b58f9d0125882433017807e83c41820ba050026411008703c8184092037,21,0x131f0d6a46ac36510d20a82082008b8da61b5e35f8cc205d1001a329c328938e32a637d8ba78e0b⟩,
⟨3462,0xda76c8b58e10007883201820a804c821c0f2068030812406e031,62,0x902140d0d6a00a0049809c012e1024156843912362dfc8169035330862a0c6b94452f903ea074c181d3032607803284be06b85ff4cc1189d173e6538ba78e0b32a621b043596aa32c036184e105b3138a3dfc0068c2832c46594cb50ca71e9065bccb38651271c3a4474a0e9314be2d1401780ac⟩,
⟨5802,0xda76b1f3a024b10605202000c104c821c0d006102c0124060008,8,0x33044a7403281e32700382cb17800d⟩,
⟨6540,0x369db22d63882429008103c81a00c205a02b0124010005,8,0xa82082008b8da61ac235f80328ca7⟩,
⟨6541,0x6b2353610007f83c41d80e006082f01700b005001840a2049,5,0x16fc1a7a420c6438d72⟩,
⟨437,0xda76c8b58e24b0bc04001e20e0060828013208704081e40d006102480dc060029,75,0x1fe421682581c0c2778157140e18922a34537880508923ae0759876300ce0840050198d315a6358a22959d0d4219d034906910d9c66308690dca2e284fc0b308ba5002019709e18c2832ae6588cb28651271c28dc0da97f51f5065bc74a18012f7a5fd0be397ec2c885bbc680196032b45aa8bfb005f30385fe01a98083194e65a874c17fa036800347bf9967⟩,
⟨437,0x6d3b645ac712585e02000f1070030413208704081e40d006102480dc060029,23,0x2c9c0c5936926da17542f187cc036a5aa8be3981c2fec5fe00da035301060034cab996232ca65a86538651⟩,
⟨5802,0xda76c8b58fa9bce8092c29010007883801820b0054026410e0790340184092037,59,0x4fe0b360eff263e4cac0cb0e980a80150c8d58ab2042c3698869171c1d66343c6bf0daf1892312069e8d0025d24b9c7ec9909174451085c50a2c00f401e40388369042001940cd8f7f001a4f0ccb1196532d4329ccb38a3714be2d14cc1162f1bec382cc4e8b9f2e9e30a09c0138e⟩,
⟨437,0x6d3b645ac708003c41900c1054026410e0790340184092037,31,0x40b8cc201e31d306068c0c981e2d5462745cf93802e9e58bccb0086b10e221b40da8d861efe0034614196232ca65a8cb3938e14be2d1401780ac⟩,
⟨3462,0x19d0125887429010007f83c41820ba053028013208703c81c80cc06102480c405c029,19,0x2dfc82484822a341304488839a1d4a019cca91982165a654c6140ca7138a0d4c041800d⟩,
⟨3462,0x3645ac7125852025010007f83f41e20e006082e814009904381e40d006102480dc062029,38,0x9738fd9205c22306bf02081b940d0cb8a13f0331a5984b778d0032c065686c3082100be06f00d101a506a6020c00693c332c46594cb50ca71e902e94b220c2831ac51144e2938e⟩,
⟨3462,0xd916b1c49614809404001fe0fd07883801820a804c821c0f2068030812406e031,33,0xd972cc20820680034301fc0d70bfe8df633045d3c705996010d621b46c30ba5138416cc4e2800d18506588cb2996a194e19449c70e911d283a4c52f9644⟩,
⟨5802,0xd7a6b2358fa9b0fe05201fa0f106081a00c20580280124010005,6,0x6cb9661041034001a1805f⟩,
⟨437,0x3645ac708003c41900c1054026410e0790340184092037,49,0x2161afc343c6240d3d1a004ba49738fd900f40da4b550210288a37d85d1198227005d3c705962f32c021ac438886d03683618b22181e2ff43e887d4997b32d065d80da800d278630a0cb1196532d4329c9c70e941d26297c01780ac⟩,
⟨3462,0x6d3b64224b0bc05202500ff07e81e40d006102480dc052005,14,0x6820d4010400d0455902091d66017c0de01a106a6020c6538a37⟩,
⟨6141,0x1b4ed9085e00f205802b812408e037,5,0xeb31564313053d0a37⟩,
⟨6532,0x369daf4d63e74049617808003c01c00c1058026410e0790340184092037,27,0x4c7c8d586b521a406146d78d7d2ffa0da4c4e821000ca2e7ccc1000d1850329c9c7181e32f64ed0cb399532c5e382cba79380⟩,
⟨437,0x1b22d6384001900c1054026410e0790340184092037,36,0xc413c803d0463253a66106fb174f1c1621ac6c3181e2ff43e887d4997b1e4e4ed00da8b451d263a5052f800d015830a0017996232ca65a865399671e785ea07a40e91⟩,
⟨2655,0x19d0125840018209904381840a2049,7,0x1154cc104f20ca2654cb179380⟩,
⟨2885,0x1b22d63892c29007903401680b005002480d8052005,20,0x4ce5fbc0d101a51d485fe8626197b1afc65a010419760686019c108006500203d201a98083⟩,
⟨816,0x6c8b58f9d012584001e20c104c821c0f2068030812406c029,43,0x3f64977902e288a3ea02410e981d2813041980398138a65d80d281b432d061b0bfc997b30386074c0c181e168a297cca91380165a5d3c705962f32a63dfc9e18ca732de659c9c70a2b113e0d4c041800d⟩,
⟨3462,0x34819fd12588742500f1067830416e0b004381e4092029,9,0x124b2aca55748280821123606880d2800d⟩,
⟨5241,0x369dac8d63e7444cc24b08003c41c00c105c02dc1600a004381e40d00610288130092029,31,0x51e474a0ae130d65fdc6c318d616022c3434a068919c64f7869e8d40191a321c7bf865c278630a0cb11965194e227c1a98083001a6564cb0195a⟩,
⟨6530,0x1b4ed63899849614803c81a00b00500260124010005,10,0x6a00c4919c83acc34a00670420019432e1967⟩,
⟨6543,0xd3767444960f806082e81620990380124052005,2,0xe7929d⟩,
⟨5241,0x6d3b591ac7ce8899849614808003c41c00c105b826410e0790340184092029,19,0x51e4242198f27bc323427919821efe4f0ccab996232ca4e38748805f06a6020c0068ca7⟩,
⟨3462,0x35919d1133092c25010007883801820ba05b828010e0790270130092029,19,0x63586c30b01161a1a246718d3d1a8019709e18c2832c46594cac996032b427140da000d⟩,
⟨3462,0x1b22d63892c29010007883801820a804c821c0f2068030812406c029,40,0x1fb24b9c817069c111819d03670e09168a321c6c309c20b6627140da17fa32f665a0cbb14791a00017c32e13c31850655c6538651271c28ac1a98083001a2898cb1196532d46580cad0330⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨816,0xd916b1c49610007883801820a804c821c0f2068030812406c029,56,0x2e3a4be44f3132627da63604f295ce17465114b220fa81d703a6074a0ebc063a099c41089c20b662714cbb01a2034a06d0cb4186c2ff25fb8cbd981c303a6060c0f0d8621a228981980353032e3dfc0080083001a4f0c614196232ca65a865397a832de659c328938e⟩,
⟨2533,0x1b22d63e74049610006082dc1600a804c821c092009,30,0x84014292e521b8cc5697140d78635899086b5288446ac7f905d1145801e81b4800d32c46594cb5065132a64344c4e8b9f2e9e30a09c0138e⟩,
⟨3462,0xd916bd358fa9b0fe05201e20c103c81a00c205a0280124010005,16,0x1b9c3a4cc370c531f4465ec6bf1968041065d8b55034300ca0840cb50ca7⟩,
⟨5241,0x1bd6dd4ec8b3a013008e03d81820b705001c00c205802000c4050005,8,0x4843e84a0316440a1826b82311953⟩,
⟨5802,0xdeb6ea76459d0125883026011c08003d81820b7058026410e06102c012406c028,20,0x28521b8c4ff86bc28841ad4516105c205c078ca3c800d1d22654cc4e8b9f2e9e30a09c0138e⟩,
⟨816,0x6c8b58e24b08003c41c00c1054026410e0790340184092036,54,0x97c932127d45c385d198d62bb627e8a228fa81d303a506e70f562d5461b0c0017de30346070c0e9819303c36184f298cd32842e7c5cc0df621a2297c9c0174f1c1658bccb0083510d621c443683301efe00349e18c2832c46594cb50ca72f5065bccb3938e⟩,
⟨5802,0x6eaf69dac7133092c0f20680308124052005,17,0xd40190e3394cc10e931d28017c18e8353032e020c65399672ff46078c37197b⟩,
⟨437,0xd916b1c2000c806082a013208703c81a00c2049,28,0x8c627941a8006214be382c41a886b2d543c9c9da0330145606d47488083001a02b0614002f32c46594cb50ca732ce3cf0bd40f48⟩,
⟨368,0x3645ac7ce8092c15009803c81a0092005,3,0x17840b81953⟩,
⟨358,0x12585e40f207203801a009204001b80a4020005,4,0x3685fdc0b3186b⟩,
⟨816,0x6d3b645ac7125852015009804081e40d006102480e0030005,18,0x128998c041036986cd0d8a0b8a177c0081957194e0d4c435817032c46594cb50083⟩,
⟨308,0xda76c8b58e24b0bc05201900a804c01e40d0061028812406e005,16,0x32f65f5809a013e06601ea45388ca732ce6568435817032c46594cb50a37⟩,
⟨816,0x6df758e27e12585e01e408003c81a00c204c02480dc052005,10,0x6820a95039a2b586e70f7f194e28dccbd9968⟩,
⟨308,0xd916b1c49614806402a013007903801a00c2051024810006e005,29,0x5c51b1404fc10b07a91ac20cc00e897d632f665a0cbb013402cc35002790c8732ae5ea07a4005f06a621ac0b8196232ca65a80418ca7⟩,
⟨816,0x369dac8d63ea6c4961600a404001e20e006082c014009803c81a00c205002480dc052005,35,0x562cb7e12e91f501ed4c950d3d2ff41d8c5cc0c4903783a5034906911c1256fc75c0eb3008e0194cc1065c1850655ccb1196532de659c02f821000ce329c1a98083⟩,
⟨816,0x6c8b58e24b0a404001e20e006082c01500a004c021c0f20680308140092037,42,0x8248b7f1f52246c74a0b0d11181a3834208211b1406880d281d003a20e1cbfd17d632f665a0cbb03300cb84f0c614195732b26580cad01ba1e9008201a1835310d605c0cb1196532d4020c653800d⟩,
⟨298,0xce8e6e84960c804c01e40d005b01b80a4040005,5,0x12a0ce8171432e13c3⟩,
⟨2533,0x3645ac712582a013006803081680b00540280124052005,10,0xe880631b14655ccb1196532d43d201a98083⟩,
⟨298,0x3645ac70a404001e20c806082a010e0790340184092037,24,0x6601f300b9012a0b8a27941040343026802b06141957194e0d4c4358170036a00bccb1196532d4020c0068f35⟩,
⟨370,0x1a6ece8892c29209803c81c80d005802480dc052005,26,0x47405b7120204643f002090b163a8c56901a2034a0c900de032f30d85f54bfc981c303a6064c0c1957032e0d4c0418a37⟩,
⟨308,0x3645ac7125832015009803c81a00c2051024810006e005,10,0x9a0c8b02e421ac0b80f48194e6588cb2996a⟩,
⟨298,0xd916b1c2000c806082a010e0790340184092037,34,0xbfd01bc32f63acc7860f271d1c1a384f282080686019c0dd0134025405c8056065c1850329ccb38f3c2f503d201a9886b02e006d4017996232ca65a8041800d⟩,
⟨308,0x3645ac712582a013007903401840a204c024810006c005,34,0x1ff86a60d9436842990541002a094410401171b4c36686c506940d1233909f88d40191a321c008065c2786329c0cb83530106227c435817032c46594cb50a2b⟩,
⟨308,0x3645ac712585201c00a804c01e40d0061024810006c005,38,0x13097cb05983a90beb0c4932f63500cb40ce332ec045833a06940b8a36dccc1034300ce08405a2813400be004032e13c332ae329c7a403530106227c435817032c46594cb50a2b⟩,
⟨298,0x6c8b58e100064030415008703c81a00c2049,41,0x2cc04c219d02e28db71b1436982ac080804ce07440d101a530d85f54bfc97ca2fdc6070c0e98180268227c095035310d605c00da801001060034056065c278630a0017995732c46594cb50ca7⟩,
⟨370,0x34dc24b08003c81e20c1054826410e010,17,0x123a208e1208aa09328290e5d34a0a9442173e636087b0baa185053982421957⟩,
⟨437,0x1b22d6384001900c104c821c0f20680308144092037,34,0xa918482297852e896101602b9c56fc6728fa91d263a5025d197b276805c82420d40190a13c86438f7f015830a0017995732c46594cb50ca732ce5ea00950651⟩,
⟨816,0x33a024b08003c81e20c105802a4132087,7,0x43d85c693802e9e58bc9e18c28⟩,
⟨6144,0x358fa6e12585202000f207883041520a004c821c0f206802c0140092037,20,0x32d02a48cbb156200ca554cb220e0928842e845cf98d821ec0034a73035c02e40cc05d50c28⟩,
⟨6144,0x1b22d63892c29010007883801820a904c821c0f20680308140092037,40,0xd78096021c86ae055a0ad03b287632f7c5f0cc23183d1d483a8c6240c52189835f8703136926da1f30c0002080686019c07f035c02e40040cab996232ca65a8bd40f48014008400068ca7⟩,
⟨6532,0x1b22d63e740496100078038018209904381e40d0061028012406e028,22,0x233198406a037d8031174f1c16020c006996232ca65a86538f271d223cf0bd40f4830dc65ec9da1967⟩,
⟨6540,0x369dac7d3767442900ff07803201820a904c821c0f20680308140092008,27,0x580a6807cc2b9c1a843b195bf0ce81a4834886ce3304018802f8f7f001a19709e1802f32ae329c748984c32f64ed00561967⟩,
⟨6543,0x1bd7da76c874dd9d10fe04001fa0c1054826c13208703c81a00b00550248110080037,22,0xc608b8d23925340a4713de2cd85d489f80eff040a450c7598ecb1c3629bc10b0da6001a5398819186e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨437,0x1b22d6385202000c8060826410e0790340184092037,65,0x189523fa636834f122528844a6484714d009041a841f30e0a0ce81a3434886ce1c1235f8cc7943c090801e41a8198c32c06568cc216441f443ea47498e942ffa12e8c37182b32f63c9c9da180004200280041800d015819709e18c28005e655ccb1196532d4329ccb38f3c2f503d2047114e60254194474881b5⟩,
⟨4605,0x4960ff07e83a01820b00548280132087,4,0x31b0511487a14e6⟩,
⟨6144,0xda76c873a220908003f41e20e806d82f01700b0054826c11008703c81a009201b,14,0x77f93f00fc00824762019d327c3ae0c60115420024fb434d000d⟩,
⟨6532,0x674449610007403681820ba05802a4132087,7,0x63045c69001278630a0a731032⟩,
⟨437,0xd916b1c2000c8060826410e0790340184092037,37,0x10043182636cc6c0b9333086000b2203301d302ea8a8a1976145c4ed0cb4186c32f66070c0c981e036a28dc7bf80ac0cb84f0c614002f32c46594cb519672f505398819012a⟩,
⟨6540,0x1b22d6389984960db02a0130092047,7,0x35006240d031afc4fc470493c3⟩,
⟨6543,0x375626612581e40d006102b8130092047,10,0x6728e931d2835006e70c4818a6329cc37197b⟩,
⟨6540,0xd916b1c4cc24b0a404001e20e006082a413208703c81a00c2049,35,0x43d85c687cc0d421d8c33a06920d221b386bf198f33186130cbd996832ec0820cc10210068603f8006865c2786655c6538baa18500d7027901722f506588cb2996a⟩,
⟨5201,0xd916b1c2000f1064030413208703c81a00c2049,58,0x6e70f561d2a2850c0013262b9c51448d60a092d524d8c5c989e231b2640cc4f98a131966308c6198bf222e65d8789996830d865ecc0e1819303c66308a110d1144c1430198017217543dfc056065c278630a0017996232ca65a865397a832de659ca73103202543a4451581b5⟩,
⟨6144,0x69b849610006082a41320870308144092036,14,0x8760b8d29a04f789f88a260908323452f84f2278630a0cab8a2b⟩,
⟨6540,0xdebec8b5e9ac7cd106601700a004c822010e07903081680ac049,8,0x263e46ac35a90d2030a36bc6bf000d⟩,
⟨6544,0x3645ac7ce8099849610007803801820b0054826410e0790340184092047,34,0x1168ec41d665c7c9f5198f1898371c6e5198c287828b0879189d1bec2e349c0174f1c1658bcca9800d278630a0a7310321e4e3a4479e17a81e9065ec9da1967⟩,
⟨6545,0x358fa6ece8892c2000f807803801b60c806082dc16009904b02200e006802c0140092005,12,0x31b02c040b2848406a001885958e0901064f0c6141957⟩,
⟨6546,0x2000da06082dc1600a9050026410e040,3,0x2e7c87614e6⟩,
⟨6547,0x1ac7cdd092c1e00c105082640e006802c0140092005,6,0x310e0606b84da49b68484⟩,
⟨6544,0xd916b1c2000c806082c013208703c81a00c2049,28,0x332266488688a2633203dfc614103214560840c0f197b276802b0cb39993300006d409514511d22329ccab996232ca65a8017800d⟩,
⟨437,0x6c8b58e100064030413208703c81a00c2049,30,0x43784bc0f741208cbf1523297852e896109c533200280c00181e2f9265ec9da1451036a0034056002f32ae6588cb2996a194e659c471012a⟩,
⟨1212,0xce8092c2000d006082a410e010,7,0x4ae0847048232a45d3cb179953⟩,
⟨3251,0x358fa6e08003c41b60d006783341900c1054826010e0790340184092038,25,0x196832f632ccbeb102f05b20d4808c069a02de177c3de94150106003432e13c332a8655c653996729cc2ea8614002f⟩,
⟨5201,0x92c2000f207883a019e0cd06082c01520a0,2,0xac0143a⟩,
⟨6544,0x92c2000f2078836819e0cd06082c01520a0,7,0x5db8a86950b28a22e7c61414e6⟩,
⟨3251,0xd646b1c2000f207883201820a904c021c0f20680308144092037,45,0x15ce2b7e2ebc6820fa81d283e84a8a0a2e0c9865a0c36197b2fa85f5816c83520226114c3e619901966340069e996032b412f06a00c8509e4321c6b90083001a655c653996f32ce539851b8baa32c46594614002f⟩,
⟨6545,0xcdd092c1b609803901a00c20580280124070005,10,0x3182d906a404602ef87bd282a38240419954⟩,
⟨6547,0x33a024b04c01e40e40680308140092005,8,0xc605b81a905e11c16654c0418ca7⟩,
⟨6548,0x6eab58f9a40d405201e20b805802a413008703c81600a0049,12,0x1d70019c8ad03562a2865d8789196801060034cb38f35⟩,
⟨6549,0xd916b1f3a224b0a404602000f106082a414009804381a00c20580280124070008,36,0x25ce454c3c287b50d420b6433a06ce0b8a35f86240d3d3320082008b0d000686017c32e13c32f506580cad18c1173e66447a4195729cc2ea8cb1196532d430a0108000d⟩,
⟨6550,0x1a6e12586a02000f207883041520a004c021c092009,14,0xa8798db214217682ed835600e6020c006995432ae53985d50c28⟩,
⟨6549,0x1b22d63892c29010007883041520a004c021c0f20680308140092038,21,0x17d632f66654cca195433266658c608b9f33223d206539957001a53985d50c282f506588cb2996a⟩,
⟨6549,0xd916b1c49610007883041520a004c021c0f20680308140092037,47,0x5274b98978a31ac40dc81a85c20b8a5db8a2110041f5004fc8ad115b28743a503da9514145c3c48cb4186c2faa65ecc0e181d303c6654c608b9f2f5065bccb394e61e6a2ea86141991146e3d20653995732c46594cb5000d⟩,
⟨6550,0x1baad646b1f53614808003c81e20da06082a414209b04c021c0f20680308140092040,30,0x69e8c492b003acc680006700be0d589510b9331b26284c6218c2317e5450cbb199432d0020ccaa195732ce53985d5196232ca08400068ca7⟩,
⟨6551,0xd916b1c49614808003c41820a904c021c0f20680308140092037,30,0x1040d9706865c701ae0df60b84114c2e2813f2fac65ecccb13c318505ea0cc88a37194e655ccb1196532d46580cad19931e9000343e61995⟩,
⟨3251,0xd916b1c2000f1064030410e0790340184092037,52,0x11f0100000a87e0033a3acc6878a6f0a82082008b8da61b2e3728b8e035c1bec3a4c2e104530b8a65d8517013f32d061b0bea985332f66070c0e9819303c665c3e61995332232cc79a800d005e655ccb1196532d4329ccb397a81e9004a80da8a37⟩,
⟨6549,0x358f9ba12584001e00c1054826010e0790308144092037,21,0x108e0904114c2ed85e00bbe04fc3d48a2d30dc5f58cbd8f22191613c86b9000d32a8329ccb38a37⟩,
⟨6551,0x3755b22d63892c2000f007003041600a9050026010e0790340184092037,58,0xa901049257a465c7d08d001b42343c2a08da6312a365cc6d18d71b945c702ed05c20bb637d81ab007300f201c41b4868e008e5f50c25181b30d861acc34986e14e23a38cbb0f0c32d0020c32e195432de659ca731991146e329ccb0195a33266654cab996232ca65a87a4000d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨6552,0x1b22d6385e01e007903401840b405002480dc010005,4,0x1d1c29f00310ca7⟩,
⟨6553,0x3757b22d63892c2000f006082c01520a004c021c0f2068030812406e008,44,0x230a1a78c4a9225257a40bcc6d18d7211c3e883da869c0d42193016c86740d9c1714ccc01161a000d0c02f865c278630a0a731991146e329ccb0195a33266654cab996232ca65a87a4000d2fac6078c37197b⟩,
⟨6551,0x1b22d63892c2000f007003041600a9050026010e0790340184092037,46,0x8249520232e4af4680053f1b4c62546cb8fa231b4635cb8e0e931bec17682e104ba0bb617141ab007300f201c41b499992fac65ecccb808318506550a731991146e329ccb0195a33266654cab996232ca65a87a4000d⟩,
⟨6553,0x34dd9d112583041620a904c01c80d006102c0124070005,21,0x1011c0c0b6408984820d301a582ed95230f6a0d5843794bc29744b08041865c27866550cab88e2⟩,
⟨6554,0x3755ac707803800f207203401840a004901b806c010005,12,0x8e6128c0d986c30d629c474719761e1865a06539967⟩,
⟨6552,0x6c8b58e24b078038013007903401840a004901b8080010005,13,0x5c5333004fcc3717d632f6666832e195732c46594cb50f48⟩,
⟨3251,0x6c8b58e100064030410e0790340184092037,23,0x114c039835033301f30ccb9999332666546598a3701060034056002f32ae6588cb2996a194e3d2009501b5⟩,
⟨6544,0x3645ac7133092c2000f106082a410e07903401840a2049,47,0x55d87d095140c9865a06cb986c32f60118bea17d605b20d4830e011308a61f30cc80d001a7a37d8cb0069432b433909f884bc1a80323464284f2190e35c8041800d0cb84f0ccab8ca72f5065bccb38baa32c46594cb50c28⟩,
⟨6545,0x66e84960db04c01e40e40680308140092005,4,0xc3866442ef8ca7⟩,
⟨6549,0x12584001e40f106d030416e0b0054828010e036,15,0x283cc6b90312884473489b115b2a1e6304c668b98173e30a0a731142⟩,
⟨6551,0x369db22d63ea6c49614908003c41d00e006d030416e0a904c021c0f2061028012406c018,47,0x1d8074a149b2bb246007d416ef2eee279868011542c88343c70d85480a82082008b8da61b2e43586e5171c1bec17082e2800d32ae329ccb7996729cc45083e6199517546588cb2996a18505ea0c0f18192faa6074c24981b⟩,
⟨6550,0x1baad916b1c49610007883801820a904c021c0f2068030812406c008,31,0xb6430e0113332e5f54c0e951432ec6658cb413c3194e659ccb0195a0f986654cc89957144c664ccc80a2b1e9000345d5196232ca65a861417a8⟩,
⟨6550,0xd916b1c49610007883801820a904c021c0f2068030812406c008,31,0xb6430e05c51afc082008b198f0686017c108181e2fac65ecccb0ca70f986654cc89957144c664ccc80a2b1e9000345d5196232ca65a861417a8⟩,
⟨6544,0x6c8b58e24b08003c41c00c1054826010e0790340184092036,20,0x8a601cc1a81996332a6644513199333202ea8041800d1850655ccb1196532d45ea07a40a2b⟩,
⟨6550,0x6c8b58e24b08003c01820a904c021c0f20680308144092036,38,0x24105b508a617802890d610f4e085808b8d972e3809286fb17d60d2865ec5130ce427e23c8825e0d40191a322c64284f2190e35c8006865c27866550cab996232ca65a8bd40a2b⟩,
⟨6551,0x1b22d63e74449610006082a414009804381c40c2058028012406c018,25,0x5a0012600d015c02a5090416b43da83560b6a17802e285b70106003432e13c318506550cab97a8144c6588cb2996a⟩,
⟨6552,0xda76b1c10007903401840b405002480e0010005,5,0x181b30d601945708ca7⟩,
⟨6555,0xdd56c8b58e24b08003801820a9050026010e0790340184092036,29,0x2cc04c25f48be51848308c1a3833a0db733300d4830e0113332e3a38cbb0f0c32d00040041865c2786329ccb39993332c66407a4000d⟩,
⟨6551,0x3645ac7ce8892c2000f006082a414009804381a00c2058028012406c018,14,0x1ab0062332e16d42e28083001a6550cab97a8144c6588cb2996a⟩,
⟨6551,0x6c8b58e24b08003801820a9050026010e0790340184092036,37,0x6841afc278010407b5173e16602ce834305b2666416603520c38044cccb8210303c5f58cbd999b010619709e18c28194e5398cc99991332c66407a4195732c46594cb5000d⟩,
⟨6553,0x3645ac7ce8892c1e00c105082600d00580280124030005,22,0x2d0009300680ae027002a500c40d702ea84530bc017142db80830cb84f0ccaa195732c46594cb507cc⟩,
⟨298,0x3645ac7080032018208703c81a00c2049,28,0x1e1819ecc24197b00cc5f48beb02d906a4187008999990f98665ccc99996332032cc0da812a1e90659c041800d015819700178ca7⟩,
⟨437,0xd63092c290100078830415009904381c80d006102c0124070020,30,0xa210fd914584b9c8170012022c34081a1805f01406548ca9835310da020c006938e1720297cc4e8b8d27862ec8b17974f32b46580cb20c28⟩,
⟨3251,0x49614903c81c80d004901d00dc052005,17,0x9010fc008241cc0ea4034a0c900de032f2ff26070c0e98193030065c1a98083⟩,
⟨6544,0x358c24b08003c41820a804c821c0f20720340184092037,29,0x14421fb228b097387b00f7434080da805f1966329c596889f06a621b4041800d271c2e40c4e8b8d27862ec8b17974f32b46580cb20c28⟩,
⟨1485,0x1ac612584001e20c1054026410e0790340184092037,25,0x5cd11fe04581cc0343034a0c90c0d97f730d661a0568999014be329c596995a032e227c1a9886d32c06590041800d⟩,
⟨325,0xd6304001e20c806082a010e0790340184092037,27,0x208056901a2065e61b0bfb8aaa2fa85f4c0a281d20bc21efc2e68ca732a658bc596995a005e227c1a9886d32c06590041800d⟩,
⟨1485,0x34d824b0cc064031814906082dc1600a804c821c0f2049,25,0x118c20b840b88248911090424781cc04eb034a06d0bfc981d3030020c006995232a62c30596962f32b421b45c80c28⟩,
⟨6544,0x67404961c107883341600a004c821c0c2021,7,0x3f6497387b00f744f0cb17974f⟩,
⟨592,0x24b03c81cc0d005802480d8052005,11,0x5fdc0d2986b04a02b4476b0010032e227c1a98083⟩,
⟨437,0x358c24b08003c41820b7054026410e07903901a00c2049,27,0x664068101b500be1734c4a988831b4635cc4e8b99171a2e409e18ca72c5e5d3ccad089f06a621b4041800d176430a0cb01964⟩,
⟨325,0x6b182000f1064030415008703c81a00c2049,34,0xb8718d61b8637285cc97a61aec4ae064697d00294055ccc981d20bc206d41280a2a145605145d90c28194e654c705974f32b400bc0cb800d113e21b4cb01964⟩,
⟨437,0x1c80c805a02a013c092047,3,0x35d06248c48⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨592,0x33a024b080033c19a0c10500264122087,13,0xa2c288462747ec8b8d25ca4a7481713c3185058bcba7938e⟩,
⟨6550,0x1ac612584001820a804c821c0f20720340184092037,30,0x907ba04a034fc0da8208022c34081a180670420017c0500cb3194e382c596995232a6227c1a9886d010600345c80c2814be6568cb01964⟩,
⟨6551,0x3c00f207303801a00b0038,6,0xcbd986e1e3e2b447a60f45⟩,
⟨18,0x358c24b0a404001820a804c821c0f20720340184092020,27,0x34fc12801b50024082008b0d020686019c108005f0140329c705995232a6227c1a9886d010600345c80c2814be6568cb01964⟩,
⟨6555,0x1a6c12585242000f006082dc13208703c81c0092029,28,0x20b84634c4e904912222e645c6891e07304a7481701a51e285fe4cbd981d30306078041800d27865d3c5860b2d2c5e65685c80c28⟩,
⟨18,0xd63092c2000f006082a013208703c81a00c2049,29,0xd3f036a09403dd02081a0400481a180670420017cccd8a2a332c665c52f8b901d2230a06538e0b32b4227c1a9886d32c06590041800d⟩,
⟨18,0x358c100064030415008703c81a00c2049,31,0x21e00da023407305fdccbd89362fa65f40beb014a028807482f087bf002405140cb886d0106003465399532c5e382cba78b2d32b46580cb2002f⟩,
⟨324,0xce8092c2000f107483801b20c105802a4132087,8,0x2a140cc0c808b8d278658bcba78c28⟩,
⟨325,0xd63099849614808003c01c00c104c821c0f2068030812406e008,34,0x5838e931d2861cc5398d7a30dc663ccbd8f1404a0338c69f8d40036a0820681034300ce084002f800d1c162cb45c80c2814be6568cb01964332e3a4451b8ca7⟩,
⟨3866,0xd36092c292100064030415209904381e40c2049,56,0x248c50c4a1596a7262c4f107d4119710c420f874a125e211c3c905588f1430d865ecc0e181e1efe329c7058b0c165a630451b8a2a172465e078d0e91315a6284c6b189531fa6368a210a2c313a40c8a73014421e443d05c693c32c5e5d3c5c80c2810e42388cad00ac⟩,
⟨5336,0xdd5899849623011287f03d810007903c01b40d906602f01700b2054826411c08703c81a00c205a02a012408e037,27,0x9c88a190d21d9635fcb898c49189053606a00fa21f323a4c74a0a73002000348190c581e4e3cf0ccb8a37194e3a44c37197b⟩,
⟨5336,0x375626612588c044a1fc0f604001e40f006d03641980bc05c02c8152099047021c0f2068030816809a049023811006e014,5,0x53f1b4c5360cbd8ca7⟩,
⟨324,0x358c100064030413208703c81a00c2049,77,0x186914de15046d30ecd1b321b20a5813210d6a47247930df510c420f8a478f3b1e485360681119724bc4ba824104bc00f201c41a8014504203c68ccb8144312a6470c6d98da31ae5108a1e0a2c146e43c887a18c1313a56b851515bf171a297c5c80b921d2240c87bf8083001a02b09e18c28194e382cba7995232a62c30596962f32b4539843908e2002400bccb01964⟩,
⟨18,0x1b22080032018208703c81a00c2049,21,0x4bc1ae40404cc98ad130d85f500b7061c0bc205100090e0b32a66568cb019640254329c006802f⟩,
⟨298,0x674049610006d03401820b00500264122087,10,0xa210a2c1fb240b89c7189d171a4f0cb178c28⟩,
⟨325,0xdeb6d3b643af210286602f014807883041740a004c821c0f2054024810006e029,19,0x2e8c7d08eb82e3a3d4055910bc00b429e89908d891b3265bc655889f06a6020c006938e⟩,
⟨325,0x6bcb53424b0a404001e40f1070036818209904381e40d0060028812406e029,37,0x26e067e29bc1040da61b340514742186b302665ecbfb97f42ff406d027884cb090404a86b900101d186548ca98cab06a6020c0068b90313a2e345d913c32c5e6568cb00c28⟩,
⟨325,0x35e5ac612584001e40f1070036818209904381e40e4068030012406e029,32,0x9960e1c241197b04a03a1069f80601a0406d46c4820704100d0c0338210028a32cc7460e0b165a6548ca9995a19560d4c041800d17206580cb20c28⟩,
⟨3866,0xdeb6d3b643af210287f02f0148078833418207902a0124052005,11,0x3d407d0805a2cc236246cc996f1956227c1a98083⟩,
⟨3866,0x1af2d63092c3f814807903c41c00c103c81a00c004901b00a4022005,27,0x27ac62b8f55067e2b4856982081b4c366878d0e8430d66188cbd97f72fe85fe868101b401fc132c74619641956227c1a98083⟩,
⟨325,0x1af2d63092c2000f207883801b40c1054026410e07903901a00c0049,32,0xd6a122c82e0fd9205c120878d05cd312a6220ca118da31ae2e605cc8a2a028a62745c68bb2001a4f0cb17995232a66568655886d17206580cb20c28⟩,
⟨592,0xd63092c29010006d0304160099048821c0f20720340160092008,18,0x1280d3f1a0406d410382080686019c1080d7202540034705995a17206580cb20c28⟩,
⟨1485,0xd4d092c2900f2078038019007903901a00c005802480a4022005,19,0x35d8104006001f413cc7920e8432f65fd0bfd00de09963a30705995a32c0227c1a98083⟩,
⟨592,0x1ac60a404001e40f006d032018209904381e40e40680300160092029,15,0x94022a84820b9a02b0017995232a66568cb0196406a6020c0068651⟩,
⟨325,0x6bcb58c10007903681900c1054026410e07903901a00c0049,17,0x89103683c90bfc997b303a60781280145001a00bc74600ac195621b4cb01964⟩,
⟨325,0x1b2208003201820a804381e40d0049,21,0x14a046417840a2819710da00347430e3132a637b8705995a32c0659074417501d1400bc0560012⟩,
⟨592,0x1b4ed90ebcb4d9a3e11285e01b20c105802a413208803c8150092037,11,0x3ae0a3f0ab2235c29e8b8f93211b1236646558a37⟩,
⟨592,0x36fdb21d7969b049610007903681820a904c821c0f2049,35,0x4724992914323563b2c8690a6f2e3036986d4025030dc65ec87918c1313a3c9c7920a2a171a0cc05b90b90172440c89e18c2816182cb4b17995a1956539843908e2⟩,
⟨18,0xd9104001900c104381e40d0049,38,0x33385410d44010c12882df008c08206d30d9a06a4187008982320bc209400a28cab1bdc382cca9995a32c05d4079e19641c623a287430e881d1800480080083001a02b032e002f⟩,
⟨325,0xce8092c2000f106a83041600a80500264122087,35,0x2dfca8d13f2232a598cc4a947a31b4635cc6b12ee21aa413098094422b5c56fcca1193c235628b07f5812a171440b8b8f90bc26424e38c4e8b8d278658bcba78c28⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨592,0x6c8b58fa6c12584001e20c1054026410e07903401840a8037,39,0x3a605d18a7c2eec61accbd8ad42fee5fe806e84eb09040514b8e90bc264229e86cb8d7e1efe0034cb3995232a637506fb0e0b271c2e4044f886d313a2e345d913c32c5e5d3ccad0c28⟩,
⟨1485,0xd646a6f3a024b08003c41c00c10580280132096048821c0f206803081600aa038,43,0x463cb1e90481d304f1029198953110628429f820a27f01ad4c6d18d731ac340098f932b28844b9cca11909235628b00950b8a205c3dfccb3996432a64e38c4e8b8d278658bcba78c281b50369808b800d⟩,
⟨592,0x6c882000f1064030415009904381e40d0037,50,0x1068eb30a822a346b08ad214f80bf8640186b2f8e65ecbfb97f82fea5fe806e84eb00e01ee824105cd21a45c5008b8da61b50094000699672e9e6548ca98dd41c166568744196418fe02b05c8089f10da2ec8614002f18fa0048cb2996a⟩,
⟨3866,0x6b203f810007883541900c1054026410e07903401840b0048,34,0xb308e981a002b1006a0c8030d65f1ccbd97f72ff05fe806e84eb0f7412080a28f7f001a659ccb20c7f1c166548ca9995a1720227c4368bb2185000bc63e9965⟩,
⟨592,0x364410007883201820a804c821c0f2068,56,0x1a083ea06a00e981d2813ec56202fe190061ac01d17c732f65fdcbfc17fa01ba13ac03807ba090417346cb8f1a32842e608688a2a145609405d90f7f32de659cca919531ba83a20cb20c7f015837d8705974f32b42e40614002f032e003444f886d18fa0048cb2996a⟩,
⟨1485,0xd3604a0150099044821c0d0038,11,0x13ac241030f205c0da4ca9195332b4065c436800d⟩,
⟨3866,0x22511084001fa0d906a83041740a80500264110087,11,0x4c04ad7147a1fd6598cb929321271c5910c4e993e⟩,
⟨4842,0xdebec8b58fa6c12584001fe0fd06082c015009904381e40d0061,48,0x60a200403c891e141a151c863142b0d944f1035a931f23565ca4b9590d2022e5c506cb8f1a16f26284c5698d731ac6334c4e9445171a4f0cca98dd41bec382cba78b0c165a58bccad138e172030a00cb800d0b9a5fe844f886d⟩,
⟨222,0x1b2208003201820a804c821c0f2068,32,0x1bc11544e292ea1f443ea4bfd0e931d2865ec45c13b404a0227c4368f7f001a659cca98e0b32b431f4cb2996a005e19447488e8832c831fc00900ac⟩,
⟨592,0x1b4ed916bd358e1fc0d405e02000fd06c82f01700b0054821c0f206802d01600a8037,9,0xeb81db42b24b8e8a7a1b2e35f8cb38a37⟩,
⟨222,0xd9104001900c104c821c0f2068,56,0x2392450c9928ecb23562a348690ad22e2836986d402501f443a4c25d186e287865ec51613b41e3c43c8c60989d146e0cc05c68a2a10e42e4881908e201bc2e40748938e0ca24f0c61419672f5058bc6ea0e8832c831fc0560df61c165d3ccad0c7d00246594cb5002f⟩,
⟨402,0x364424b06402a01300790340184090005,40,0x1d663200106880830d865ec00e0099060a5f50beb09361b4c04e41a881d2032e06486c5086d1efe020ccb3974f1ba8382ccb20c7f16182cb4b1787bf022618702f0995332b431f4cb2996a⟩,
⟨4842,0x369db21d3608942f00f207883a01820ba05802a410e07903401600ae038,8,0x15923ae053d115a106c630447114e6⟩,
⟨4842,0x1b2208003c41900c104381e40d0054,59,0x5538a9093cd2ac449d85d7142825442e7cc9f98d8316a628c9750fa82e4a591074a0fa115881930a880c8030d865ecbea17d61b2e059c6bf13c318505ea0b17996f32ce37506fb0e0b2e9e18702f0995332b4539843908e203240378744196418fe02b0006802f18fa0048cb2996a⟩,
⟨5336,0x364424b11283c41c00c806082a413008702c0154090038,44,0x41a005c04a17d31d701fd01b488fc09042b7c8ad113623ac452c7891510190065ec0a188363182659cbd4195232b62c30596962f0f7e3a20cb20c7f02261784ca9995a001a539843908e218fa6594cb50f35⟩,
⟨4842,0xd9104001e20c8060821c0f2068,64,0x1dfe56583f0020d033a5e2875c17771f5050589e60e941f4249d8562064c2a203200a14186c32f60914bea17d12fac4a885cf81f5327e649cc6c18b5314653606d312ea278630a0bd4162f2e9e65bccb38dd41c1618702f0995332b4539843908e203240378744196418fe02b0006802f18fa0048cb2996a⟩,
⟨6543,0x1b22d7a6b1c4960f004c01680a8005,3,0x8f46cb8d7e⟩,
⟨6550,0x1baad3604001e00c806082a414008703c81a00c205802a8120040019,31,0x161435107660a4635c803c908e0a1c010c2ff97d430945f18c36186b15883a387910c8001581970cb20c7f2c5e382cba7995a005e044c006861c⟩,
⟨6550,0xd9104001900c1050021c0f2068,43,0x325c92f0d0014542b7c11401432fac65ecccb18c1173630a06ea0b0c165a58bc3df861c0bc2654ca73087211c4064874400ac1b4c663c97500de1bec5d3c705995a18fa6594cb5196418fe0048017800d⟩,
⟨18,0x6c882000c8060821c0f2068,27,0x17fc79117c632f65f4cbeb0adf25706658975061c0bc21efc06f0dd41c16654c744195a32c831f463f8012015800bccb2996a⟩,
⟨86,0x1b22d63e9b049610106082a00f20700340184092005,31,0x28ac646005600ca606cbfb997630d661a4c340fa832d03e84561833115ac59d0b3a88b806a6227c4368f7f01063eb07a4196f32ce329c705995a⟩,
⟨86,0xd916b1f4d824b080838018209904381e40d0049,38,0x7f4848232721d3c87b100832ec6128c0d93b432d061b0c3581bb14f828dc51515bf10e42e4881908e200ac6548705995317206568006865c18503eb09c719672f503a446538e88⟩,
⟨71,0x1b4ed63892c2f20e004001fc0fa07903901c00d00610248100052005,13,0xc8c1456011c0b3035301061d3cc0d986b309461b0653865c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨222,0x6d3b6439d012588544121980bf05201c00b8050026412808804382000fe07d03b01d00d006102c015c092037,21,0x7e01c2a01e45ac8eb31ab2066c03006f71898323037185792b7e43402ce8feb23560034c250db8⟩,
⟨222,0xda76c87591a9bce8092c42a2090bf05202020f10700304132094048821c0fe07d03b01d00d006102c015c092037,29,0xc4a1a7a08405548aa42e124ba4b860d72173856fc7ee106e31b43fa8c4e989f3136037800693c318503eb09c715a12c5e5d3c9c0102e⟩,
⟨222,0x1b22d63e74049610107883801820a804c821c0f206802d0150092038,54,0x7f58fea106a28ac06f13211b7e365c6bf196232ca65a8cb00056270037d8ba7986930f661a07a98f7f2f5065cccb7102e09041d3cc0d986b309461b032e195232a6011c7d08fa830dc65bccb3997632d02b585619674194e59d47488f481d103eb0614000d⟩,
⟨222,0xd916b1f3a024b08083c41c00c1054026410e0790340168092038,23,0x15046d08208022e03787a98fa130d261b85618ad61efe00347d617a832de65cccb71967194e3a20b3a9674⟩,
⟨4842,0xce80998496101078830416e09904a021c0c2021,5,0xfeb1fd41ec03dd1380⟩,
⟨6550,0xdeb6c8b58e26612583f81f80e004001e40d005a02b8124040005,9,0x7d4191836cc7d08fa832de659c6538e88⟩,
⟨6555,0x369db22d63e7404cc24b08083c41c00c105b826410e07903401680a8049,24,0x1fd63fa881704820e9e6130c0f199625d44c846cb8d7e001a19707d60ca71d1059d4b3a138032a4654c6fb174f⟩,
⟨533,0x37adba912583f81f80e004001e40d006102a8124072005,20,0x1c4437386ac8b3c30d26120c3b0541042a36846460fa11f50329c2aa0af115f228ac51b8208⟩,
⟨6555,0x1b4ed916b1f3a024b08083c41c00c105b826410e0790340168092039,27,0x3fa8817105c09041ad43a78185309808542a402083336003432e0fac32de659c6538e882cea59d0ca919530aa82be45158a37⟩,
⟨6556,0xdd5ec8b58e0fe07e02000f20680308168092005,8,0x1afc326c10a186e1f443ea4cbd8ca7⟩,
⟨222,0x6c8b58f9d012584041e20e006082a013208703c81a00b4049,16,0x106a666c44f8a3701bc6588cb2996a32ec65a0cce16742cea3a207d6000d⟩,
⟨222,0x3645ac712584041e20e006082a013208703c81a00b4049,27,0x11c7d08fa8066222e41a9889f10d60378cbb19683338020c0068c2832c46594cb50fac1e9065bccb38e91194e3a20b3a9674⟩,
⟨222,0x6c8b58e0f1064030415009904381e40d0049,36,0x15cc011c7a999761f423ea0cb4033115ac0d4c44f886b1c160378b3a16751efe020c0068c28005e6588cb2996a1f580048bd40f4832de3a44cb9996e32ce329c74400ac⟩,
⟨6555,0x6c8b5e9ac70bc03c01820b7050026411008704001e40d006102d0150092036,17,0x18cb313627ec7f58ecb264236c464d0d971afc3dfccb38ca71e3c5ea074890d1⟩,
⟨222,0x3645ac7064030415009904381e40d0049,55,0x62a0947989c0d6a34007d1198c030a08a010a0d9a333640b857c84821bec2b84ca9174f1c16654c41a886b2d541210515874f097461b8c26181e32f63c789da00de001a1970614195732c46594cb50fac0ca24e38cb397a81d22329c744196000ac004801780ac⟩,
⟨6555,0xce8092c3f419a0cc06402020f1070030417e0b004c8244110087,10,0x7f913c42b7e468c7f493c327005870ba7962f⟩,
⟨6550,0x6c8b58f9d012584041e20e006082a413208703c81a00b4049,47,0x35e4ccb02151456606cc0f0a3700ca6660279035c0f741208ccd8b9c32726360c518a2c21ec3ffcca913802c5e654c7a4196f194e40205d5196232ca65a861417a8271c40c8cbb151432d06670b3a16751d103eb00069967⟩,
⟨6557,0x4961be0c803f81f40f105f82e816c0b00500244110087,4,0x23324bb882515bf⟩,
⟨4515,0x92c44821d0ec06603200fe07d03e01e20e006403041600a90500264122087,16,0x2d524f1087c0ff2333a468c5ce106e278630a081918a331a450fcc6c138e⟩,
⟨287,0x1a6ece8892c3b01980b003f81f40f807003641900b8054828013208704001fc0fa06803081600ae049,17,0xd031a2835006ac811f191a167451315bf235642e899096a81b7037280069032⟩,
⟨287,0x1baad916b1f3a224b0bc83f81f80f807883801900c1054826410e08003401680b0049,54,0x2a08da10410045c6c4011f1bec5d348e0048223463ffcc6118bf27e450fc80219043272636087a90f609081d3c7a9984a30363e847d4186c30d661a4c37000d0cb84f0ccab8e8832de65cccb7100817546588cb2996a18505ea09c7103232ec5450cb41967⟩,
⟨287,0x6c8b58e0f1064030413208703c81a00b4049,35,0x514c50b09e2319662fc88b90d122843d585130dce14e2047cccb151432ec65a0cce0f7f001a3eb0cb38ca71d1002b0b3a967400242ea806f196232ca65a8614002f⟩,
⟨6550,0x6ea76f616107e03c8100079034016c0b001b,12,0x15e22b4c3450f5330d461d47d0997b3090611cc260f7f⟩,
⟨287,0x3645ac7078832018209904381e40d0049,36,0x20e643d824107cc09e435c833e068e332c1a8470506740d9c382408f8baa2ce819709e18c28005e655ccb1196532d43eb000917a832de65cccb71967194e3a2005600de⟩,
⟨6557,0xdebec8b5e9ac7d4de6882020fd0780304140099048822010e07903401840b4049,23,0x4a3cc5406b51a0062700c28228331836206d896781efe0034cb5138e194e2be45708fac1e3c5ea0748986e⟩,
⟨2939,0x3757b22d63ea6f3a024b08083c01820a904c821c0f20680308168092010,42,0x7f20d0016f635c8117114304203acc7658c53193435f8b28021433383e88cce84821bec6548233174f32a60034614196711c440c878f17a81d2260786e7186e32f6329c7d6048432ae6588cb2996a⟩,
⟨3226,0x7e83e01c00cd064030416e0a90500264122087,5,0x152921d8058094c929d⟩,
⟨3226,0x6c8b58e0fd064030413208703c81a00b4049,52,0x14023fc8a6806b42c5c120864d0d00030a08a06bf0db12cf03dfccaa10320908655c7ab0dce15f22b84c370a2616f61d3cc0f0f1e2f503a44c26065c001a0378cb00056097465ec9da011f32ce3eb00090651194e3a20614002f01586588cb2996a⟩,
⟨86,0x3645ac7064030413208703c81a00b4049,40,0x1b9205806bf1650042866707d10c9a144c2dec7bf996000ac037825d0651185012103a7981e1e3c5ea0748984c32f64ed008f9967194e3a207d600120cb802b0006802f32ae6588cb2996a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨86,0x1b22d63832018209904381e40d0049,44,0x20e62780a6810d11ae412083508a260d1c382834206740d9c382c704805609081d3c25d184c303c65ec78f13b4023e0378653800d0cb84f0c614002f32ae6588cb2996a1f58004832899672f503a4474400ac⟩,
⟨222,0xd646a6f4d824b10a85f828c10107883801aa0c105b026412208804381fc0fa07603081600ae048,29,0xd0704d8340062b107d16ac1ad437b86bc0dc615e4868059d23563fa851515bf002000347d6138e172030a0ca9995a2b4261286dc1321⟩,
⟨222,0x1b22d63ea6f4d824b10a85f828c1010788380182099048822010e07f03e81e40a8048,28,0x1a2834006ac92e71ae43f70c4e8feb01bc4c846df8db81b2e35f89e1996a1f582e40614162f1ba83a206fb174f1c166568ad0984a⟩,
⟨287,0xda76c8441220509401f40e806803081600aa03a01c00a4036005,15,0x241828c8398062e20307598305061e083403c85411b42045c0418197⟩,
⟨222,0x3645ac707883201820a804c821c0f2068,48,0x1ba13ac24100de023e17347a997f7302661ec7d08fa830d861acc34986830dc32005618ad6113e21b47bf800d0cb83eb0bd4196f32e665b8cb38c7f165a6548ca98dd41c16656863e805632ca65a80178e88015859d4b3a0012⟩,
⟨222,0x1b22d6383c41900c104c821c0f2068,49,0x7060d441d9806404ff2fbc1ee82410fa11f5061a47f48a32097429f051b9939145456fc80410f6172440c806f15a12ce859d40068fac002419449c717a832de659c5c80c2832a4654c6ea0e0b32b431f402b196532d400bc74400ac⟩,
⟨86,0xd916b1c1900c104c821c0f2068,25,0xa2a172412e8436997b11704ed006f0dd41c16656863e80561d223a20cb38f7f015830a0017996532d43eb00090651⟩,
⟨222,0x6b184960f106082c013208704001f40f20680308124052010,45,0xff20d6a28a8c4e86cf02cc3f7059c098d25ce24044830d020730017c0d281b430365fdcc29987530d661a4c340ad31ea04f0c5c80c282c5e5d3c5968f35194e227c1a98083001a40b8241195232a66568cb01964⟩,
⟨222,0x37adac612584041e20c104c821c0f20680308124052010,35,0x3fac7f51321145428ac6cc8166157037d47a208a832e865bccbc8fa101bc40b8241000d172030a0705974f32a4654ccad196032c83cd4ad08ad6113e329c7d61674⟩,
⟨2744,0xd4d092c0f206102480a4022005,7,0x5fd80f181b409961430cad1960⟩,
⟨222,0x1b22d63092c2020f1060826410e0790340184092029,29,0x9ae145428b05398f561fd42ae46e70ad103680734c3717fa205c03782410ab8113e00347d60b901850382cca9195332b46580cb20ca7⟩,
⟨2939,0xce8099849610107903c41820a90500264122087,7,0x3fa4c9c900821ec4e38ad09032⟩,
⟨3226,0xd36092c2020f807883801900c10548264122087,18,0x7ed16a817125cc8b918b7b16f23fa89e18b902c5e5d3ccad15a1206456fc5c90c28⟩,
⟨3923,0x1bd6dd4e7404960fe07e01840be05d,5,0x6a20e0c1b3c7d08fa8⟩,
⟨222,0x1b22078832018209904381e40d0061,34,0xc370a2e1ea61d9825804f214641ee82411286250e32685438a3714542e4843680de194e3dfc0560c28005e3eb063f995232a66568cb0196400ac59d4b3a0012⟩,
⟨6521,0x69b0496101078830413208703e81e40e406802c0124052010,23,0x1ad40bf8ff21fd427405150a2b02cc61a4c340ad31ea000346140fac165a3cd444f902e09046548ca9995a⟩,
⟨6557,0x37afb4ed9082000f205802480a4048008,3,0xc74c3717fa⟩,
⟨6521,0xd4d092c2020f2078838018209904381e40e40680300160092029,21,0x17f7036861ac2658ad332f23d407d0999d1d082b581a9889f032e020c0068fac32c059d0cb78e8c⟩,
⟨222,0xd9103c41900c104c821c0f2068,52,0x1aec018010404f10682350066e80fe303661acc340a711d084fc81ae0a873272120851515bf21ec32685c9086d32f232ac6f70e311d0c3a3006f15a12ce859d47bf800d01584f0c7d6001218fe2e406140e0b2e9e00bcca9195332b46580cb20056⟩,
⟨6521,0x3755a6c12583c018209904382000f20680308124052010,42,0x516189d17383f647ee155d1ae424781a481a51454606cbfb816630d661a45588f241efe4f0c9c70b901850382cba78b0c165a58bc1a98083001a665c44f8e91194e1154328902e09046548ca9995a⟩,
⟨2744,0xd4d092c2020f0060826410e0790340184092029,25,0xd741d8836fc40f8fa915722b4c6e701a22cf061b8bfd0ad632f665e4ccb8ab8113e00347d60e0b32b465807488ca7⟩,
⟨2146,0xd9069b01820bc05d02d814009904b0250110028,5,0x189f318646ac431138e⟩,
⟨6521,0x8003c81a00c205502480e003a005,4,0xa4608206538114⟩,
⟨2146,0x1b20d36092c182099048821c1000790340184092028,28,0x20dc6274c4d886223564c846cc997921a01b8c35e06b51bea20f8006938e1720654cb178e0b2e9e65688190a3714542e484368c28⟩,
⟨6558,0x364210107803040f20700340160092037,3,0x6ec7920a37⟩,
⟨2146,0x6a68496101078030413208703c81a00c2049,12,0x10c44a18ccf0a2a172421b455c0ca71d2230a07d61960⟩,
⟨2744,0x3755af2d36092c1e00e004001e40e40680300124052005,12,0x1c483b105660ad330d65fdc0da08911e483a30655889f⟩,
⟨2744,0x36fdaf2d36092c1e00e004001e40e40680300124052005,12,0x11223c9c0da199d2ff465ec55c0353032e020c7460cab⟩,
⟨86,0x6c881900c104c821c0f2068,27,0x66785150b72172421b455c0cab1e7837b87188e861d18218806f174f1c16656863f996032c8015800680ac185000bc7d60012⟩,
⟨222,0x1b22d63892c1fc0fc070032015009804001e40e00680308124080005,22,0x57300471ea065d87d08fa832d00cc456b0353113e21accb781701e90659c7bf808332c46594cb50ca7⟩,
⟨222,0xd91092c1fc0fc070032015009804001e40e00680308124080005,23,0x1a06bb0dce15a261b0c0d80462fa85f4cbe805e103a40d4c44f8e0b32a621b4cad196032c803780418ca7⟩,
⟨2146,0x1b22d63e7404960fe07e02601000790340184092005,9,0x186d2faa2ad40b7061c333817847059953⟩,
⟨2790,0xd916b1c4cc24b07f03f01e20e005c02c015209804382000f20680308168092038,35,0x4bb89f91073326e1eec3e618c1317e0d583ea199433306644646008327866550cab996232ca65a87a4197632d066700068fa81f4261b8cb79967303661ac5618ca7⟩,
⟨6548,0x337424b08c036c130079030812406e005,3,0x4fc2ef87bd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨2790,0x6c8b58e24b07f03f01e20e005c02c015209804382000f20680308168092038,26,0x2a08da10410045c6cb971c049437d8cca0a2b15cc3d40bea0fa130d861a4c370ac3001a655ccb1196532d4329ccb79967⟩,
⟨6548,0xd916b1c49617907f03f01c009804001e40d006102d0124072005,13,0xdca0b8435f8bea021530d861b8cb1196532d465bccb3861c⟩,
⟨6559,0xdeb6c8b58e24b0bc03f81f80e004001e40d006102d0124072005,6,0x64d8d7e1f500854cb79967⟩,
⟨2146,0x3645ac712583f81f80f107003041600a904c021c10007903401840b4049,43,0x4b9c6801073045027806cb848208a64358b8e074f0b846130c0f17d6333e66506fb0a260bb617802db85df146e187057c8ae632ec65a0cce065c27866550cab996232ca65a865394e632c06568431000d⟩,
⟨2146,0x1b22d63892c1fc0fc07883801820b0054826010e08003c81a00c2049,31,0x6304789107315ac1ed43e60d720d42187033e068e332c19d036705c51c122188cb9996f32dc5ea0cb3865c2786655ccb1196532d4329c79a94e6⟩,
⟨2790,0x19d012582601000790340184092005,19,0x1a06bd8dce15a261b0c0d80462faa5f50be997d002dc0d4830e05e11c16654c0418ca7⟩,
⟨222,0x1b22078832018208703c81a00c2049,17,0x86201bc5684b3a16751e6a02b0614196432c0656857300561f580048017800d⟩,
⟨2146,0xd91092c1e00a804c02000f20680308168092005,22,0xcbd986e32d02ae4cbb09e53330322c45c0f7f194e6590cb0195a113e0d4c435996232ca65a85730083⟩,
⟨2533,0x358e17907f03c010007a03c81c80c805e,10,0x70e8f221d4661ec7d4197b30d061b8cb79967⟩,
⟨1588,0x1bd6d6385e01fc08003c8190092019,8,0x1d6665d831a19681f5065eccb79967⟩,
⟨308,0x6c884960fe078038015009804001e40d00610248100032005,27,0x162c09a01a202366078bfd17d60c6837384f28ca71e906590cb0195a113e1a50349065c039236dc431086b32c46594cb50ae6⟩,
⟨308,0x364424b08083c01c00c806082a01300790340184092005,27,0x322c2f40f22332c2b58b3c013410c4227c093086b0cb830a0cb1196532d4329cbd4196f32e665b8cb3996432c065685730fac⟩,
⟨457,0x1b2212585e41fc0f0070026010007c03c81a00c205a0248100070005,56,0xa641a98549890b169c1f801370eb316a219b83af87060b40148c6d30d9a0b6e663c039807900e237d8108019b3330664464599761e4465a0c25181b302661ec7d4197b30d861acc34986830dc004032e13c332ae6588cb2996a194e3d20cb7996732c86580cad0ae6⟩,
⟨457,0xd91092c1fc0f0070026010007c03c81a00c205a0248100070005,13,0xfa91b6665a06bf197615722b840e48ca732c86580cad0ae6⟩,
⟨2146,0xd3767444960fd07803801900c10548280130096048821c06c018,26,0xb53904b2a8e4614907122028f81764a949429288641ccc7d98d83126278081793c329cc59102ef85b7144c53402ed9957⟩,
⟨6548,0xdd56c8b3a224b07e83c01c00c806082a413008704001a00c205a02c012406c018,35,0x617cc0e02c4054a01942d684820f6a0d584311999191665d87911968010630a02db85e032a843582ee8da8331e37d82ef995732c86580cad000d144c6588cb2996a⟩,
⟨2146,0x69bb3a224b07e83c01c00c806082a413009604380d8030010,6,0x431048208a61780caa1957⟩,
⟨457,0x36440fd064030410e07903401840b4049,43,0x1d7c27904bb10c41c182d0018530983ea4cbd999421ac17746d4198f1bec28982ef8a370c380724b3c0fa70cb84f0c614195732c46594cb50ca732c86580cad0ae61f5804d006f0056002400bc056000d⟩,
⟨6548,0x1b2212583f01e009804001e40d006102d0124070005,30,0x2a08da11ea0663c7d0807900e237d8c34986e333066445620c8b32ec3c88cb40ad632ae6588cb2996a194e3d20cb7996732c86580cad0ae6⟩,
⟨533,0x36440fe064030410e07903401840b4049,42,0x1ab02aa13c00850ca502152ec63dfc04193c332a8329ccb79967026802b02db90d60bba36a0cc78df60bbe655ccb2196032b418705130a373328072406f0ae600ac3eb0009002f001a6588cb2996a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<103 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x82010001f803e007a00f001d803a007200e001b8036006a00d00198032006200c0017002d005800ac01500290050009c01300250048008c01100210040007c00f001d0038006c00d00190030005c00b00150028004c0088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xfe01f803e807c00f601e803c807800ee01d803a807400e601c8038807000de01b8036806c00d601a803480681b0c019c033006500c8018c031006100c0017c02f005d3304017002d805a3330016402c005700aa0150029805200a20140027804e009a0130025804a00920120ccd0046008a01100218042 else 0x17c1d3c05e80bc017602e805c80b8016e02d805a80b4016602c805880b0015e02b805680ab015402a405400a7014c059805280a40146028805080a0013e027804e809c0136026804c8098012e025804a8094012602480488090011e0238046808c011602280448088010e02180428084010602080408080)) else (if page<4 then 0x1fe03f807e80fc01f603e807c80f801ee03d807a80f401e603c807880f001de03b807680ec01d603a807480e801ce039807280e401c6038807080e001be037406e00db01b4036406c00d701ac035406a00d301a4034406800cf019c033406600cb0194032406400c70668031806280c40186030806080c0 else (if page<5 then 0x27e04f809e813c027604e809c8138026e04d809a8133026404c4098012f025c04b4096012b025204a00938126333204940921985024604880908120023c047408e011b0234046408c0117022c045408a0113022437400888110021e0438086810c021604280848108020e04180828104020604080808100 else 0x14fc65e40c101810300122c0bf817e02fa05f00bd817a02f205e00bb8176023e05d40ba017302e205bc0b7016d02d805ac0b5016902d0059c0b2016302c405840af815e02ba05700ad815a02b205600ab815602aa05500a9815202a205400a7814e029a05300a5814a029205200a38146028605080a08140))) else (if page<9 then (if page<7 then 0x37e06f80de81bc037406e465981b8168a3f480db81b6036806cc0d901b1036006bc55a01ae035a06b00d581aa035206a00d381a6034a06900d19479034406840d0019f033c06740ce019b033406640cc0197032c06540ca019303221f500c8018f031c06340c6018b031406240c40187030c06140c20183 else (if page<8 then 0x3f607e80fc81f803ee07d8cca01f503e807cc0f901f103e007bc0f701ed03d807ac0f501e903d0079c0f301e503c8078c0f101e103c0077c0ef01dd03b8076c40a81da03b207600eb81d603aa07500e981d203a207400e781ce039a0730b550ab8039607280e401c7038c07140e201c30384070402381c0 else 0x331e08d01198232046208c0117822e045a08b0115822a045208a01138226044a08900b8022304440884110021f043c04d0573021d0438086c4ad021a0432086010b82160428084ccc99991042408440c90210041e0838106820c041608281048208040e0818102820404060808100820003fe07f80fe81fc)) else (if page<10 then 0x4ee09d813a827404e609c8138827004de09b8136826c04d609a8134826804ce0998132826404c60988130826004be097812e825c04b6096812c825804ae095812a825404a60948128824f049c0934125824a049209201238246048a091012182420482090011f823e047a08f011d0239047008dc11b0235 else (if page<11 then 0x56e0ad815a82b405660ac815882b0055e0ab815682ac05560aa815482a8054e0a9815282a405460a8814e82a105400a7c14f029c05360a6814c8298052e0a5814a829405260a481488290051e0a38146828c05160a281448288050e0a18142828405060a08140828004fe09f813e827c04f609e813c8278 else 0x5f40be417c02f705ec0bd417a02f305e40bc417802ef05dc0bb417602eb05d40ba417402e705cc0b9053902e305c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4016782ce059a0b3016582ca05920b1c16302c505880b0c16102c105800af815e82bc05760ae815c82b8)))) else (if page<18 then (if page<15 then (if page<13 then 0x6780cec19d033906700cd819a833306640cc4197832e065a0cb0195832a06520ca01938326064a0c90191832206420c8018f831e333a0c7418e031b06340c6418c0317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307060c0c14182030306040c0418002ff05fc0bf417e02fb else (if page<14 then 0x6f80dec1bd037906f00ddc1bb037506e80dcc1b9037106e00dbc1b7036d06d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a5034906900d1c1a3034506880d0c1a1034106800cfc19f033d else 0x7780eec1dd03b907700edc1db03b507680ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d)) else (if page<16 then 0x7f60fe81fc83f807ee0fd81fa83f407e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e8997e07a00f3c1e703cd07980f2c1e503c907900f1c1e303c507880f0c1e103c107800efc1df03bd else (if page<17 then 0x87610e821c8438086e10d821a8434086610c82188430085e10b8216842c085610a82148428084e10982128424084610882108420083e107820e841c0836106820c8418082e105820a8414082610482088410081e1038206840c081610282048408080e1018202840408061008200840007fe0ff81fe83fc else 0x8f411e423c047708ec11d423a047308e411c4238046f08dc11b4236046b08d411a4234046708cc1194232046308c41184230045f08bc117422e045b08b4116422c045708ac115422a045308a41144228044f089c1134431044c089611282248448088e11182228444088611082208440087e10f821e843c))) else (if page<21 then (if page<19 then 0x97012dc25b04b5096812cc25904b1096012bc25704ad159612b025584aa095212a025384a6094a129025184a10940127c24f049d0938126c24d04990930125c24b04950928124c24904910920123c247048d091830cc24504890910121c24304850908120c2410481090011fc23f047d08f812f00b9047b else (if page<20 then 0x9f213e027b84f609ea13d027984f209e213c027784ee170413b427604eb09d413a427404e709cc139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135426a04d309a4134426804cf099c133426604cb0994132426404c7098c131426204c30984130426004bf097c12f425d84b9 else 0xa7414e429c05360a6a14d02998532049814c4298052f0a5c14b4296052b0a5414a429405270a4a14907be85230a441484290051f0a3c147028d851a0a32146028b85160a2a145028985120a221440287850e0a1a1430285850a0a12142028385060a0a141028185020a02140027f84fe09fa13f027d84fa)) else (if page<23 then (if page<22 then 0xaf215e02bb85760aea15d02b985720ae215c02b7856e0ada15b02b5856a0ad215a02b385660aca15902b185620ac215802af855e0aba15702ad855a0ab215602ab85560aaa15502a985520aa215402a7854e0a9a15302a5854a0a9215202a385460a8a15102a185420a82150029f82d10a7c14f429e053b else 0x97416d42da05b30b6416c42d805af0b5c16b42d605ab0b540afccc705a90b5066242d385a60b4a16902d185a20b4216802cf859e0b3a16702cd859a0b3216602cb85960b2a16502c985920b2216402c7858e0b1a16302c5858a0b1216202c385860b0a16102c185820b0216002bf857e0afa15f02bd857a) else (if page<24 then 0xbea17d02f985f20be217c02f785ee0bda17b02f585ea0bd217a02f385e60bca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce0b98172c2e505c90b90171c2e305c50b88170ccc585c20b8217002df85be0b7a16f02dd85ba0b7216e02db85b6 else 0xc6818cc31906310c6018bc11d862e0c5a18b0315862a0c5218a031386260c4a189031186220c42188030f861e0c3a187030d861a0c32186030b86160c2a185030986120c221840307860e0c1a1830305860a0c12182030386060c0a181030186020c0218002ff85fe0bfa17f02fd85fa0bf217e02fb85f6))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then 0xcea19d033986720ce219c0337866e0cda19b0335866a0cd219a033386660cca199033186620cc2198032f865e0cba197032d06590cb0195c32b06550ca8194c32906510ca0193c327064d0c98192c32506490c90191c32306450c88190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b0635 else (if page<27 then 0xd681acc35906b10d601abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d206658347868e0d1a1a30345868a0d121a2034386860d0a1a1034186820d021a0033f867e0cfa19f033d867a0cf219e033b8676 else 0xde61bc837886f00dde1bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc0db61b6436c06d70dac1b5436a06d30da41b4436806cf0d9c1b3436606cb0d941b2436406c714b21b1836286c40d861b0836086c00d7e1af835e87000d781aec35d06b90d701adc35b06b5)) else (if page<29 then 0xe621cc0397872e0e5a1cb0395872a0e521ca039387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a0e321c6038b87160e2a1c50cc087130e242a3c38887100e1e1c38386870c0e162af038507090e101c1c38307050e081c0c38107010dfe1bf837e86fc0df61be837c86f80dee1bd837a86f4 else (if page<30 then 0x331066287a8876d0ed81dac3b5051d0ed21da03b387660eca1d903b187620ec21d803af875e0eba1d703ad8b690eb41d643ac07570eac1d543aa07530ea41d443a8074e0e9a1d303a5874a0e921d203a387460e8a1d103a187420e821d0039f873e0e7a1cf039d873a0e721ce039b87360e6a1cd03998732 else 0xf541ea43d407a70f4c1e943d207a30f441e843d0079f0f3c1e743ce079b0f341e643cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c6078b0f141e243c405260f0e1e183c287840f061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db8cc01987))) else (if page<34 then (if page<32 then 0xfd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa61f483e887d00f9e1f383e687cc0f961f283e487c80f8e1f183e287c40f861f083e087c00f7e1ef83de87bc0f761ee83dc87b80f6e1ed83da87b40f661ec83d887b020d8664097507af0f5c1eb43d607ab else (if page<33 then 0x105220a04138826104a209041188221042208040f881e103a207040d881a1032206040b88161028204c40908111020203c407080d1018202c40508091010201c40308051008200c401080110001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f507e9 else 0x10d221a0433886610ca2190862086310c2218042f885e10ba217042d885a10b2216042b885610aa2150429885210a22140427884e109a2130425884a109221204238846108a211042188421082210041f883e107a20f041d883a107220e041b8836106a20d04198832106220c0417882e105a20b0415882a)) else (if page<36 then (if page<35 then 0x115222a045388a6114a229045188a11140227c44f089d1138226c537089a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a221044188821102220043f887e10fa21f043d887a10f221e043b887610ea21d0439887210e221c0437886e10da21b0435886a else 0x11d223a047388e611ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca1192232046388c6118a231046188c21182230045f88be117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa) else (if page<37 then 0x125224a04938926124a249049189221242248048f891e123a247048d891a1232246048b8916122a2450489891212222440487890e121a2430485890a121224204838906120a241048189021202240047f88fe11fa23f047d88fa11f223e047b88f611ea23d047988f211e223c047788ee11da23b047588ea else 0x12d425a44b4096712cc25944b2096312c425844b0095f12bc25744ae095b12b225604ab895612aa25504a9895212a225404a7894e129a25304a5894a129225204a38946128a25104a189421282250049f893e127a24f049d893a127224e049b8936126a24d04998932126224c0497892e125a24b0495892a)))) else (if page<44 then (if page<41 then (if page<39 then 0x135226a04d389a6134a26904d189a2134226804cf899e133a26704cd899a133226604cb8996132a26504c98992132226404c7898e131a26304c5898a131226204c38986130a26104c1898213022600451097f12fc25f44be097b12f425e44bc097712ec25d44ba097312e425c44b8096f12dc25b44b6096b else (if page<40 then 0x13d427a4c0009e813ce27984f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27504e989d213a227404e789ce139a27304e589ca139227204e389c6138a27104e189c2138227004df89be137a26f04dd89ba137226e04db89b6136a26d04d989b2136226c04d789ae135a26b04d589aa else 0x145228a05138a26144a28905118a221442288050f8a1e143a287050d8a1a1432286050b8a16142a28505098a12142228405078a0e141a28305058a0a141228205038a06332a28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc27b44f609eb)) else (if page<42 then 0x14d229a05338a6632fe29945320a6314c429845300a5e14ba297052d8a5a14b0295c52b0a5514a8294c5290a5114a0293c1640a4e149a29305258a4a149229205238a46148a29105218a421482290051f8a3e147a28f051d8a3a147228e051b8a36146a28d05198a32146228c05178a2e145a06ec5158a2a else (if page<43 then 0x15542aa45540aa7154c2a945520aa315442a845500a9f153c2a7454e0a9b15342a6454c0a97152c2a5454a0a9315242a445480a8e151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f8a7d14f829ec53d0a7914f029dc53b0a7514e809405398a7114e0667853797fd14da29b05358a6a else 0x15d22ba057384a215ca66185720ae315c42b845700adf15bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b44cbe8ad0332e2b3c5670acd15982b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abb15742ae455b8ab6156a2acc5590ab113aa53605580aaf155c2ab45560aab))) else (if page<47 then (if page<45 then 0x16502c9c5930b2516482c8c5910b2116402c7c58f0b1d16382c6c58d0b1916302c5c58b0b1516282c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac2e68aea else (if page<46 then 0x16d42da05b38b6616ca2d905b18b6216c22d805af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e169a2d305a58b4a16922d205a38b4616882d0c5a10b4116802cfc59f0b3d16782cec59d0b3916702cdc59b0b3516682ccc5990b3116602cbc5970b2d16582cac5950b29 else 0x17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b8417062e045c00b7f16fc2df45be0b7a16f22de05bb999216ec2dd45ba0b7316e42dc45b80b6f16dc2db45b60b6b)) else (if page<49 then (if page<48 then 0x17d62fa85f48be817ce2f985f28be417c62f885f08be017be2f785ee8bdc17b62f685ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac else 0x185430a46140c27184c30946120c23184430846100c1f0db4307860e8c1c1836306860c8c18182e305860a8c14182630486088c10181e30386068c0c181630286048c08180e30186028c04180630086008c0017fe2ff85fe8bfc17f62fe85fc8bf817ee2fd85fa8bf417e62fc85f88bf017de2fb85f68bec) else (if page<50 then 0x18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c5218a231406278c4e189a31306258c4a189231200da8c4732f831186228c44188631086208c40187e30f861e8c3c187630e861c8c38186e30d861a8c34186430c46180c2f185c30b46160c2b else 0x1950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64c8c983318325864a8c94192632486488c90191e3238646998d14be32306458c8a191232206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a)))))) else (if page<77 then (if page<64 then (if page<57 then (if page<54 then (if page<52 then 0x19cc33946720ce319c433846700cdf19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346660ccb199433246640cc7198c33146620cc3198433046600cbf197c32f465e0cbb197432e465c0cb7196c32d465a0cb2196232c06578cae01bc051010a81c9195832ac6550ca9 else (if page<53 then 0x1a4e34986928d241a4634886908d201a3e347868e8d1c1a36346868c8d181a2e345868a8d141a2634486888d101a1e34386868d0c1a1634286848d081a0e34186828d041a0634086808d0019fe33f867e8cfc19f633e867c8cf819ee33d867a8cf319e433c46780cef19dc33b46760ceb19d433a46740ce7 else 0x1ace35986b28d641ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c1a5634a86948d28)) else (if page<55 then 0x1b4e36986d28da41b4636886d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36146c20d831b0436046c00d7f1afc35f46be0d7b1af435e46bc0d771aec35d46ba05371ae635c86b88d701ade35b86b68d6c1ad635a86b48d68 else (if page<56 then 0x1bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd11b9e37386e68dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc01b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da8 else 0x1c4a38907118e221c42388070f8e1e1c3a38704f28e1b1c34386470c0e171c2c385470a0e131c243d4c7088e101c1e38387068e0c1c1638287048e081c0e38187028e041c0638087008e001bfe37f86fe8dfc1bf637e86fc8df81bee37d86fa8df41be637c86f88df01bde37b86f68dec1bd637a87d20de9))) else (if page<60 then (if page<58 then 0x1cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394c7290e511ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e351c6838cc7190e311c6038bc7170e2d1c5838ac7150e291c50389c6568e26 else (if page<59 then 0x1d483a8c7510ea11d403a7c74f0e9d1d383a6c74d0e991d303a5c74b0e951d283a4c7490e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e811d0039fc73f0e7d1cf839ec73d0e791cf039dc73b0e751ce839cc7390e711ce039bc7370e6d1cd839ac7350e691cd0399c7330e65 else 0x1dc03b7c76f0edd1db800bc00900561db6660c05f8ed91db03b5c76b0ed51da83b4c7690ed11da03b3c7670ecd1d983b2c7650ec91d903b1c7630ec51d883b0c7610ec11d803afc75f0ebd1d783aec75d0eb91d703adc75b0eb51d683acc7590eb11d603abc7570ead1d583aac7550ea91d503a9c7530ea5)) else (if page<62 then (if page<61 then 0x1e423c8078f8f1e1e3a3c7078d8f191e303c5c78b0f151e283c4c7890f111e203c3c7870f0d1e183c2c7850f091e103c1c7830f051e083c0c7810f011e003bfc77f0efd1df83bec77d0ef91df03bdc77b0ef51de83bcc7790ef11de03bbc7770eed1dd83bac7750ee91dd03b9c7730ee51dc83b8c7710ee1 else 0x1ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea43d407a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f421e823d0079f8f3e1e7a3cf079d8f3a1e723ce079b8f361e6a3cd07998f321e623cc07978f2e1e5a3cb07958f2a1e523ca07938f261e4a3c907918f22) else (if page<63 then 0x1f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f881f0e3e187c28f841f063e087c08f801efe3df80560f7c1ef63de87bc8f781eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6c1ed63da87b48f681ece3d987b28f64 else 0x1fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5cccd8fd61faa3f507e98fd11fa03f3c7e70fcd1f983f2c7e50fc91f903f1c7e30fc51f883f0c7e10fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb11f603ebc7d70fad1f583eac7d50fa91f503e9c7d30fa5)))) else (if page<70 then (if page<67 then (if page<65 then 0x20444084810101f203c407480e101b2034406480c1017202c405480a101320244044808100f201c4034806100b201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0a2c1fee3fd87fa8f1a1fe83fcc7f90ff11fe03fbc7f70fed1fd83fac7f50fe91fd03f9c7f30fe5 else (if page<66 then 0x20c2418082f905e20ba417082d905a20b2416082b905620aa4150829905220a24140827904e209a4130825904a209241208239046208a41108219042192e4104820103f207c40f481e103b207440e481c1037206c40d481a1033206440c4818102f205c40b4816102b205440a48141027204c40948121023 else 0x213a427084d909a2132426084b9096212a4250849909221224240847908e211a4230845908a211242201729087210c421484210822102420083f907e20fa41f083d907a20f241e083b907620ea41d0839907220e241c0837906e20da41ac835106920d03268833906620ca04a8832106316f641888d18145)) else (if page<68 then 0x21ba437086d90da3082436486c10d721ac435486a10d321a4434486810cf219c433486610cb2194432486410c7218c431486190c22182430085f90be217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae215a42b085590aa215242a085390a6214a429085190a22142428084f909e else (if page<69 then 0x22300cc0cc21117222c445488a11130cb644488889110221e4438886910c221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de47f487710ed21d843ac87510e921d0439c87310e521c8058087190e221c2438086f90de else 0x22ae45588aa8eda22a8454c8a9115122a0453c8a7114d2298452c8a511492290451c8a311452288450c8a11141228044fc89f113d227844ec89d1139227044dc89b1135226844cc8991131226044bc897112d225844ac89511292250449c89311252248448c89111212240447c88f111d2238446c88d1119))) else (if page<73 then (if page<71 then 0x232e46588ca9194232646488c89190231e46388c6918c231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac9158 else (if page<72 then 0x23ae47588ea91d423a647488e891d0239e47388e691cc239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c80b291b1236046bc8d711ad235846ac8d511a92350469c8d311a5234846888d091a0233e46788ce919c233646688cc9198 else 0x2430485c90b12152428484c90912112420483c907120d2418482c90512092410481c90312052408480c9011201240047fc8ff11fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e023be47788ee91dc23b647688ec91d8)) else (if page<75 then (if page<74 then 0x24b0495c92b125524a8494c929125124a0493c927124d2498492c92512492490491c92312452488490c9211241248048fc91f123d247848ec91d1239247048dc91b1235246848cc9191231246048bc917122d245848ac91512292450489c91312252448488c91112212440487c90f121d2438486c90d1219 else 0x25304a5c94b129525284a4c949129125204a3c947128d25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b127524e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c931126124c0497c92f125d24b8496c92d1259) else (if page<76 then 0x25b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b525684acc95912b125604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d1299 else 0x26324c6098b9316262a4c50989931226224c40987930e261a4c30985930a26124c209839306260a4c10981930226024c0097f92fe25fa4bf097d92fa25f24be097b92f625ea4bd097992f225e24bc097792ee25da4bb097592e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d9))))) else (if page<90 then (if page<83 then (if page<80 then (if page<78 then 0x26b24d609ab935626aa4d509a9935226a24d409a7934e269a4d309a5934a26924d209a39346268a4d109a1934226824d0099f933e267a4cf099d933a26724ce099b9336266a4cd0999933226624cc0997932e265a4cb0995932a26524ca09939326264a4c90991932226424c8098f931e263a4c7098d931a else (if page<79 then 0x27324e609cb9396272a4e509c9939227224e409c7938e271a4e309c5938a27124e209c39386270a4e109c1938227024e009bf937e26fa4df09bd937a26f24de09bb937626ea4dd09b9937226e24dc09b7936e26da4db09b5936a26d24da09b3936626ca4d909b1936226c24d809af935e26ba4d709ad935a else 0x27b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c9066e4f209e393c6278a4f109e193c227824f009df93be277a4ef09dd93ba27724ee09db93b6276a4ed09d993b227624ec09d793ae275a4eb09d593aa27524ea09d393a6274a4e909d193a227424e809cf939e273a4e709cd939a)) else (if page<81 then 0x2830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d9 else (if page<82 then 0x28ae5158a2a945428a65148a28144f289c5134a26144b28945124a241447288c5114a221443288451048419440287e50f8a1e943c287650e8a1c9451287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d1419 else 0x2930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c9458))) else (if page<86 then (if page<84 then 0x29b2535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d1499 else (if page<85 then 0x2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da else 0x2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a)) else (if page<88 then (if page<87 then 0x2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a else 0x2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a) else (if page<89 then 0x2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da else 0x2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a)))) else (if page<96 then (if page<93 then (if page<91 then 0x2d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb310cf42cc25980b2f965e2cba5970b2d965a else (if page<92 then 0x2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d1699 else 0x2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da)) else (if page<94 then 0x2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a else (if page<95 then 0x2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a else 0x2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a))) else (if page<99 then (if page<97 then 0x30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c30166028c049808300e6018c02980430066008c0097ff2ffc5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da else (if page<98 then 0x30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211840307e60f8c1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c else 0x3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d30f861ecc3d187930f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d)) else (if page<101 then (if page<100 then 0x31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d else 0x3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd) else (if page<102 then 0x32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d else 0xcbd997a32f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 30, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6558) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6524, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank68168) j)) : ∀ i<6558, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
