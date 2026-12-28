import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
    let pair : Nat × Nat := if page<102 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c0602019d3291281807050c101e290a032f8501eb04400c307f090107201f0c0303c0082418040303c00829130403019d5b2eab02bb552b4020080501c3041910040432de6859060f0a060632de0266670205030708080a0401f630e601c0160a09070f0803019d5b30e6018040160a10010e0a0302019c2f8502bb01d30d0907020d0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b0803048632a9640a0c0614070436ef100f0520030d070436fb182403090309070203b50818081a020309080301b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050303b1010703ad04031138050336ee04350305040321140321060336f22d0803041d060337820c2518040301b55b34ed1112130b0d080303b00451030402bd33d2205b39050401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c030905011868601807090305073f01050c0137a401020402040300,568) else (if page<2 then (0x39b3a080715030507080106010133d973450107071f0702049d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f0702019d31a801e802080707090f09031c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e07032e2d2c319f01b45730481107070a0c0431b8297e180406018732ff020832a701e0020701a70a020733d70180080e040632ff687808060208070435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070236d7032404282506023484671040392f060304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a40201018090203b1030809270503070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d0315070201a011130c300503028d432eac02eb064238080f111f0b03019c31e128561107020f08210a0401c0201807040302b3019f2139061103050800,547) else (0x19f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c03040301e11c0203033a03d61a02010c060201fc030309040201c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200b040301b632f5306e3a0504019f2138030433b101b7071921050401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c044557290708022d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0c070301c13b03030402ae0201e01a020109030c09012c5b34ce09080e1a090e0907090b0d0102e9019d2eea03e80b2401020f020408041b0e0301c020100f04030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f10040336a04338040117070c080208010231c604172107018806033c01031c01030c01032f8502b301e11e08040807012d32cf0180700c06013d080236e6052b1421050203db2fb103a310542018070201bb061a2404033381500190030533ad01cf111c03110602110e050c140b0d070231880180043d3b080c070230a40482020601b433fb01b629120e15070333ad01cf111c03090807021b02bb1601b119100f070330fa01b60c36070901060809030a090815030507050800,536))) else (if page<4 then (0x1a70a020733d70180080707020f070334b30198010e040301e0100b04040333ac10107504052d32cf01807012050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c050334e24f01190f050433cb01800311080602030c08300b025b01f72f8502b301801f192808032f8502b3018040202706023192743b1804042ffd01f90f09100f19070303db31ff0c0401ac050431b45c401f090b0c1108035b019d31f61b4005065b019d31f0211f08192721081f0b0236e605300f040336eb2b11031c050233fb300801c7040301af084803035a33de205137050434a601b730030401c027020431e121380718081807035b019d329b7c040401f83291473f040401b5019d32d8073811060301b5019d32df38030e060308130908040332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040401c03008030401c1300707040336f22d0b04180502018732ff38019f09110e0821090331861f1c0401a11c0603019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a1708032f8502bb01c10619050434fb019c440201050c080303020f0503111010036001900f091820010f080302bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050333ac101001a1040501c0011f030501c10619030502e9019d32d11f110f07030710010e0c02019f1c44030334e820020401c11a240c0c050600,577) else (if page<5 then (0x187339d021c124e041b070a190b0401b718020533b101be11030501c00f12030431a27a060838200117080336de24190a12050302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f1801060602028f31a257202818091723050a0204872f8503ea0c38050336f60c14240403028e34e80722180304070231a2572028213a0203080237820c2c0202140601319e5b200907300643080202a5328804082f202907022f9002f8041f14240f1a080231865b2011353b060331884f350704311b2108130a0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f0809220802318a01800858180a0602328a5d030117010207080201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090233a01c0464210341070201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201b901e0080f0508030930080a02623707071a1a02040121020f0c010201f72f8502b320600187070201b732f45036610502319368184057050202e9019d32912818072147080202bd32ab401031400e1109080a03018733cf58080b090201053f0a0201cd31ca013707031d110806110b032d2f33f102631906042d2f30e11b02d8018b10070433fe17020f380c050700,621) else (0x31e628100b04190603019d5b30e672020c2f180f0a0a0302eb33ec03300c0a07100802318a018040200f05035c02fd31d9780f19170a0e0903328a260e0c17110709080230b724740c1c251a0a0708081b0c0136e313090314050301bb140c240402000636eb3c0204038c0c350c031006025a32fb20401f1a0f200803038c044106090c060234d43209140403038c0441060e07060236da250335040303ad0403082d050301c708111c04033191247428251a0a070808030b0201bb061a0304601f06031722060301bb061f1d0218060133d160100309062f07022d32980401dd01ab090c0709031b020f0e0e0236de241a03140916070101c0201c0304039538040612030315080130a403834f110e41060201e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be061427070232c46e0c06402e21070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b0090718081117080236d70711112e05032d33fb01b7030533fb420273040533f930018601300504182018030330a302f043030830a103a310082810200f080301c00120030410570a4f270a0e070334b3774903042d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a20170714050700,559)))) else (if page<9 then (if page<7 then (0x33e701f00f0a373c0f0d0f09032f8502a20191430c050334e8070a072005021f01402830050332f003a641071424060304872ee903f6102005032f8502b301804017050331b80180400116050301b7280818040232c668301711280603018730fc01d2019960010204070208071809170f022f8502b301801f211b140702029059019d31e170030c21070f110b0230a302a34d4b2830060334970807110f050201c11e020401ef010701bd2001b61a080712070301b5019d32b926013007030e090230a402f1017930050302a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030432fd2858030601e430e002e64048090827080433df01f8020501c01f020501885b34ed0208070811080330fc019008292f050402850804032d050403860d0102190607110804048631d97b0507370208080302e9019d32e0091b0c07020107070b0231a93001873a04042d33f901df1208062407015b2d2f2e01c82f8601fe010908202709080f38071212022d018702d231a01426350a17300f09180f0923100101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020401025b019e3190245c1818430c091003200d010c038408020b171e13080236da28020603a024020636fa08190406050336d7030413020a02170a050e0b0236974304110c0601141109031f0c012d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f050302bc01cb2f8502fd024c0718090818180c024330df7a064021060331850185241802021c0401171b050c00,638) else (if page<8 then (0x31e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a0180083817050232b206083809020c070201f92f8502b301804f050333d4371803032d2d019e2f8502af0c1001020b0110390f09301711032f8502b30180400404019c2fc402cc18181204010908100f083c0e01432d32900a1e37213b08012ebb02a728018008100f3005370a01019d31a90180401f05042f853f02fc2f18080735080130a302a367190708310703019d2f8602a34d33182830080230a102b318182711071140200a0231d803cb070809100f1133090131b87a060859050201f92f8503b337040303db31d45b09082f2a07020230fc01d3780e010908130c09081020071f0221120233ce06084f0403019e3190245b190708193f090333ce010631b87a0640170a060231b86f0b0e1f310907022ef002a301802f300f03070235aa110c04031d013208012e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a93030081878080230b71b02ff4c0601080938090201f730cf0180103137060230a402cd0184010809182008022f853f02fc03053192740c2f1805032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a93030206711070231f320700804024331d9021c1f061a0a080301b401b733b50f2f070a270505072b0c0101805b150c030917070201b333c50f110f38042c080336e6240c14040236da301d0328050103ad30ce3017100801a0070201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f0702019d2f8602d3370709212027090331b8018037030401b52eef03da10180503018c018630a102db106007070a08170b032d5b2d32d3572040390f2024050c00,685) else (0x32f326020c67050332d470103709050231d901ef02070601090810031d5602530e0102b343020402db1b3d41040201b632fc2040182206022602b31842040402f63d380952050101b42d5a2f338c08403d06510a01338e08085428050202ba33bd145324050234a21030480216060436da180409035006012e2d30fc02db583e060332df02db1642281606032e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090130da443c1f20081901021c09084b0d0133a31812025a18040849090136da15020433af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336da0421030436e31309030805022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa0401830128060236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f1015033818070202e833f21c070403028e33d1019c0211050201f62f8702ea1f192f1110080301b52d33d004019405042d31d101f807113057070401e12d34cc1c090f060236de1d07030336da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b080301e502d02ed701b301e01807110f1118010204440f011b02834902018c09100f080301e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c0103040440030136e3080403040333d9770d060121060203a4180403113f060133d23037203c050600,555))) else (if page<10 then (0xe02020133fe1903050741060231a93001801030080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0c0335b10a130507300f0201070a0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c0380601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c0702038f050c10020d050c30090201e102060205051c070230b630024e304f0504081002120c030201de020e020d050402060a0031c204052801c305012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e10205318958042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c050800,581) else (if page<11 then (0x19d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d10030c0602019d5a30e7754b160a1005090332dc01cf0220040a060201895b30fc02cd1e064218031c073a0708090f010a290609060516070201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f28082104045b32dd4f0a1109041226310a0501c020020501c11f100f040330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f0803348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080201e330fd02ea6711103f070331a2183f0a072a2e170a1e0a033001a70907180821070401c0011f18040401c0211707040301c01722030401c0201801060f020808000e0103060240030102a301c11e19072206013e01030e0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d06013801020801023e01031e01030e020803010401011e0102300103101002070400,493) else (0x180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb01804020100602019d31911871373f0a0707090a0235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d01328a183f0a071102150801019d5a30df586805032f8502b31801211d11100f0a0e213f0d0230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060210019f070a040a061d0e050b0b0201895b30fc02cd041a60031c090f290c0333d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e0011701020411070101b22c040e050e060201c0201807040301e0180304030e060131bc03ee11030701ee0280070a2c040f070432f003f33803075a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f1110060402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c020190404517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c06015b019d2f8603a32f3f29070230a102bb01c00f210503019d5a2eac02bb01c0160a100f09080b00,627))))) else (if page<18 then (if page<15 then (if page<13 then (0x380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070101e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d30060135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b0602029033cb7c07210f110f0802039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c030040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b0333ae297738040433ae2901882718050331bc03f02e11040435ad7e12070920060f080301af12020501c001300e0403634f2907050906035b34ab0801c0040401a70e23030501af30081104044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027030608018720110807051c080900,512) else (if page<14 then (0x36ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f0801018901b532f40830301e2908210a023192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e3380710050201b7181217040301c0012e030432f004b7020536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f06012f8602b27709404406024330df7a064f1101170c090201c12e0907040332d4620e7018050501e0010e090106050a080133ef0f190f191f060234a601af112718050333fe3a020401c0270a030401b70930010e050334a601af1127110504019d31a901af08092e0a0718090201f00807030213060235901d04387f070218080302eb33b5373f0a0e05040f090201b70c1e1e0807060131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad020408474006012d31f11302b4110f121806080a5e0c03400103041c0240203e021e080101cb2fa1018801b63a0107019708025f01031030020220200202380810030140020e030138010230100202100808030101c0201008070501400206030120100f0184040501328c010531b101051008473f0402201f0202300103100f01090400,494) else (0x33fd60130903320f070101c0201c03030e060133fa0920030533fa1a0807051b1507022ed801ac01825e031b0109050307670c03048931e1045c41050304872d31b604702d06032d30db1f1c04019c21070331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050401d101f93f0a0710060404182504060e0403080301e11b010204033501f901e0030702fb5e020702ae01aa1c0218021a0201090a0201fc03030608050101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090101c020100f03020c070036c6010134e3010133b0010132bd010130010122010101801d020110010101fc03040e040101e01e01090b0501040101020b02002ef002d13207230204081f17024e0c0132dc50301f280502038320181f160a080702019f2f8503b32721073f070103860d0102023330070131f3120e78040201f9010d010918160a080231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c027203040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a70811071f0a0900,493))) else (if page<16 then (0x1c020020501c31d1e030432ce01c01d150c0109070201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf7e026b06170702027e6010020d0603018060100c03050302bd60120a02010907022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c030306380701048631d908420234060c2513220b0136e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603a5010603a00106039d01060398300c030918060130e60180400719100602542b030608030904140901348401bb0b1524110c0700,432) else (if page<17 then (0x31db40026f04022eef03aa1b030330a302f32f090c0e6e070231cc200f091a6a060301c0201f05040301c03f020501e01f02051a061903020408070131e120018c05100500018001012fd45c08019801020c1108031508170809080178120104a050020160200202101002027e01031e02400301018001032001031001030208020201f00f043804014001021001020220020108180201201010030140010320010302040c0301329c0608413709060104040803012f8502cc0231330201860702451731e202087d290702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100e020f04000180600d060c023f070133a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b0e0700,442) else (0x1bd12111f040332ac22019e251a0a07100109050b0101bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4002020382200b02137906012f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f1822060230a302cb0e0130181007032f8502cb300f210712070230c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac02f06a03022eac03ad022b040202ea202011040303ad020c1f6105012eef02ea404604022eef03aa083e4b050101b50130a202cc020b011005082b180a151218100201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a27050132ae01801f081948060332ae01802808103f090820090101c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd0968180402107040102f060310080201c0300f030301c0350a09040201c03f03020418060134e7030840301f11070131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b04032ef002ca2028180713070403bb0a68030301c0201f03020c060131e110019903022eef02ea4003032eef038a200189040231b10878030202a52dfe03a20304318020207108100600,556)))) else (if page<21 then (if page<19 then (0x2f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e0908050259019d31a9357a3f02080709020206020201c0300b0303040418030136d830020636f018110e01091507012f8503ea02032eef02f07a030332a2374003022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090232bd61020c09085a061f0504380c0232bb7010124e1f09013709022d01f72f8501eb01e01f09092f0902018060071805130603018060071806030f29080202ff2d2eac02cf0c10601f07201a0b026e2f8502bb6858050402a132200717014f20080302a5328604480f09081008026001900f091f1a0f070233fe21020536ef180f18040302e9019d32e0091816110703309f01a90f300a0e090f080132dc01af180f0a11060240010320020e030132d05c643e0d050101c00f3003061b0602019d31913001900f28080a1a090230df03d10408070c060236eb3c03090705022004020202e933c618103f0a0605379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902120e0a18040302060202040408110400,508) else (if page<20 then (0x4892fd901c91f0c05070f1a19270b0202eb2fda1b5101fc0254070502eb2fda1b02cd0202523709084f0b0130fe02ca10304818074908011b02d1018903031b03d1092004021b02cc02019c04031b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03012c5b32ff01cf08090e1108025b01f730f001806001022508035b2d339c020c17120e0208072101150a080811032c5b32ff01d7090e020f08021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080131f301b820081949060231f06f1009170a060202bf019c2fd2020282040203317f0901260d0133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e19060230302f211f082008090d1208110d024330b70180403f0a071f080140010310021e030140010310041c110400,489) else (0x36da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136ee042a030123060136e4010534d4010503a10105039637020432fc7d0334040407061b1c040401c30402180414060236e3390301130502039535030404040395380202021206022d2e32b141028d0a79030e360a030390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a090510080132ac245c5f081a070107100a020c3303020406020c040c0a0135f7601f060317051f08020711070903110c1b080202a4601f06031c1c070301bb061f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070101c0201c0303060601028e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090231a76977201005025e04018d01f807112a02040f0503080d0201e32d34c7071148060301ef382801980721171110070a024028170505180605080101be1d021c010207070201c02018070302140700368f0101018001012ed41c038a5060050103db328f045c50110600,519))) else (if page<23 then (if page<22 then (0x40c10030102e94330fb3c47100c050314210b0201ef3801c007110f181108032f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a201060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070201804d022f04044001883601051c1e060418600b05018040380601051c07014201b60711012906010e090232f11b03d2123007071308010180403807040301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040336fc1d030417050336fc010701be1d030912050301bd12110f0f0109070101c0201e030403aa1d030912010504080134e807221807031607000180010130a901c02e02080722070231d21603071007080a0802041c02720401600101080102044002012801012401011e0101100101380802013288018302023c0102040415030001872d0187019e2d5b2fce01af490722730c0132ef01020c2120101a12140803410d01028e34cc041807160602028e33d1019c02021430140800,480) else (0x2ef002ae1c460307100404070901260d03028f31c80109080817181012111506430e015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f807020512060103020c30070133cd1051030202d32f8502d91a2f091947080232a738312804012eef03b3020302f0435d23040101b55b30fc02eb600711070918091f0c0130a302cb0e310a0e0908070a510b0201b5019d2f8602ca400a0707090802050a0e02030c240e1e1401019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f060233d6084f07091906012f85028b43250b370e083f030608180d0130a303a3170861100601019d31910180281f0851070230fa01a20204183f0a0710090203f12ef002ca3f040607100807090149020103060e040814015b32ef0d010908220e0711080907071806132912025b5b2d2d30a402ca010d12220e071108090707110d2a110107170131e120018503023288010431db047c030231df40037a02040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a020103180700019d5a30f83e0227018107010180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020238082003010180010340010308041c030104c0010201c038070190040202b308360603091077080201800103400103081010170400,579)) else (if page<24 then (0x2eef03905a400402083802022f850104432eac048a03032eef03bb4f0303202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f110703107040071812071008022f8602a3101c018b1d2b09070901028b01ff03020c110602028b01ff050c01100602081801c00303400103200202022f31970298271711380a0e421701060d0108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d011907002f851a02d0091b01a506012f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c040230a3038a02022505022eef039023030230a3018b01c03f0908100808022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a2010040230a3038a10190705022f8501b301c0170922057908012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e0301019d2eeb02f40109071808111f0a042eeb02f510180811120d0a0e610b01028f432eac02f279050201b52eef02f21069050202d12f8602da21070811100206070a27480e0102ea20204604022eef03b30203039023020303ad02043d43180600,549) else (0x180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c03015b30fc02f1423e01053b0801348101042f33d4019a03032001030810020230a102d843201f19060333950293202048070a100f0902020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040233ef0708090720060234c2087803030851271f040232f70187161a0402590e2018040234b377221628050132be0e0377392706012ef003a33737210501329118020333ae0612030333b80e6f030240010208200201348818103060050334ab08701f2a050201a0070a0720050331b2018d0208291d060330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f31040201872d31bc03a6483818070210010230a402db01c0030335bc03072a040330fe03d24108040301c01f1207071006010830481f07120f070132ef4008190400,454)))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then (0x1fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c0202030102b001c0201e04024331dc020431df40020431bc207d030301c0201c0303200c020e02011b070004b1010134d4350321040136dd010503920105038f0105038b3c030918050131b2018d0208291d0a1706090101bd0a160a18050201c007160a1701051a080033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805010232cf01f807110e06025a33d77908100741070134af13018703022f33f10273040332f94d450840190600,450) else (if page<27 then (0x28b01c71820111306011010020101cf102003150c06012020040301018061021c03063807022d2d01cb309372026c100f09012c1a0a1703100104ac010230e203ee11074205020180601f060b310602338f6030072a0502038d0242030436d8023f03041806022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050230a35b01f001020b01091820100f096a0e022ef002ca2047080a690702019d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e0103020201800301018a0a0401b20a041c10050a09016c0d0120010201fe0109081305020401020240020134ec043e03012e349a650a720711070435af018308090d033d07015b34ea04033b05010180601f06030835070110300201338f600718040434c36007110706122e080101ff041e1a26050101fc0309191f21060140010201fe01090833201b0700,500) else (0x2043c030120010302083803012001030210020208083003013e0220030134e8437e0a080d23070201fe0109052211060201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020201ff02160626050301061e1d030418070136da221d030913060132ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f030320200203010180601f090906290702019d319101804048050401c03f06030810011f080032b2010232870102173285018003012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101fe0105040810060134b1100f0301039023084f20031e07000180010134e801031c0440030103f0010204023e0301200103040838030120010304100202080830030101e430fd02ea1f21200711100f2c0b0102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f1d0800,463))) else (if page<29 then (0x30e60180430419050235af3c473804032d31bc03a7470805042d34e34703053006032d01b530a102ca1078060601ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f300404338a02b0042c02085620080402a532860408400f09070334b8757c3f0405018a34a5040187040635b03b450a30050535af010734b07d0207359815019b030634a5047720040601c31c2003052d35ad018b0918030c030609030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c57382006042e01b633c90c7207110f180a0a0335aa08380180040534a30608783705060434a30e77111215030205090301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230cd0199100f300a0e07022c5c2d31d7018a483840201f050c102007202907091301308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e02401f0400,578) else (if page<30 then (0x40c0202080810030113381070040233840847090847190721090002e9019d329118101860070130a402ca1f204859060132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f4011072008025a025930a402ca201f190f120707110f0e025b5c30fd1a02b0020c121f053c0b065b5c30fd02ca0e121f03020c0710120d075c30fd02ca0e121f28080a0707110d0d035c2d01b530a201d2780f111f190f120707110706023913012d01cb2f8501eb0192024c1f09090231ad01f0030c090830301f03060b025f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f090137090102bd30a202ca200817190f080a0707180605023411010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101b543319742021c3007032d33e960220e0706020180601f0a0806290701018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c070135f760031c06031a070335f760031c060b12070301b55b33e7600324100b031b0a01318a6f200305318a018708022f200602318a018008391f050202eb308502e73f1107101101073f090c02432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c04035b5a5b32ef0c0109081f1137180702170a1002018040013e050517070135f7630c10061d030a11090132e102c908018841050202e933c610121e38060230a102bb01802f181910200800,722) else (0x712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020430a402f043030428082f030231e40718050c2d060203b10104102802022f8602ca204712050331f0054a0a040340031518030726070203c40103254002010404380301020e0202040c0202080830030131d702f21e7a04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502432fdf01b7090f1101170708500b02712dfe03bb030332b20e020332860104329c020c03032eef03b30204329c060204328801050204084f04022f8602ca20291e080a070332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f03031731a24018111126070320202003010701090e02170181070202b1261909080503019d309101c046030770070234e70b0769040233862d0b0721481f07010180021e0301018001034004020202021c0301018a01020180010340100202020e10210400,393)))) else (if page<34 then (if page<32 then (0x39e0106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e010108040321019b05022d34a107111020018f07023c0102380802020404250300028e31d901f00f21203c0c02220a0236da0c09030434e04d0190030536e3010603a40106039d010603990106039501060390080403210502039d0403101105022d33a802880910030501020405200c0136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060202cd3e050330050401b70a260a0e050231c2027701051c1d11080301af12020501b70a300707050235aa1237030434c90f053408010605080102e9019d2eea048e041407020f02030b0101c0300807030224070001c03f0307040302ca430607018f05010180010102d0182a0678050132fd40080b020c060232b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01018b01c018271805042704141809670601270414180a66060132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f8503bb2f40210500,485) else (if page<33 then (0x2e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa107613040133b20971030337092051040302b31007201a050a09014706120c0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0130e101c829060802021d080431fe01c828010e090315160a080b0132cf30100183040233977902026f32aa205906050132d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b4010240010308040c0301041ad00202041acf02024001020180700e010917060210010230080202020802013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f05027032a0043b0408500414090230100202300e0202380802023801030801f702051a082707030806020301030c21200127060036e1050a180623060136e1010603a20806012120260700,423) else (0x38d071230040336a03707142e070707014330e570503807051b1424120b02400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f290f69070130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090134aa0731192105023288380401050203190c015f0b0133c6225e0301348819210f50050131fa104148040101e15b7131f01008081031070809400d0101f008020506020703023c06012eac038a105633050101b55b5b30a102e3081f2911070721300d015a33a026182f1029070101cb30a901c0032e303f07022d5901f731e9070702212f010a0c04250e0201f0080721040201f00f02050609020501f80703021c20060132fa310a1307045819080132fd40710302329118680302019e329f205118280600,502))) else (if page<36 then (if page<35 then (0x10010308043c030132ee103060040202eb30a202ca20430412071f090232ac018047183805012ef003bb0a0d1e050202eb32ec204712071f0632090133ef0106018732cf01f80711050433cf08701008070731080134af020c6407070218080235a307070c0e2f060135a30721012e05012d35b8020301e334de020334860103358c010433d70187020335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee08300402308803ee081020050235aa0809101718060135a301020c082b02130801319c435f0302400102081002015c2d33a90180780a023c0802019d2f8602a3280f1006033807121f08280e0233cb04086a061018200f09015c2d33f82810304807035c2d33f82b02047807420902018d01f90608090e2307022d33a901f80721050301f807120f21050235a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e7070841050230a402a301af301905022d34a30711101a070529024f080c023492370742040336d70712300707290700,495) else (0xc040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b0401019d31e530020a070c0c0a4d040a0c0131fb430c3a07040601349001027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b01800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a75f020234aa092f19211e060235b2721d030235d3010334d0010333f6010334b301045d34b1020433d70104037710030231d908780f040234b3010401e333d5027e040335aa070903022d35b0020334d8010333fe010331d9018702030134a93057040308010335b1010434a901860108040201e334ce090740050110010308023e290400,410)) else (if page<37 then (0x32840f280742050235aa080801b0040335ad023c7f04034330b701a2021c050431907f2008190504432fdf58682001170711080a0430b85868170a1e1101073f0a03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a7010901882d34a3027c07080918180107300d00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a200602070132d7780870081004171d012f0b003390010232d301024332d102024332cf0180030101f00f020401fe01091820050131d76b3f030232c2132c0c0401338a01044532c70878082e060031bc3e02019204010180010131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c01023010042d0400,402) else (0x34a220204838050301b532eb0f31192f110d1a0a06310c0031bb0304080903110c0801900a0131c2310f0189040131f3120e78040133d0381921570501018858338e1040115007012d592d32ab018f100849080401862d32ab018f0407339f1d1040110f09070201f00f03020438060132ac018047183105013284019a02071e01370a0f070f0908300e015b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c0780843041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f040234a5021b682117060201ff030607040401ff030904110f060230e601802f14040811070101f730e1019f0838110f092e090201e0019d30e101f00106080918160a0b012f86028a019f08191f29070232f37c0708091818070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607020180403f03020408070131f3207107300500,611))))) else (if page<44 then (if page<41 then (if page<39 then (0x2b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a303902b030330a303a3020418181f0302019d018831b0030431fa17101018050233c6221540040110043c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a030203d9010502bc019d31e1486705022fa002ba35030205175f080235ba48184f040230a303a322030333c6180a4504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f03031030020231f201d429020c0c24070201bb440908101b060234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c6373007090501400808310400,414) else (if page<40 then (0x1c03f11050204140702019d31e9101a150504101a070e10050302b803152a1705043c01071e2102070e2e030707090712080201b7182603057a01b71b230a050401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a01018733d0050c310707220610102b0c0131f006030f2907392a080133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070233c31059030202b13f03070406010d1806130505070a100a0305040105020a060109560a02071127030205070722470a0201b70a07070907120e1110180a0c01712fb2019501f5030c0c105c040a01019d31914a1e181706094a1e18090e090712073f050402360e00018001014201014001010a010101a50802014040020201c1370721210502780103380802020404020103da010303d6010303d3010303cb040333040036d703041e040436d70107038c030919040436f8010503ad04020436fa021d030336fc100d030905012d33eb018d02200e3b07080201804f20030501805f10090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f1809071256310900,527) else (0x1fe01110d0a19060201fe0111170811060231d901ff211a0630071008091703070d0135aa1030481e1d0205080135901b027c0e050435a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e070204010201fe01061b031d0304080130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c0600206348818103069050333d401f807111020060201f8030413020a02041c0902018933a901f807110718070333a90188700709180604018a34a040480908100f1101370b0004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c070960080131b601c03828015f060102b2232005110603070a560a0102cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f090201c03b03011c1451360800,551))) else (if page<42 then (0x35aa20204804032d34b17a027c050434b370020435b020203b0721060235a30711030301fb04080910050208105a0620050334ce10111f48190807025b33cf0f2020292607035b32cf01f807110e06035b5b33c90c720718020502210b01080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a040401f807070a070702041d090134a0112f48090810070301ff050d0f0f12060132f95506570402338c42061f3805025b01870233c90185080927080232f30183081020050201b632c9018006067201051c090301fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d06022d35a4060816050301ff0e0a0c040333ef01021f02011a07022d33a901ff080404348821780e011906035c2d33a901807818060435a3010633ab01072d33a901f807110504019907070a040433ab01ff080910050334a57e07130e050333cd0183180904035c33c90c7904075c328701c00e121f0504081027100806030f0301e332cf018078180e0217080234a50185180a160502018d01f801060809121508023485018006731e0c14070235aa1818030333e76007190611060335a30721030432cf01f807110e020f070301ff081a0e080a0601400103083802024343173085019f1e410712460a033e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e04035d2d34a02020410f161d0902420180360710020f1a07370a00,555) else (if page<43 then (0x35a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07110e08030188018731cb018478030c092c040807220707150a11035c33c6211f4811060533e76007070a08060220090131b801800839040201f807050c040335802d0183030501fb04080911050234a24048030401f9020421040333d401f8071110011f070101f807030e13050201f80711070c1d060101e332cf7a027c07110e11090233ab01ff030e020e060332cf3049020c1130071011010e110806020f1112012d33a901ff21040533ab01ff1110010e020f080132a4200180410f0f050c080103f17130cd3c1818103f0909015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af010238080180030140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b3171030040332ac245b2008194907012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030135ad020183030335aa1030030435aa202048113106010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134a2103069040234ab087028040235aa01062d34b1771030482121370900,552) else (0x31fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e0370918085106023291182f08280906070102bf32f07c010c0233043a090001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020030101ff0c1014140501329b0e67030202f0331057040238080201040101019d31de7a3f0139060032c63007290710210a4e090131bf0450280a05022f32cf01970810311807033e0a0132c401800f10021f060235af7c07030e050201f80703020c050231d9780d030301f807060b30050133a748071f040233ef07031504035a34c90206018732cf01f80711070722080130a102b30180083805022d31f101b80187091926220707050b0301f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030434a240020535aa202048040435af7c020501e343328b01212007130f07070b0435a30106110403339e3111710e050301f80705030401ff03020c040301ff060b030335af01830205018831bd1b02ce2c08381808090a0377060308040333ab01f8070a0710060234ae106519040301885a2d32cf780f092c040807220707120f0301f807050d040332fa01f807080a0f060235a307080b0e050201ff030e030d0502038d0713020c05022d5b32b301ff091820300711070920380e00,537)))) else (if page<47 then (if page<45 then (0x4002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc0303011d050201fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc031113041906012eef028b018523183f0602019d31915f211f08200830090201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206016a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b070235a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101807c03030301807e020401fc02012120050131ba081870091816070132c208022015050132ca02022013050103f02ed51b03cd0203080223123a0b00,522) else (if page<46 then (0x1993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906120702221d030e100109084e0901019d30911801c02e1109070331ad01d00a0e040501c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e480801180e19070a07090502120a022f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a07091801470b01019d2fd502023801c003041f021e020711263a1001410e39030132a7102831040134a3013e0504010e2217090201ff030204083006012ed44302b34828202107010110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601056502144005000180010102043c030103f001020404380301040c300301019d329b096c040230a103a20266040240400202023e023f040001fe01050408050201fe010c053005015b32c8018e2226280106030d2b0b0135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f11070134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005013801012d2d2d2fdb019f1c301107580a02404002023c040201018002023d0400,564) else (0x2f8502b3018040040334a50185020534a70183071a040301ff050319040333cb1c6719080f060201f90611110e08060134b21001800303104828101807410700048a010133ac0102338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e12013c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b650901030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b070218070201c03f030e04035d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a426190702080603019d2f8602cb1f060b19070431ac01c03f030502b126190a040426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a10070402a630d60117021e11090502590b0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040207029d071f19071a070330f301f9262002180f51400900,523))) else (if page<49 then (if page<48 then (0x41c0202318a018008170403081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f3039070201b630a102db275019060210670709091f060101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f06022e33fb081006591116080234d00105018732cf01ff11070719070134cc0c0c0c040235af7d0c120818060133d40104318a0180083804023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050235af010501b533a97c030534881d018303045c32fc0185730705042d33a901f9030533d801857406040435ab027e0511050333d77106090805032d33a901f8070a0710070201990711020e050234a77c07070e0c060201e32ed302cf190e09081f18110a0701e32ed302cf2709081f180809110e1806030f0201b632fd28410e110e0217090101fb0411030301ff05030911050234b3772101160501318a0180082f040334cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070135af01891203035d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f0c06012d32ab335301ff0513095710250b0c012c01f631de011120271208072f2c01f631e0302709090e070a08170d0233ef071f1108410600,555) else (0x2001020801020410020160200202700103101002027c0408030133f006021d11050210100202100c020218080202180103080103040404030101d127020301e01008040345060007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c0301400878030140100202020e0202040c020231a937290707090602080870030101e301f631d9183867060140200202021e0202041c02021010600301202858030101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810490502019d31915810180512100909073f0c015b34b60864023e060103105f04040202023c030134a30e6f08040202060202040438030135d806185f0937060135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d35aa0302033006012f33ff018a7503010d2b080103d931d95047040235d80677030331cd02830816401a200702021e20410400,416)) else (if page<50 then (0x33a701022f33a50180030134a906122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e40080131a701e00e0a37120602338e092807090f0a070201b5338c290807090f03073f0a0132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07013384403703032f338c092807090f0a1509034031060228050101f008020506020703021c06013393014039090f060133964045030201e0180703040612060103020c070132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a01802012001020801020210020160200202101002021008080301038661081813050601018004040301100e02022d328402a70806425707031801030801030e0a06050403020602470400018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a463210450a00,439) else (0x34aa50221d04022d35a810030232f50878030335b250300f040233cf06027e040335aa070903022d35b0020333fe010333cf010432f50187020334bd02730303368237020335b101040393010434a9060180030401e3339836010820060110010308021e030110010308041c030101b601cb31c206200a07090502080a0e09100611110130fc02d813483f050234f901032f33d47a200402101002021808020233d1019e020333d413018603035b34ce020433e7671f030335bf010434e801045b34e60204348e010433cf0197020434da3037070110060120010308020e030101b52e2d33c7011e09380711010e1906040d10012001030804020233e9630c19030c06011b02cc02018c04031b02d1018903031b03cc020c04031b03d109200402081802021b02d1019903032d31ab01f0010e09384f08031b03cc021c040332c51b03cd021b0503101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f01019104015b3587020233d20180480300,403))))))) else (if page<76 then (if page<63 then (if page<57 then (if page<54 then (if page<52 then (0x100c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070132ad1802e508387506012d339b010203090d0307060c18640d0101db150c03031d060301e7090c0309171c070231fa0201de100216270703031107150309081f0c450a0130023e018c0311030409020d3d0c0202b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c30400b0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd040301e32d30b51b02fa401302300901181b03d1030218038666030230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050104010202100201602004030101f00c030301701002020c0202030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020331d90801870302019d31d9503f04025b01b333c6221d20490700,556) else (if page<53 then (0x1e0210030102040c03012001030208080301600103021e020210100202700103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e0601380a070201e0100e0146050301f00e01054102390701020c090a0f0247380801018633a3200807110807220f2a4e0c0003b20102039a010202fd01021c01030c040180030110027e0301200103100878030120010310400202083840030101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f410116200802601c020210100202700c044d0400,416) else (0x359c01022d34f102022f33d4019d0302349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c025b319702c80711073110010e230b02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a03032f3493020533e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f03021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a0010220020e03012004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e0220030110010302081803011010104f0400,400))) else (if page<55 then (0x39a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722070106022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f302018003012f33e60810311f250701038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e06540800,377) else (if page<56 then (0x2eef02ea4003032eef038a20083e050131d940103604012eef02ce0c190b1d1007080a0a022eef1a02e120100f09012c0901020220030132c443280201fa0f30180907120e1e0d011801012eac03a3102716050135af7c0f0c0a050131b41c2047080a260608015b028d2eef02da210719100f0a27050c011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f0701300a0e03050a070709071206020a0e10080a2e060108021e03010804020202021c030108100202020e0202040c10030130a403833037040260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d001045b34ce020433f6010433d47a18070159060032e102c9107821050134a22068041d050101f807030e1005012ef01b018801a70f31181020180a0202eb33ac100710120e11080301ff030509070958070034f201010180570200,438) else (0x11e0a073705045b33c7031c070208160a100502080a0e0201b430bf02bf170a0741070302b00e010907090f070502b00e0a07090807291809030b3d4801980e11070a161a0502110d031f05020307160608011e05020b150a10050a0901270d0134c20103135a26030118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0101e131bd01e1020d0f09083027190b0130fc02d3186804023395016118040134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de09680602100601338d184f10040235ca6707010809060101e130ed5046019a100f0702080a0731995046019a1f0702010304161a052211081001045a20030335ca6e0c0204600600018001010404180301080810030103f1172ed902ea1f025e07022d01cb30c001bf041d100f090126025f0d0001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b060234cc0103041c0403012d03d92f8502cd02019b06032002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad02415b0500,536)))) else (if page<60 then (if page<58 then (0x19a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b060402b00e1109010a2d013f09010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d08010401dc041b0304020434043c0b0101e01f060338050301e01f060b040401ff0603083005030199030b11070204041609040196019a0e1104050b07050196019a0e110705080196019b0d110502020803090546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c801103004025b31e701e0031c070406080401e0031c0c053006030c10090b2d07390701338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706400208310801011e09080f2106051f03020c121e0109082e0a0132b101be2317071106021f0302043807030e2809015b33c7180a0202030a04200a033818020301020b0a07090807120707220c020711070c050711181909021f0908010e0a1818080231d01f050408271007035b33ca2304120c180704020b1111071217070803251c46019b020b060b090704151805021210025b319702bf1704055b319702c80e1138060301a001901f090f19100f0a27600b00,639) else (if page<59 then (0x2d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c0402018833d7018003035d34b10c740a0264070031c2019802010386010202ea018002012008780301080870030130fe02d208161a600601083840030101b534a5047720050102021c030101cd2ed803b21f0402410e020235ab027b08040202060202040418030102e9019d329118370502280102020e0202040c02020808106104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c3040600800,371) else (0x19d31d93003032e01e033ac03040328203f0401019d32890f2030050133d70277030233a7010332d451020332fa2b4f03023289202f030233a6410e10040135b2082850040235b23020300f050108020e03010804020202020c030131d908483609050101e333cf0187030233cf050182030232fa2b5703020808020231d602d30828071039070302d12f8502d3080f08402107090235aa0104039407010804011004020202020469040002e92059030131e01018080b06110e0a0e0a0201b730a202ca201f190f120707110b0130a201d17920380f120707070a680c0001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102060267030001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01010801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183030134e801022d34bf02022d34bd0180030135a4060213640500,410))) else (if page<61 then (0x34b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040134af020a0274050131c21f0169040130ff01f001132319013f080135b1010433ce10020334b1094003025d34b8202004025c31d701f00e061c200739090135ba6020030101e3329f01f00f180a17070134a9087803025b34ba71030235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c0301040408030133d40240160402020e026f04000180010104020e03010408080301040c046d040033d1010301e333cf08018704010180010102bd32fd0203019c31d908285f050135b208483f690500,427) else (if page<62 then (0x32e1038b3e030232e102ca0e0109180f0908101f080c0102020479040035b00102358701022d358502022f3583020234ab0102018934a902025b5b33cf030203ac31d90180030101b633cf067a040133cf12026c040101895a33de0303015a33d6030431e00820030230fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e10080133e8203a0302339520111012050231ff01d0101008030441010f780b00018001010206027704000180010104020603010404020108020275040035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040101f72f8501b301cf1118072608010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a06720500,438) else (0x1c020180711050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f0b080101c020100f040201c0201e0109050101c020100f040201c02018030301c030020401e01008070305010e012120071a07020186090001800181020031d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f0704023721090135ab030a12152309030409140b01338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a090233bb01f00f21031d013108022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a2046050101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da20401705011b01b201bf110f0a100f0a0d7a0b000180010101e133ad0f04085c06013289410202073a0e03011c03c908790400,509))))) else (if page<69 then (if page<66 then (if page<64 then (0x2ac07180238050401c0013703042f8501b301d7041d050401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a03041a0501040611030408030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f0807083008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f102086a01e13f090810060401c00f120f0f0503019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050704019d2fa002d70a0f070a1002030a0b03029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a02550401d205051404070438050b020b0c2f0703041d040101870a0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e022032070135aa01020c0918202a08012eef039d022604012eef02da40080402010202350b0423070101c0300807040201c0010538060121040102cb26190908101a07013f05050711050328170a071001061301860900,518) else (if page<65 then (0x202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e01006050198070e0c040501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f01990711100f0604019107071a040602b007070a1008071130090230bf02b00f09100506010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901087901c0020701b101070f0302042e050631d10e01090714130208070a0301f10703042105020804030d090204251c09020a350505070709011709022f8501b301c0172805035b32af019f1f3a07110101870900,470) else (0xe0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f3005030702dc0205018d0401cb0424050301af121f0304180217030409100f08110504281703070717060302ac22370304080f041d040402d9082003050708090729050609100f110810060402e120070907050302ca20410304100f39030412200703040b1d100106050302ca49020501d70a1a04040302d90804200c04060402d4042d0303050332fb11060a161106052d31aa018501be011f030e0e090402b423020b131a060501830201be140c030e0905020a031a1f05010805021001d010080a07063107090201a71a090633050301e0031b0102070603038902081a0403050a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100404220708180405330c0a0e090f060332fa29080a0e100807032f8502d9220315080a060806200b0507030503070801019f1031030501c020020501af121f030501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0201870300,485))) else (if page<67 then (0x1e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e06021b01a201af080a100f0704081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f00807030213060231d802cb0e010907061208055538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007036001900f09073106056001900f091820030d08030f05230305190f20030402cb260a0f07050501e7040311040401913f0a03050707310307050504060e03042d34c0020807090f190405019d30a901ab0c09072707060a072003040a07090f090201c31a020501bd0a160a18050301af1120070a050331df1018080b0608090803019f1e2a030501c0200717040401a8202307070709010e0902028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060434a60b0110072011070534a30e01100720060702ca0a160a0709050a0a01870a00,525) else (if page<68 then (0x2cd010601e901061001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301c033020401b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e0106070201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f060302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c020020505051008071118070401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504041b1b680401d317020c08040401ec04050303380a01870900,446) else (0x1ac01be020f2f050301c0031d031b050301c00f11070404241f010417011807010c10030503042c070232f002070509110703130a13160c0101c020020501d7091e010513060101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602029e1e0a0e121e06022f8502d90109073806031a02b106120703021320090302c910111e040302c9010602bd01061001b010210e050302d40e2a07050906032d32fb01c038040402c9070829040432a101df1903042f8602cb180e19070a070401c031020502d921020507301203050e10019f3b07050525021a06010707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f02051008010612050402b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c9010602bd01061001b0380709071201870800,464)))) else (if page<72 then (if page<70 then (0x2b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e120503010e03020427060401b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302b00e010907090f070402bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c1103045401a803180407030c0c0920040604019d2fa1018801a80e01211602080a03070402a5030701c107073b04040a0e02080712060401f201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070133d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e230602080d100f2005030117020807081807035b32e001d03304020f07032d32f901df030501af30020501f0030c0907090f070502ab1802080a0e0208071907031f090101c0300807051d06010117081f050506070731030205070709190a0102ba1509011127060202a022201c040201c0350a050c07060201ac019f1f112f011801870800,487) else (if page<71 then (0x380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a0e0702018d0401bc04120a04100b0902308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336090201b72c040c03030603030a080b01019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060102e920020234a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b00f09030d080707032d2801c80e0109100906192901870c00,542) else (0x818020210100202300103100808030102b30806011f2018070201c020100807050120040401890400328101d10f1003050741080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102b13f030e07030618080101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906045b02d02eac2302d005052f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050302c9010601bf1001b0102f050402b401071001b0102807090711080102c9102f030501a201b20e310e050502c42807030d050301c038020418070804290504029c3f030e100706031f1a0303091504030e01880a00,516))) else (if page<74 then (if page<73 then (0x420020101c00b10081c050108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e03010206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c0303063807010402a606022e02052e0801030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b24040d0501019f1c41030401c020020501c11f1c0309050201c0201f030401db2103030608060101c020100f0302018c07000201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c03011030020220100202380810030140040c03010838020220180801890400,398) else (0x2e80b11030502e0100c03030604019008001e0240030120010310043c03014001021001020220020101c01f110f051d06010818020101fe01091b040240010320010302040c0301040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001cf0e21040501b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e1605051f03020408121e0704019f1e2a170109060201e0031b01020706021902f302072d02df041a010306070201c0201f030401e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c050202f404030904030803018e0900101002021b02d1092004030c044003012001031001030408020202063803014001021020018d0300,413)) else (if page<75 then (0x29107090f04042f8502e3100305071910080201c03f0505080f06020e2908030213090f080140010320020e0301030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f30030223060202d9170a1e04021018020230bc02be12030732fa0a0806020f2007032f8502f32708040330200410040201fb04030d040240010320010301c0201908040202d92117030302d908180810050301bf1001c0171805041001b01028070907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c03090401900b00,508) else (0x1c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f0302031040070120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d12903032001031008020202060202040438030132cd40020220200202018731fa020330a1010401f72eac038a03032f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020402dc070920040101f0030c091b1d1f070140010310021e030140010310041c030101ff090310251b0601319802c927030308040321031806022fd81b4f01fd020903090c20130b0201e130be02e80f020f06027901e702080e05026f32a00203400103019d31f62a0303100103019d32970908040233c907181819050331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100f19100f01910800,386)))))) else (if page<89 then (if page<82 then (if page<79 then (if page<77 then (0x2b70318071105030f02ab041404060b032d090201b70c1d180403100f1907030607070202cb28170321040301960800600101080102044002012801012401011e01011001013808020140010304020603013c0102380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040202cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d020501940900,395) else (if page<78 then (0x2b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d7101811072906015b01f72f8502f52e10060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f03020401980700200102080102024002011030020103c010020133b518080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a380602241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e01050401960700,463) else (0x1808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf010433e801045b33e6020402ab11070140050120010308023e030120010308043c030102a4180d0308340601338e180202338e0612030231f302b007071811060220010308010301b53393020402af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060120010201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e02014f3c26019a03112b1117090110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a2003022018020202a8021e1d0a0e0308080102bc1d020301e107070119050301e107111038050202bd10080729050201e1030c1504030d28080202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d9210e030302d92807090701990600,425))) else (if page<80 then (0x1fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c01031e6c01c00f111f210102020a0101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b3010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070102b20241050902120701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f9204001990400,422) else (if page<81 then (0x4d01fe0105040513122d090101e00502170128060101ff0504152022060102ea2102023e022003014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c060102b41c03080927060140010204200201100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c0328280d03070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040120010201fc03111140019b0600,437) else (0x2b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090102b81138030301c0012f010707060201c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c030120080202040438030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e030140041c030140100202020e0202040c1001a1040001e01f03020408300701018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f0405010e03020c100f05080401c03f0302040503018b01ff060308050201c11e2005050710070121171803024e01fd3f051305025b01f62eea370c641801a80f30090f0c021a02b118270404018b01c31c2011070901a008001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202080830019f0400,463)))) else (if page<85 then (if page<83 then (0x380810030140010308040c030140010210010202080201300e0202380103080802023801030806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e040434a30e01050616180807090201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020101fc03111037050102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc080403212001a40700,370) else (if page<84 then (0x2bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090502437c01b7092702070f080102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e020132cd01036f31e04003020838020230100202019d31e0020402bb010402ac370203019d3290020402e3070908040131f302b1020b01212007022e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f04190802028918070514050201e130be02e8030401cf29110303080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a0707070901010e09181908060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c0300f03020401a8070010010208010202400201202001a70300,433) else (0x1f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a17101010060102e3010402e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b1010402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e06012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c211b01a90600,399))) else (if page<87 then (if page<86 then (0x1a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c03212001ac0600,421) else (0x2ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202041c02020818200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb30070904010206080301020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b3020730ce01f1020c040402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a0b060206080a0f0820060101f00f0504191f060101f00f03061b050201f3010601f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f09031605035b32b101f00f091801021d09017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c091305030c0602040809100b040811080132ef0f050718040c0d0801030c0903090c140702030c090304141107025b34a1030c0c090c070d0c01b00b00,478)) else (if page<88 then (0x1f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a0a0601083802023e010302a607031502190208080101fe0105011b050301fe010e0a0905030501050c070320070201fe01061c021d060201fe01051c0719060201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917060302b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a0101380802020404020102f7010302f2040301b30400,476) else (0x1f72eac039003010202400301040103022020030102f520080e04013c0402010402020101fc0102110729060201fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f807030202013908012501f803040701020235090101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c9010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c01b80800,491))))) else (if page<95 then (if page<92 then (if page<90 then (0x1ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c010701f808090e0217060101fc0311130414060101ff040810040301fc03180414050201ff0c1c080c050131d101f8070817110801c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc03180414050201fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f85039001bb0300,467) else (if page<91 then (0x10020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e0208030110100202100e020218010308080202080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c02020818020210102001c10400,328) else (0x100103040818030101ff030910140501101002021c0410030101fc030309150f060120020e030102cb030309100302040b09012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac0718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120020601c90400,350))) else (if page<93 then (0x1801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f80601111001d60600080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b004031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041806016b01e01f0302040801d008000e0220030110010302081803011e0210030120040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042001cd0400,328) else (if page<94 then (0x2b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202100202040c02020808100301021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c0402011e0102020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120040202020204030133d001045b33ce18030302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a01d70700,372) else (0x35b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601022d34bd02025b01032d34bb020201e333e10202338901022d358b020334b101032d029132fa030302be010302ba0c0201e40400,298)))) else (if page<98 then (if page<96 then (0x1e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e302a1020035b8010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d02000288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f50400,289) else (if page<97 then (0x1c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c4010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ca010101c6010101c1010101be02c7020001d0010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001c602bf020035a0010101e2010101d9010101d6010101d1010101ce02b7020001e3010101e0010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea02a70200,282) else (0x34da0101019b01010197010101930101018f0101018c0101018702fd02000195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f10200019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001ad010101a9010101a602df020001bb010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d90200,280))) else (if page<100 then (if page<99 then (0x7901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019a01010195010101910101018e038f020001a40101019c01010197010101940101018f038d020001a8010101a4010101930389020001930101018f010101870381020034d801010199010101910101018d010101890101018602ff0200,276) else (0x6101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e03a70200,223)) else (if page<101 then (0x2d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d10200,216) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013103fb0200,275)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6528 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6528, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨6528,0xce8092c1fa0f206803341600a904c824411c087,18,0x86f104a27a852d094f12a827a65900bb01399314c6258c569897235440dc23c8502⟩,
⟨2633,0x6bc82f00790388124082037,5,0xd7f1b3829245de0ca9⟩,
⟨527,0x6f5f5e59a212586601700a004c82200f20680278134092005,2,0x1078c85⟩,
⟨527,0x1babd90ebcb58d9d012583c81e00d0054826412208703c81a0092041,36,0x19f2083c69b0f9f17b43cbc52499801448573c93690f9318c6288840000d27a66560bb0197016125900595103708f214089cc886311c26594cb4987432fe3eb45ef0ca9⟩,
⟨2633,0x6bcb58da3ecd1092c1fa0d106682a4140099048821c092047,22,0x13685d1312c36988cb0c4a20a8454469a953524684bd49540010001a192881b886311c26594cb48c5a⟩,
⟨6529,0x1bd7d3603000f207103401600a004d0248104074005,13,0x92a11d025045a2096a039826f85de0c0615d8606cc339874⟩,
⟨527,0xdd5ec875e5ac6ce803c81e00c0054826412208703c81a0092041,50,0x95398c711f8628c48411bb22a6080c9970ed41d781ac862c86c6159a174410a0d9c1b4c35fc5558f2f3302081067c8a49041a35a0107987430542f78cbf800d32b02bb0325197019526580584996532d25900595166f206e11e42811399⟩,
⟨6529,0x3755af20bc03800f20720388180092041,7,0x38807668ac417782bb06548c06⟩,
⟨6528,0x6f5b69db21d366740412140079034019a0c005482641220870388124082038,25,0x85a1d822d7810f89431f50660093698c6210000349e9976032e82c24b200b2a2cde40dc23c85022732218c47089be⟩,
⟨527,0x6bcb58d9d007903801800a904c821c0f20720340180092041,40,0x1f5025885248d3512d4083497a8d68330033e40ea181a304e6190c39987130de61d0cc089be180c3cb0746020f001a6560576197416126594cb49640165459bc65484790a042f045e10e94⟩,
⟨449,0x6c881c00c804c821c0f2068,31,0x65fc7961809180c06ac0e0898710da083c5e1196016123200cb2997032d238bc7470de61d203a500068e9e1c0c590059517601f0459bc7c08b6e⟩,
⟨527,0x3645ac7ce8092c1e20e1054826410e060,12,0x29cc4dc08978e5b2f6e4f4cb20176032ac655ccac1391⟩,
⟨2633,0x19d012583c81e20e105802a4132087,15,0x5c8cbc013b42764546ca8e9370225e4f4cb20176032ac655ccac1391⟩,
⟨3009,0x1babd6367401e20e106002a413209004381e4092041,32,0x21f4573cca38cdb2dfa30346070cf91a6c1cf8397873f01a213382568475001a2ca8cab995815d84e44bda8a4910e86594cb488e12cde5f60c0d997f⟩,
⟨3009,0x6eaf58c0f1070832015209904381e40d0049,53,0x3d8190a025c69b02040d64385878496eb19f23e94b2196512dfa5ddc7d68bde2b9e379487d994721f243fcc8e18c6314446c842a908025f62f04c1a197f001a4f4ccac176016dc4e4481d8b092c802ca8bd997b5149221d0cb2996911c23e08b378f81⟩,
⟨3010,0x6f5f58d9d012583c41c20a904c824010e0790340180092041,42,0x5ec170a2dfa3a00ca219161bca43e472315cf01ea334c6070fb219f234d469b0d680e5e1cfc06882c130365fc8bec000d15d84e44bda97bf149221d047084ad0696133823a995732b02ca8cb29969⟩,
⟨6528,0x6f5b643a6c12583f00f206802c0104060020,7,0x6068c39872f17ba30687c20aec⟩,
⟨6529,0x1bd6d90eb1b2ec24b07d03c41c20a9050026412008703c81a00c00580248104060020,24,0x2ede33e874015a42b9e6460c9690fa328c6514ca396fb2e005bf4bbb99802de633e40bf800d10e86594cb488e1⟩,
⟨6530,0x1af407981e40b2049,5,0xd7c19363260b9a1743⟩,
⟨3010,0x6b1b3a024b0788384152099048021c0f20680300160092041,16,0x330213382568bc208ea2ca8cab995827225ed4bdd8a4910e86594cb488e1⟩,
⟨6529,0x6b1839c10007f83c41c20da06682e81600a004d824411c088043818009c04d,7,0x34c068d170d2e1438e069a92fb⟩,
⟨532,0x37afb50d90ebd358c1ce08003fc1e20e607203841b40d606a03341740b0050026c12208e044021c0f2068030016009a049,16,0x1a1e1fa410a0d9c1d6c35f06258c4a00e008341988c8533020810006982a⟩,
⟨3343,0x7f82000ff07983c41c20cf,5,0x176a2e1a5c28bda17b5⟩,
⟨532,0x1bd7da86bd358c26612587f839c10007f83cc1e20e106d02e81600a0048823811008703c81a00c0049,13,0x21419a65bacb818d0f27a65cd0ba197932f365ed4bdd9982⟩,
⟨532,0x37afb50d7a6b184cc1e807983c41d20e106c83201780b0050024411c08804381e40d0049,44,0x41a316864292612e0634d8ba6979d2dc45bac67c96432ca25bf45ec02141f642f645ed98743054003474f0b6e2f665ed4bdf998231e663fcca3994d23644becbb00b0932ca65a4b200b2a1f044f4cb378f81⟩,
⟨6529,0x5f010007d03d01e409a03c,4,0x1a1c2cf059d0f57⟩,
⟨6531,0x10881f40e80680328134088024,2,0x3f38d12⟩,
⟨6532,0x108881410007f03e81e40e406803001680b0050027013409203e01c0084036005,14,0x36a8667189a2a9862c0eac330601c0199820d1eae612cc138204⟩,
⟨3330,0xbe033410007d03a014409a041,3,0x2fc86810d00⟩,
⟨3348,0x6d4364221110285f02800e6072033418008003e81e40e406803001680b004d024810406e005,20,0x33063ad80380c4b33080ccc1068d02148a1d1868a06542cde2bb07ab9875304e0810cc08b41⟩,
⟨3348,0x1b50d9089984222050be05001f40e6072030010007d03c81c80d006002d016009a04902080e806e005,18,0x5aa0c5218ac083464297031a6c2a3052296eb160c3450cc0966f16826200c3a9827⟩,
⟨6532,0x9fc2fc08003f81d808e03e,5,0xb5418a4315869b1703⟩,
⟨3384,0x13f85f829008003f81e40d0058024810406e005,9,0xb541a7634e010699841518291469b1703⟩,
⟨3348,0x6f5b6a02660ff03f01e60f107083000f206803001680b004902080e806e005,26,0x68797781f5c34e0b818cfa1a286068c13987a310061ccc38986f30dc2f747d40c1a1f0859bc7a697932f365ed4bdd97bf⟩,
⟨532,0x1b22078832015209904381e40d0049,65,0x104921ca475c93095352e065d34bce955d2dc45bacb2196512dfa5ddc68a02142354573c93690fb329a651cc7f98f321f243fcc8e18c6314446c842a908025f62f08cc1197c32fc2f0400693d316dc37b47031760273240ec584964016545eccbda8a16149221d0470939132ca65a410781c11f043a78b378f81⟩,
⟨532,0xd9103c41900a904c821c0f2068,9,0xc80042865a4107966f1f023a787c101c1⟩,
⟨3010,0x1b2207983c419009904381e40d0049,53,0x15a2298c64bcc8f91b225f64bb481b81f51f5c2c105ec8fad32f82f74cbf187132fe6018c04987703560c7c1a1098710dc2c24cb2996933045edcbdf97bb2f365e4c7a68f8400fc00349e9964016542db86f68e062ec059bc7c0939103823e0879e8214⟩,
⟨3348,0x6601c20d70500264110087,2,0x7ff13b4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨3384,0x347d9d00a003c81e20e106002641220870300104070029,34,0x47e06e5245e3ec88c98e3a283e6264c4b06b223541ae482b86df23864e1c7fc933027645c8468a18a21fc03f8497d92ed206e4f4ccac16402ec059bc9c89960⟩,
⟨6533,0x358d9d007903c41c20c0054026410e0790340180092041,38,0x6f281f51cac2c1060d0c0d181c33e4397873f095a11d494a8d38302e5f58c3a9805300e600cc0481ab130e21b8584996532d23e100068e062c802ca8b37995732b02bb09c88f3d⟩,
⟨6534,0xd916b1f3a00f207883841800b004c824410e060,42,0x85715742a5250ac917942e2ef0464c73e0e3a31ac507cc4c98960d6446a835c90e320ae1b7c99b172523863fe48e78d141ff44e1cc5119131fc03f8483993d332b059009c88e5b2ec059bc81b92fb⟩,
⟨6534,0x6c8b58f9d007903c41c20c004c824410e060,14,0x7ff18a21b4a4b8c6df9986206e59006f68e062722396cbb0166f⟩,
⟨501,0xd90e9b33a00c005402400f207203801a00b004902080c0010005,20,0x3ea2c106070fad0e5e6600c3b981730120c7c0d5886e1c0c2ca857604ad08ea655ccac166f⟩,
⟨6535,0x37adb2107e03000f206802c0104060020,10,0xc0d071f30e62d0460d0bdd1f503e105761974⟩,
⟨243,0xd9169b81e20c804c821c0f2049,58,0x1978c4615564e8c9c60d8d1aea6454c8c80f31cfa30347d90abc01ea61d0c1517f2330e65eccb68bde1cac5bcc67b996503ea05fc256898400ea11d4cc30ca31cb63d40cb619851784003474f0b2a32ae65605760b6e32de37b470317602cde3e049c881c11f043cf410a0ef6⟩,
⟨243,0x6c8b4dc0f1064026410e079,55,0xe06c68cf72710395873e942718343ec86b406b20e5e0b0402318172fac5f30c0298073006602406c006b095a11d4cc30e5b2f6e65b04c3886e32d231f864000f304283e100068e9e1654655ccac0aec16dc37b470317602cde3e04cb5196f2722070477b0f82⟩,
⟨501,0x10285c029008003901c40d00580268124060005,6,0x62c0eac12be25701060c87⟩,
⟨532,0x69b01f00f007303901b40d006402e81520a004d8244110087,6,0xb5d991c10aa420043188e1⟩,
⟨3010,0x364424b07c03cc1e00e106d03201740a90500264122087,26,0x80390642d765aa4c8f98e8315043e087d10f92b9e4bf097c021410c66594cb497b72f6a5e6cbc9974327a623849cc903b⟩,
⟨5000,0x1bd6d90eb1b3a00fc07903c01c20c0054826412208703c81a00b0041,36,0x20944bd867c8bc420a6437832f86df0d3e19985af0941303461e8cc00f57168261ccc3789be1f5030685ee8f2c32e83e1032a166f15d84e449cc886332ca65a4470997f⟩,
⟨3687,0x6c834d9a3eca4092c1f80f807903c01c20da06402e81520a004c824410e060,44,0x2cd2399c926133028924c3ca0113d42f204bf091792402d7656f0ae794b42982438c8cb1080315062d0c5098a03282647cc8c990e10ae47649368ffb21fe44209bf137122124ee4a5013d3273240ec43188e1⟩,
⟨5000,0x37adac607e03c81e00e106402a413209104381e40d0049,49,0xae230e035b4c31986112d2344c67c8d68235042009368ffb21fe442464d8c981bca26f87d4138818343cb0cba0e671f084f4c74f0e062ec06558cab995815d82db89c8939920762c24b200b2a1f0459bc7c0886332ca65a4470997f⟩,
⟨6533,0x22507903841b40b00548280132087,6,0xb9093b21a2843fcc51103b⟩,
⟨6536,0x34d817004001c40d00500278134074030,5,0x8e8121224b84b4896a⟩,
⟨6537,0x34d80c003c81c40d005a02c014009e04d0248104074005,13,0xd6d1b3808445660bbc304c61c0c319861331026f86030aec⟩,
⟨6538,0x3641a6cd1f65201fa0f807903841b40cc05d02a414009b04c824410e060,35,0x450cb9395cd27264f507441553245e56f0ae794b42982455c8cb18a4314064d442b91d924da44209bf137122124ee4a50139931505c0c7f51898330a40ec43188e1⟩,
⟨6537,0x1a6c06001e40e206802d014009e04d0248104074005,12,0x15c461c06b6986330c2326c64c1988331226f86030aec⟩,
⟨5000,0x1bd6d6303c81e00e106402a413209104381e40d0049,36,0x33143cb09c4197f1f083a78cab195732b02c24cc48cf908e0140869a8fea313040ec6b41080330a4e44b20176010c623849e9996532d22db85950e061f0459bc7c0800d⟩,
⟨2554,0x6f5f757a6c07e02c01520a004c821c0f206802d0134092041,17,0x9fa14482a1c7ad8d6b15ca2b881150c0d193632606f28fa917bc00345761874⟩,
⟨6539,0x6f5f6439fc13f092c3340f207803681980ba05802a4140099048821c0f807903801a00b00500278134092041,30,0xc6398a3254e419087c08fc2b9e24207cf91530fd23b345ed0ed41d783cbc0380c4b18b43d10198820d15924f4c5760204001a60a8c3a0f2c⟩,
⟨6540,0xdd5ed3b643a6c13f092c35017809b033016c0b0054822010e08003e01e40d0041,13,0x85a1d82271c76689db15c82a305228f9f1448573c57608e1⟩,
⟨6541,0x3643a6c11486a01e40f007482dc1600a904c823810e070,9,0xf252d68216813b915200200034470903b⟩,
⟨6539,0xdebec874d9a3eca409f849619a07903c01b40cc05d02a4140099048821c0f207003401800b40500278134092041,28,0x1e5e66307a20c0f1e903a207c515cf331a628c936910826fc4dc48848de533163eb44fd0f2c27a64e6481d886311c26580c099874⟩,
⟨3687,0xd6303c81e00e106402a413209104381e40d0049,38,0xcc50e6733164e20cc48cf91a6a5c0c6b404701fd44200c541898330a218c584996532d23e1000693d31d3c3818b200b2a2ec059bc7c0995632ae65605b713911f04238481d8502⟩,
⟨5000,0x1baad646b1f4d80f0067033018007903401680b00500248104074005,22,0x474090b125c3af06680c5803a808344b4896a304e6190c388abc137c65ec60c0f2a32da3e10576196c⟩,
⟨5000,0xd646b1f4d82290d403c019c0cc06002e81600a904c824410e07903401800b4058028012408203a,20,0x181e29287440a242b9e09dc62d020d30e860a85ef197f271049b45848010001a4e64cb61703⟩,
⟨2018,0x1baad916b1c1e007903401680a004f0268124082005,16,0xfc435d40c88211304e61c455e197b18303ca8cb68f8415d865b06518204⟩,
⟨2018,0x36440f006402a413209104381e40d0049,52,0x1932303c7d90ace1b3835d46161874305465fc3f1020419ee34cccb293881ad046c42380fea314662809548ffb22104dc48848ca31cb665b07338bc20a043e1000693d31d3c59005950aec16dc65bc6f68e062ec059bc7c0939103823e089cc903b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨3010,0x6c8b4d80f3078032015209904381e40d0049,54,0xb5d991c220e6458c8c8e802b9e5c286698c0f1f6435a069a8d360e5e0bd406880f530365fc8bec0cf932fe05fc1bb19822f6e5ed4bcd97931e9a3e1003f000d1d3c2bb06f68e062ec04e440e09295095a0d2c2670b2a2cde3e045b704750fc4655ccac0f82⟩,
⟨886,0x6eab4d80f006002400f2068024810404000a,5,0x75506ec3c747c21295⟩,
⟨1877,0x1ac6ce804702000ff07903841b40d0054826410e0600270130082011,11,0x64509db0e801c8c03d4b850cf91a6a0034cac1391⟩,
⟨1877,0x3645a6c078032015209904381e40d0049,44,0x1cfe396c7fd07552b9e336c6078c0e1f6435a069b072f05ea1cfc0688fad30365fc8bec073e32fe0dd85e104ce00fc003474f0b2a2ec02bb09c881c120764a542568b6e2cde3e041a584750fc4655ccac0f82⟩,
⟨239,0x3755ac7d3765d81e00c003c81a00b40580248104022005,9,0xabc01de136ccbd8c181e5465b47c20aec⟩,
⟨3010,0x358fa6e0bc05001e00c004001e40d005a02c0104040011,7,0x1cd426d8b441e522b3855e0aec⟩,
⟨93,0xd9169b81900a904c821c0f2049,38,0x6b4005d1c8c30187d90bc201ea33dc07e18743054606cbf9197f01de328c72d996932ca1d541a584ad08ea1f880068e9e1c0c5d80b378f8132ae65607c10b6e32de070477b00f3⟩,
⟨1877,0x1b50d7a05e01e60f003c81a009204101800a4048008,5,0xc0617b60c04cc10aec⟩,
⟨99,0x10285e029008003c81a00b405802480e0010005,6,0x6b68d9c00c62b386e28ae2⟩,
⟨99,0x8142f014804001e40d005a02480e0010005,5,0xd6d193632600318ae2⟩,
⟨99,0x6bd34d824b07803841b40ba054028013209104381e40d006002d012408203a,41,0xfe01b7e395c6d317271c7e014c6548fa81f5c3cb86f6197d1e503cb07990c0d181c30187d900630eaa65f0cbf1871305065fcc031807300660240d58342031a261c437007e001a4f4c5761037⟩,
⟨1877,0x67404960f207083601a00cd0580264122087,17,0x129727a84cd8c5698a6270e3fecc4b98961fc241b07f493d32c805d809c89037⟩,
⟨501,0xdeb6c8b4dd9d007803841800a804c824410e0790340180092041,58,0x69989532e0e3eb873e0e60322c6298c5298a2314038587ff0537040a04686ce0da51aea36fc3aa8cf703ea25dcc13986430e261bcc370abc137865ec60c0f2a32da65fc7c2000d27a62bb0cb790372f6e3d4072d8ca332e865b0cb4996500c64e446f6976016545900703166f⟩,
⟨2018,0x1b22d63892c2f014807802000f206802d0124082005,17,0x20e1f5e31545dd0d75159665b46ce0a251e5265ec5670dc514942af05760ca3⟩,
⟨99,0x6c8b4dd9d007803841800a804c824410e0790340180092041,35,0x35a01068e3e155636fc64c8fa91e52303c60c0c0d180c3ec83f11874305407d46518e5b32d865a4cb28063206e3e1000693d32c802ca85760ded1c0c5d80b379391⟩,
⟨501,0xd3603c01800a804801e40d004902080c0040005,7,0x6024cbf81ab06ec21b803f166f⟩,
⟨93,0x6c8b4dc0c804c821c0f2049,60,0x27a8494881b1377315662dc7fd10df27366464ae78e7d1cfe33ec6078fb219a234d85e100d101ea61d0c0d97f22fb033dccbf8bde02fe03bc6518e5b2f6e65a4cb281f5095a261023a929500c6017400693d31d3c3818b200b2a2ec059bc7c0995732b02db8cb7939103823bd87c100f3⟩,
⟨99,0xd916b1c2f817803e81e40e206802c813408201b,5,0xbc40d103d5c55a0aec⟩,
⟨239,0x1c407483301900c5,2,0xb521690⟩,
⟨501,0x6f5b6440f006402a413209104381e40d0048,83,0x2d784a092a70fe823f000c01ce040e04683440d8d1b8044487228fa800c60d2055e181a2f8c61c0c18187a30cc618cc310959137c30607950c8132fe3e10006865415d82db83250ded1c0c6580cba196c11c231706b41080314444206998fea07f246589368b0918fc65a8cb78b2a01de11c07fd903b0a0442c09cc910925525edcc7313712722070472d996919003a78bb016401f044f4cb378f81⟩,
⟨886,0xdd56b202e00f007083441900c004882000d0048,8,0x12ee26f87950c8118fc65a8cb48c80⟩,
⟨2018,0x6f5f757ac7d3609f84962290d403c81e00e906602c0152099047021c10007903801a009a041,13,0xebc150c08a87ab998c14486634794800d32d840ecc099874⟩,
⟨2018,0x37afac813f08a43500f207803841a20cc06402c0152099048821c100079034013c09a048,20,0x331026f83f1037616dc65a464010b024da4e645848c7e32d459005950f822cde3e046b41867⟩,
⟨501,0x36440f006402a413209104381e40d0048,48,0x2b9e3e7ccc68c18181a303860307e203ea34ccb818c5c1fd411c0840126d21604aa42810f8416dc2c2463f196a32de2ca8cb611091ff64e6481d98a331444420bdb93712722070472d996919003a78bb016401f044f4cb378f81⟩,
⟨2018,0x10285c010007f03901c40d004d01d00c002200a,4,0x72225a44af84ef⟩,
⟨913,0x8142e008003f81c80e206802800e806000a,3,0xe444b4896a⟩,
⟨2634,0x6f5b69db22d7a6a6f34423011088143341780b804701c20da06803341740a004d826410007903881a00c004101d00c0022005,26,0x7668ec1179e4c849970da52e4a4f50b8394411a6613c41c88fae1cf8398007a807e32de5edc7a80e5b32e865b0cb49919⟩,
⟨2634,0x1bd6da76c8b5e9a9bcd108c040a1990bc05c02380e106d03401740a004d826410007903881a00c004101d00c0022005,18,0x73f8fae1f501f882640cf7149401f8cb797b71ea0396ccba196c32d26284c5318a0⟩,
⟨2731,0x37adb22078032015209904381e40d0048,66,0x7218cf71f5024244870fae1e1223a01c88969019e35a052517d530c861c0bf69818302e6058c0a875718303c74640997f1f0801f80068ded1c0c3d40cba196c27326464ca398a1314c628088417b726e24e440e08e5b32d2320074f17602c804f4c25684ce08ea07d4cab995816543e08b378f8116dc31f8cb5196f⟩,
⟨3002,0x37af9fc11087f03c019a07f83f41e40e106c034419a0b8050026c1320870300104060011,6,0x47e00e92aac3c24721800d⟩,
⟨501,0x1b22078032015209904381e40d0048,62,0x35903b1284e3858740970425242ee8033806c058235a073f8c0f1f641cf8397875730365fc8bec0aab099c12b423a81f5314c6284c5019473232640c884137127323e1000693d332ae65605760b6e27220704cb617b71ea0396ccb48c801d3c5d80cb00b0918fc65a8cb7964016543e08b378f81⟩,
⟨2731,0x6d3b591a9b0e705c01c20d7068024410e08003881a009a030,10,0x696118f2e0e41587870d3312be2564cb61969⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨3002,0x21910483000fa079038815408203a018009c048005,9,0x8160a5206244a18b4115d8367008d181a⟩,
⟨3002,0x6f5b643a6cce805e42020f0070836019a0c0054025811008003c81c80e206802a8104030005,26,0x2950a450f083eb82d1977b1f502ee83ab87fa30346018c39987130de3e105761974130e2ca8b37818d10dc65fc6ce011a⟩,
⟨3164,0x1b4ed90e9b046021d07f83c81c20da06c035c1a00cd05d028013609604381e40ee060,14,0x5120a8724a43b509ea119120ba50709a68e602e7c62c8c530f5b⟩,
⟨3002,0x6f5b69db22d63e9b33a00f0070834019a0c0054026412208703c81a00c0041,49,0x106d232245589ea0ed414484a7876f8a8c2cdc3eb862e0ab017743984ca798ad314c6294c5118a131403ff82e88da51aea36fc3aa800d27a66560b200aec0c9437b470313912f6e3d4072d97602cde65d0cb610371e543060cbf8f84⟩,
⟨3225,0x369db21d36092c2f20a804001c40d004d02080e8070005,17,0x90b1d780f3447408201026019c4af831c0ff46190c03187130de261c0c6886e⟩,
⟨2206,0x3755b4ed916b1f4d817805402000fa07903881a00b404d02080e8036005,20,0x102e273c3fd0527300a0468c3d9879113c35d40318f5715683e10cb60987031a21b855e0aec⟩,
⟨3241,0x6f5b645ac7d3667403c01980bc03f41c20d0060026411008704001e40e20680300104060029,24,0x302a22644a08fae16885dec5e786f11cb0369436f8a241a283fe47fd0aec1bda38189c88e5b2ec059bccba196c⟩,
⟨3241,0xdeb6d3b645a9bd36674046017807e83841a00c004c824410e08003c81c40d00600268104060029,36,0xfca344475e18621dbe2aac55802071b3836946ba8dbf1f5c3f8473f98a219526464c7f93d32c802bb0cb78ded1c0c4e44bdb8e5b2ec059bccba196c32d206340069037⟩,
⟨3002,0x37adb4ed916a6f4d99d007803841a00c0054026412208703c81a00c0041,34,0x6d28dbf1a2846c8c528ca91f50227864c8cf71774003432a13d315d865bc6f68e062ec04e44584964032e865b04370987165459bc81b8f2a183065fccb48f84⟩,
⟨3241,0xbf053821c0ce04001fc0dc05902b814009e027010806c020006,7,0x9483330812082a2d306d50c53⟩,
⟨2206,0x37adb22078032013209104381e40d0048,78,0x5080b471eb606245580d7519526358c6818a01ff4437c4e78a241132350c7cb8b0410463ea03ab8f8a25f81fe844f0abc30341f74c0298752f9860d4c400c9930cc618cc308d332e0633dc1bb12f825ec35a05dd0c181e543204cbf8f840020195074f0e062ec02bb09c881c11ea065d0cb619691900261c5b70b2a1f0459bc7c0818d10dc07d463f196a32de00342811037⟩,
⟨3002,0x6f5f69db22d63e9b33a00f0070834019a0c004c824410e08003c81c40d006002080c004e00c,39,0x20442d188e82cdc0f4062e0e61329e629875e18a5314462804108ffe0ba22ac06d28d751b7e1d547c213d332b059005950aec0c9437b4703139132d85edc72d97602cde40dcc0d9874⟩,
⟨886,0x3755b22078032013209104381e40d0048,36,0x1d782080114095f19ee2ee81bb0c181e5432047c20e9e038265b0cb48c8030ce1fe8033830630122278576098716dc2ca87c1166f1f02063443701f518fc65a8cb7800d⟩,
⟨3002,0x1bd7dd5ed3b645ac7ce803841b00d0066830013209104382000f206802080c004e024,35,0x41b49ea1191253c62b4c530ed41f526284c500821030c3ff855806881b4a35d46df8755001a19509e996401bda5d809c8996c2f6e40dc4118abc30e83818b378aec⟩,
⟨3164,0xdebeeaf69db2107e02000f206802680e004e005,5,0xebc104208a85728fa9⟩,
⟨3225,0xdd5ec8b5e9ac7d3605e02800fd07083681a00c005d028013209104382000f2068030015c082030,20,0x144829147d78ff012826288bbd933016883f8471f0d8d156c36fc6c813d32cde2bb072d9037⟩,
⟨3002,0x6f5f757b22d4de9b33a00f00708340180099048821c10007903801a00c004402080c004e024,52,0x2a8823f050d0a2412101fa473e0a8e322c6358c680ebc2eca39fcc5118a01042398c7ff0ab01b3836786d28d751932317067b8bba1e563ca47c2000d27a62bb0cb78ded1c0c4e44cb617b71cb665a4bb0196016125900595166f206e606cc3a0823⟩,
⟨3225,0xdebeeaf645ac7ce803841a00cd060026412208704001e40d006002080c004e024,35,0x51109ea0e7c253c5bec7d48186322c62b4c53068831446284c500ace1ffc36706d28d751b7e1d54006865427a659005760ded1c0c4e44bdb8e5b2ec059bc81b9874⟩,
⟨3002,0x37afbabd916a6f4d99d007803841a00c004c824410e08003c81a00c004402080c004e024,13,0x8e8102607304af8cf719322ee80068b2a2cde65bccb49867⟩,
⟨3225,0x37afb4ed90e9b01b00ce0640298140099048821c100079034015c060029,24,0x31d05aa4951906d14481b7c4400ee00ccc3af04a08ecd16882ad86e006541f0461d0397966f1f022bb05b7181b⟩,
⟨3002,0x37afbabd916a6f4d80f006402a013209104382000f2068,69,0x9332acc23a0a5694c723222420768191d324a3a2076a0ebc3146628041108211eb60f607ff0ab00d1036946ba8c9918b82af079499881a665c0c67b92f825ec35a05dd0f840ca865bc6f68e0627220704cb617b71cb665a474f1760206e60d0c33987410461fe80338074060c6024576098716dc2ca87c1166f1f020634437000d⟩,
⟨3225,0xd916bd358e24b08003fc1fa0e106d03401740a004c824410e060,6,0x6d28dbf1c7e38f89e98e5b⟩,
⟨449,0x1b22078032013209104381e40d0048,52,0x12101fa476688e81d7820103ec8a251f3e5c0c67b92f825ec32647d48f29181e30346070c061f642ee81bb0074060c1fe8c04889e1d3c59005760ded1c0c5d809c881c132d865a4640098716dc2ca87c1166f1f02063443701f518fc65a8cb7800d⟩,
⟨93,0x3645a6e064026410e079,32,0xeae605ccbf98053012036025684750382261c43701f51ea065b0cb48c7e19000174079996a32de3e100068b2a2cde3e04cab99581f042bb05b70ef6⟩,
⟨243,0x6c8c4fc24b07e83301000790340160092041,9,0xa252dd829685df0ae215d861d0cbf9977⟩,
⟨449,0x1af4ca403c41b40ba05802a414009b04c81e40b2049,3,0x4dc0cc10de5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨449,0x6c8f58c0f106402a413209104381e40d0049,66,0x914121d291809b447e0f0921f043e4878115221be24203f48f562b9e3ac855696ec00e0312c62d0bbe01e60ccc1068acc038227e81020d352e0633e497c92f71ad0419c6f38bc1002000349e98e9e1c0c5d80cab195732b02bb05b7182a30e865fccbb9960206e4bb4584996532d25900595166f1f0211e42810f82⟩,
⟨501,0x1a6c12584a01500790248104074005,3,0x6ac4c3886e⟩,
⟨449,0x1b23d6303c419009904381e40d0049,55,0x38acc8311231e4064b0c9790062b485c34ae78faf19b630387d90d681f5a34d469b072f01dc0b0439f003501a213381a584ad08ea0704a740bc120764e640fa996016126594cb4800d1d3c5900595166f1f02655ccac0f8215d82db8bec1809303665fccbb8f3d⟩,
⟨886,0x1b23d7b6b1f4d80f305802a414009904001e4092041,3,0x292c6540a16⟩,
⟨886,0xd91eb1f4d99d012583c41600a004c821c1000790340180092041,15,0x2ae06510a4906ec2b88703195415d861d00fa980932fe65dc595000d⟩,
⟨1879,0xdd5e9b347c24b08003c41c20da05d02a4140099048821c0fc07c,19,0x5c0c7cf8d0f2dfa573cca6994721f246c884017b525f621589e9903725da23847d78fa9⟩,
⟨886,0x3647ac7d3667404960f104c824410e0790340180092041,26,0x5560ca20eae3ea47d78c0d181c3ec81bb12ed03ea2c240068e062c802ca8bb00aec301260a8c3a197f32ee40dc23c8502⟩,
⟨2206,0x3647ac7ce8092c1e20a904c824410e0790340180092041,34,0xb818d0f1f3e3ec0bbb8fad2dfa573c5df0bde329a651c87c8ca82f6a3d347f5908014924bec65592d327a6656070319542c805d80cbb8f3d206e11e42810376⟩,
⟨427,0x1a4012584a01e20b104881e4092005,3,0x6ac43109c4⟩,
⟨2554,0x1ac7ce8092c1c20d006682c013209104381e40b2049,4,0xeaa32a06f29954⟩,
⟨2554,0xdd5eb1f3a024b078838419a0b004c824410e0790340180092041,21,0x17b51c745bf4bbb8bde13f46264c4b04701fc062887f097602c804f4cca38feb25f640dc23c8502⟩,
⟨408,0x1b23d37674049619807e02a014009904402000f20680268124082005,18,0xcc083710424e6c5178eb2239e08a86f28ae51f522f78c048ae215d861d0cbf9977⟩,
⟨243,0x1b23d63e9bb3a024b11287f83c00f107083581a00cc054028013208804001e40d00600268124082005,17,0x17031a1e03cc5df0ca82e42395cbbb819815c46550bb00aec30e865fccbb98a2⟩,
⟨243,0x6c8f58fa6ece8092c1e20e104c824410e0790340180092041,44,0x287e512436f86b90d645ed4bda0fa42e42395c7d48faf181a30387d900f319ee27e8b9c8d14329a651cc510feb1fc03f8497d93d332b06550b201760206e11e4281196506ec22780d5980932fe65dcca9800d⟩,
⟨408,0xd91e74049610007e83c81e20d006682c0140091044021c0fc07c,17,0x149008de554cbc195292b3662587ce17001fd25900cab995832ee1408c978feb⟩,
⟨2554,0xda86c8c3e010007883b81a00b003c81a0088005,9,0x7e91d9a064c7610f092b345690cbf9977⟩,
⟨2733,0x6d43647ac8d4de74049610007f83f41e40f106802c0140091044021c0fc07c03c81a00b0049,17,0x20d1896321476a8d332f325c344fd020419ee0660c978feb001a60a8cbf9977⟩,
⟨243,0x3647ac7d3767404960f104c824410e0790340180092041,63,0x62b4c5092111fe048bca0b932e105c1ac848407e90d8c385875901e21b38312c03a00701ad2573c5128d3319ee083402e023a25fc4be497b81c01ad02ab46068c0e1f6465f05df0bbb15703d106510e2e1d1a3a4407981ab113c65941bb0479206e140800699581c0c2bb0cb09953301260a8cbf9977⟩,
⟨427,0x3647a9b07883841900b0054826410e07903901a0092011,18,0x2750bbe17bc32a0bdc8a4920764e6474f19542c805d807c1166f1f022db8cbb81c1⟩,
⟨570,0x37560f107083341800a004c82000f20680300104060020,10,0x5670de51688395838f872d15d8606cc3a197f⟩,
⟨886,0x34dc0f1070832013208703c81c8092031,18,0xd59965130813384e20b2a08ea03cc0e0805d1dec2db874f166f1f02655ccac0f82⟩,
⟨570,0x1a6e078838419009904382000f2049,35,0x32945670cf71688659411d00350e3e1cbc1bb0ae21f0800347030aec2fb0606cc3a197f32ee12b41a5847501e6070402e8ef616dc3a78b378f8132ae65609c88f82⟩,
⟨1258,0x1babce8092c2000f1070833416e0b0054826410e07c,6,0xca20fa721f243c05249391⟩,
⟨503,0x1babd37674049610007f83c41c20cd06402dc160099048021c0f80600260124082028,17,0xcef2f6a5e4c0fb996510dc13a800697d82fe465fc9dc1760276439587d49391⟩,
⟨503,0x1a6e078838419a0c804c821c0f2049,62,0x356002f0326611c759024f14d408146ce02371af621d06df81f72b9e289466d8d3601a20dd8cb500fc15984ed09d913b81bca39580080e0632a85d8057617d8305461d0256834b01c811d407981c11d3c59bc7c0995732b0003477b180932fe4e447c10fb21f5e30387d48c0d04742db8cbb805d⟩,
⟨257,0x3647ac7d36674049610007f83c41c20cc058026410e0790340124082011,23,0x652087c0d0f2b9e33400808ca82f7200d40688a49099c07d4006995416545f60c04997f32ee12b41a59391⟩,
⟨427,0x1b23d4d83c41c20c805802a413208703c81a0092011,6,0x7a681ab149259bc7c08f82⟩,
⟨257,0x34dc0f107083401900b004c821c0f2049,53,0xe161ca6463caf605d12b9e08649dc17392e143e7c67b8ccf1a6c00d401a0984035665940808f841c0c655059517600c945f60256834b01c811d407981c11d3c59bc7c0995732b0003477b180932fe4e447c10fb2181a3ebc607023a16dc65dc02e81f7⟩,
⟨257,0x1a6e07883841a00c804c821c0f2049,51,0x3858729918f2bd81744ae7821927705ce4b850f9f19ee333c69b1965006a034443a09c402023e1070319542ec01928bec04ad0696039023a80f303823a78b378f8132ae65600068ef6301265fc9c88f82181a3ebc607023a16dc65dc02e81f7⟩,
⟨52,0x3537a6e08803381980a8048012408203a0140080022005,5,0xccf006a00d04c2034b⟩,
⟨52,0xd3703c41c20c804c821c0f2049,42,0xa95910629985338ad901ab0068573c7cf99652e060b04b828d68020207dc6068c0e04744e44b200b2a2fb012b41a580e408ea03cc0e08e9e2cde3e04cab99581f04003477b0b6e301265fccbb805d⟩,
⟨257,0x1ac70bc05201fe0fd07883801600a904c821c0f20680300168092038,3,0x2ab081d8ca2⟩,
⟨427,0x44219e0cd03fc1e40da06782e816e0a004d826412a087,7,0x4950a1d105927a84cc099710df⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨427,0x1b50d91ebd358e2210e7067833419808003fc1fa0f207883681a00cf05d02dc14009b04c821c0f206802c0138070037,23,0x3b08a13172e15844f509fc0a8d28845ce89320d23208040d88658ff0035661d0cbf99771a6c4e6cb869943⟩,
⟨503,0x11084001fa0ec06d03641aa0cd050826c12004c,8,0x2aa633a4b2693de2d425cb8b981943⟩,
⟨503,0x6c8f58e2210ff07601dc0ec070036419e0cd064028412008703c81a0092030,50,0x6818471f32093cbb501e2040a3670b8415ec1b803634b5c81f71f0800409e984ad1bce5d805dd8bbe1f642894ae78cdb1a6c139402e034b01f811d4cab9958305465fccbb800d181c303455c0ca215d838b87030f821d3c2db8b378f81⟩,
⟨537,0x10e83fc1b00d706782dc12c087,2,0x86e95ec⟩,
⟨427,0x1a6e07883341900b004c821c0f2049,79,0xcbc6230aaa26345bdcb9b13301b4a5ca010c81f703566418ca418fa315662dcc52992b325864a8c9795a42e1a34cccb2898410dc04049e99640165461d007218091d22379cbb00bbe1ad065f07a20e8d1f64289486f95cf19b634d8272805c069603f023a80f332ae6560c15197f32ee00346070c0d15702bb07171700177632887030f822cde3e0401a0b6e0382017477b0e9e⟩,
⟨92,0x6c8f58e0e006002c40f2068030016809204101d0080022005,29,0xb0401a061d8c23824f03c408146ce0d691b7e27100080a2519b634d8272805c069603f0c15197f32ee30386068ab819442bb0717166f⟩,
⟨52,0x69b81e20c804c821c0f2049,36,0x32ca33dc43701ab020201705df00fc177632887170e9100680390256847501e607040068e9e1c0c2ca8b378f8132ae65607c10aec16dc3bd8c04982a30e865fccbb805d⟩,
⟨92,0x1ac609404401e00e106c032013208703c81c40d0049,29,0x12fa200e3f84c8f979b2f26473c87f93712552399c81d9399072807d4cb299691f0801f800693d32c802ca8bb0166f1f022db89c88f82⟩,
⟨208,0xd91eb201fc0ce06601e40e40710340140060005,9,0x2281d6433404b389601f5e619ccbf9977⟩,
⟨243,0x3647a6c03c81c40de0680268104074005,11,0x24c04740eb2039808a05710c0615d861d0cbf9977⟩,
⟨257,0x6c8f4d99d007903841800b004c824410e07903881a0092041,44,0x7a023a0759092e1a82334007983f912d446586b4107908e049b47f08ffb221266149cc89be03ea2c249e9964016545d80c04986715c461d0cbf99771bca32940f68c0615d80034703166f1f084e442811037⟩,
⟨427,0x33a024b07903841b00cd0580264122087,2,0x3aa92f6⟩,
⟨449,0x1b2310601e40e20680268104074005,15,0x257c498091f07143ac80e6022800fc619c5710c0615d861d0cbf9977⟩,
⟨257,0x36479d007903841800b004c824410e07903881a0092041,22,0x67b9965035604046f28ca51f0807046b78c981c0c326c0f68ae2180c2bb0c3a197f32ee2ca8b37800d⟩,
⟨503,0x36460fc04001fc0f20710340124070005,6,0x760022015ca3ea4cbf9977⟩,
⟨503,0x6d43647a9bd3767404960e1054026412208703f81e40e20680300124082030,45,0x5a321be1be441b86df14c6510470f8e7c32325bec83281f71a66254c9e996402ec01928c0d9867310a06dcc048de5272240dc97b0cf7038235bc64c0c9b15c461d0cbf9977165432940f68c0615d800347030f84⟩,
⟨567,0x1b23d3767401fe0fc0708300150099048821c0f20710340124082030,26,0xc5918a021203fe436f88370ccc28bc4a182200e563ea432a181b036e6024cbf99771bca07b46030aec2cde00349c89037⟩,
⟨257,0x6c8f4dd9d00790384180099048821c0f20710340180092041,41,0xe7d32325becbbd9065046e3ebc0fb92f619ee65949548863138804049e996402ec006dcc048de5194a3e100e08d6f1930381864d81ed165459bc006939132f83d105710c0615d861d0cbf9977⟩,
⟨503,0xdebe9bb3a021106001e40e20680248104022005,14,0x482038b0e6a033c26d84e7095a01f8595166f2fb0606cc338c06⟩,
⟨92,0x69b81c20c804c821c0f2049,32,0x1950040402e0e9e32a85f60c048de508ea07dc6b80c981c0c326c0f6966f15c4301857618741e5a00d0cbf997700ba3bd85b70f81001a655ccac0f82⟩,
⟨52,0x34dc0c804c821c0f2049,50,0x8d4126d1ff644249cc886303ea2c24cb28cf932d266086510de700b840dc23c847503ee07046b80d6f193632606f28ae203da06dc6030f2d0068003474f0e062c802ca8bb0166f1f02655ccac0f8215d82db877b180930e865fccbb805d⟩,
⟨92,0x1b23d3668f83e01e807983c41a00c8058028013208003c81a00b0041,12,0x2b4453187d78a1615a029685ef0f8415d865dcbc9979b⟩,
⟨92,0xd91e9b044a1f007983c41a00c8058028013208804382000f2068,28,0x11d020103728a240dbe437c3fd098710dc3fe48e190ff1bca01705760b6e3012606ccbf997731446470584964016543e08b378f81⟩,
⟨92,0xd91e9b01e60f10708320160099048821c0f2068,29,0x15a2298c3ea47d78757181a30387d9005c2f365e4c7c20b6e32ee64707f0976027a664bc7f5903725f64e44584964016543e08b378f81⟩,
⟨92,0x6c8c1e20e106402c013209104381e40d0048,27,0x215869c005c161231f8cb517391a2862887f093d31d3c6550b200b2a2ec059bc7c08aec16dc606ccbf997727223e0881b92fb⟩,
⟨92,0x36460f1070832013209104381e40d0048,17,0x173932d4345063f18a216124b8c976805c206e6550b200b2a2cde3e049c88f82⟩,
⟨257,0x6eaf4d99a208003f41e60f107603841b40d006683201740b0050026c0fc07c0300104022005,30,0x9ea123c244a5124a9816e51d003e70b488d0f323064b4c7b98e3329063bcc559946328a6510ca119472dfa03d4bf9197f2e685e4cbda8faf⟩,
⟨493,0x1babce8092c2000ff07e83cc1e20ec070833015209904801f0082005,20,0x329050fcca114492ec61b7c06a06b90d821ac87d197f232fe4e44256847532ae6560bda17b5⟩,
⟨257,0x6eaf4d80f10708320160099048021c0f2028,33,0x1012de607b47d780ee181a303852487300e7c1cbccb0086e099c2c2400693d31d3c5900595176015d8606ccbf9391095a11d4cab995816dc59bc7c08f82⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨131,0xd3703c41c20c8058026410e079,54,0x4186c10d3e03187318ffe06ae0064103818c012233e072b07300e7c261008d0d9e14924ee0b9c8d822f7265a863f010127a63a7870319542c802ca8bb00aec2fe4606c9c884ad2cde3e04072047500b800d0cab99581f04003477b0b6e301265fccbb805d⟩,
⟨198,0xd91ea774dd9d0078838418009904382000f20680300104060011,40,0x21922098731932e0dd0031835006b20d3e241005d87370e3e2af47c213d332b0590059517f230363cf49c880e4001a6024cbf873e0e6012b457619772f724ee0bb00d9e1b0465a8703166f⟩,
⟨257,0x1bd7d64e9bb3a00c004c82401120870268104070028,16,0x318006481d83572fe4606c08d009108ea655ccac0207001a3608703166f⟩,
⟨92,0x69b81e20e1064026410e079,50,0x35903b1284e385872601012e7c3ebc60700c6012233e072b05d102344ee0b9c8d8232d431f8398073e10e8271004180e4095a11d402e1391001a3a7870319542ec059bc7c0995732b03e085760b6e1dec1928bf9180932fe65dc02e8034⟩,
⟨131,0xd7a6b1f4d99d012586602f013604c824410e08003c81a00b2041,19,0x15944ed86f1144836b055b06df0b264e6c6d28ff92386473c7ff0aec206e11e42810de5⟩,
⟨198,0x36460fc04001e40e406802680e004e005,7,0x3ac8410822a15ca3ea4cbf9977⟩,
⟨257,0xd91eb1f4d810007f03f41e20e006b032013209104382000f2068,57,0x108f16c84f505120941261a15ac5a213301b5436b055b058f2e025ca06d2981b130e4dc06f28e8d32ac655ccac18a131646298c8798a025ee4be47f098a201062ae05760e2e1bce3a787031874302665fccbb8b6e08f2140881b976025da2c2459516401f044f4cb378f81⟩,
⟨396,0xda86c8f5e9ac7cd1092c43a0fe07003601ae0ce04c824410e08003c81a0070027,15,0x4d0883691911daa20847ad8ab01b1a1744b96864a30e865fccbb8823⟩,
⟨257,0x6c8f58fa6c07f03f41e20e0064026412208704001e40d004f,57,0x125a20a82d9048d894110242d10b8e8daa18a62ad80808da50318606cc1d197c1e88208c3fd1809130e4dc06f28e8d32ac655ccac18a01ad04be47f098a201062ae05760e2e1bce3a787031874302665fccbb8b6e08f2140881b976025da2c2459516401f044f4cb378f81⟩,
⟨257,0xd91ea6f4d80f1070032013209104382000f2068,51,0x3ac843f08802b9e289497f0101018c34cc67b92f925ee3f84c5100830ff4261c43713701bca2ae000693d332ac655ccac0aec16dc6024c09987432fe65dc7488de72ec038187170e8d1d3c65a481b92ed16125900595166f1f0211e42810f82⟩,
⟨396,0x36a1b23d36674049610007f83f41e40f1068028012208804381e40d0041,23,0x1f5c48d8ed52af05e644fd0074060c06344c3886e325e537c7f5800d15d86024cbf997725da2c24b200b2a⟩,
⟨493,0xd91ebd358f94807903c41b40ba05b82c01520a004d8264122087,7,0x419880390f826e0548081b939b⟩,
⟨257,0x6c8f537a6c0788380190099048821c0f2068,46,0x47409041008073c3fd098710dc07b4ae78a2525fc06307d48faf181a30387d9010108f24bb481b8502001a4f4ccab195732b02db8c04997f32ee379cbb00e0632f83d107170e8d1d3c65a4584964016543e08b378f81⟩,
⟨92,0x34dc0f1064026410e079,36,0x3344028a90103b273221d008400e408ea04045848c7e32d43a347170e9100b83e100068e9e2c802ca8b378f8132ae65607c10b6e1dec6024cbf997700ba65a46400034⟩,
⟨257,0x3647ac8d4de9b01c20d104881e40e206802080e8060005,9,0xf319ee25a897b0d6830ce65fccbb8c06⟩,
⟨396,0x1b23d4de9b01e60f00708320160099048821c0f2068,39,0x23a040206e514481b7c9cd8ff9239e379445187fa10dc628810a0fe102025ee4bcd97931f0800349e9964016545d80b378aec3012606ccbf9977180c2db89c88f82206e26f87968f81⟩,
⟨410,0xd91ea6f4d99d012588901c20b004c824410e07903881a0082030,32,0x121623a075d892e1db6333c55800f31b0425a44b501011ad041e42380fe1313000349e98e062c802ca8bb00aec30ce61d0cbf9977180c4e442811037⟩,
⟨243,0x3647a6c03c81c40d004d02080e8060005,6,0x4af80f330ce65fccbb8c06⟩,
⟨257,0xd91ea6f4d80f00708320160099048821c0f2068,23,0x1d549d90cf702025c84b9c8d14314406680c619542ec04e4481b80f3137c3cb45b70b2a1f0459bc7c0800d⟩,
⟨257,0x6c8f4d80f0070832013209104381e40d0048,50,0x40514270d641b044a0881111d0242c3f48fa91d6406184108d911560367003a05b51bca0c1845187d4031a218c6df810132c026f8584800d1d3c6560703164016543e08b378f810c946024c0d8c8015c430187968aec16dc61d0cbf9977⟩,
⟨396,0x6eaf53b9d012583841b00b004c824410e07903881a00b8041,29,0xa251f3e2a1c76f8bc42e06091c67c107903560034c3f97b91b382ac06c10e0630e865fc6030aec3132628c68a173932d4655081b9391⟩,
⟨410,0x364608003c81dc0e40710340134060005,7,0x3b6c759095f0450619ccbf9977⟩,
⟨493,0x6eaf3a022110e88002020fc07c03d81e40f007083601ae0d4060028012c0870388104070030,16,0x24a8417436f934d0ccc2d90b9589432cdc1cac7d486542cde606ccbf98b2⟩,
⟨493,0x3757a9dce803c01c20d80680334180099048821c0f20710340180082030,41,0x144427a839f094f176503da388c7c213d32c805d807a217b915c436782e8864a32b03d6c5580d821c0c61d0cbf8c0615d86294c5318a0315a6284c8b194f31443450b9c996a32a859bc81b9391⟩,
⟨493,0x1babd4ee7401e00e106c0334180099048821c0f20710340180082030,2,0x97b01ed⟩,
⟨257,0x36460f0070832013209104381e40d0048,28,0x3da33e00cd09c403182ac03458d8232d4379463f0bd10202003432a0e9e1c0c3e08b378f8115c430187968aec16dc61d0cbf9977⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨257,0x34dc0e1064026410e079,60,0x12e6432441308e21f5e174499706e80df23d6cb9c86b20d3e2b90cb506c112082d1063f0de50e6e1c4c39587350eac136c5e104ad01d011d408093911f08003474f0e0632a82ca8cab995815d8654c7c1166f1f023bd83251809303661d0cbf997732d2320001a0c061e5a017002e8b6e⟩,
⟨396,0x6b23537a3e11206402e00da06682e81600a004d824411008704001c40d0030,9,0x92e123634cc4b5105425ea35a08d40fe1⟩,
⟨52,0x1a6e064026410e079,73,0x8e81022242c3f485a31d643ea441081860ba2364461e8ab01b381fe80c68da51ae84aa44318dbf03186264c5118a3010640dc23a8cf7095a1f440798756137c2c2463f0de532d42ae06f38e9102022b886030f2d00b865a4640003430e8619cc0d9813301265fccbb805d0c9400349e98e9e1c0c590059517602cde3e04cab99581f042bb05b70ef6⟩,
⟨68,0x1b22d37032010e079,25,0x341008831f8118196a028637b4cb7807e001a3a7870317601dec1eacb378b6e32d2659432585db006865607c10f81⟩,
⟨92,0x33a00fd07883841b80da06b82e816009b044021c0c0010,7,0x38e497d977708f411d4cab9958⟩,
⟨52,0xd37032010e079,44,0x1d22017070b17390a8065a8431007418fc1d3809b82d903ec5f9423a8bde32fe2f440589977008818e032581160f56176c01a0ef632a63e1000693d31d3c3818caa16402ec059bc7c0995732b03e085760b6e⟩,
⟨52,0x32010e079,39,0x40dc23a8e4c02065cf82e8811402342ef85de939127705ce46c10ca532de3ec82ed996a1780058c7478c7f1df43d38cb3803416dc655cbb019541c0c65607c10e9e2cde3e040068f84⟩,
⟨68,0xf207883601600a90500264122086,7,0x547c9500fd131903f40c500fcc⟩,
⟨92,0xd63892c1f808003c81a00b004902080c0052008,10,0xc03031c30e265ec5ee996d06482f78cb60aec⟩,
⟨93,0x1b22cdd03f41e20e10680280132086,18,0xa0214271cde39f472b977732ac3f48c8a0fcc1cb63a987e5966f274465a4cb28fd4⟩,
⟨92,0x6c8b4dc0f1070826412208603c81a0092041,40,0x6386024cbd8c1a32da01705ef005d06842618429004425f64b947c2195832ae65b057603a016524dcc9e9963f31523f3cbdb8e5b1d4c3f2c651996932ca3f50702966f274465587e9195c⟩,
⟨93,0x19ba12583c81b00a90500264122086,6,0x8e691fc27323f3ccab0fd2⟩,
⟨131,0x1b4ed6383c010007903401680b004902080c005200a,5,0x187330102af01c00aec⟩,
⟨131,0xd6383c010007903401680b004902080c005200a,11,0x1fd8567030830e86024cbf996d32f6020c5760342⟩,
⟨92,0x3645a6e070826412208603c81a0092041,35,0x60241c0197f1e5230606030083130c214802e805c1f086560cab83a016524dcc9e9963f31523f3cbdb8e5b1d4c3f2c651996932ca3f50702966f274465587e9195c⟩,
⟨131,0x34dc0c004302000f206802c00e0060020,16,0x32f62af0cb6987032fe605cc0d873332d265947ea0e052cde65587e9195c⟩,
⟨177,0x6c8b4dc24b04301a00b005002480c0040011,20,0x32f665b4150997f30525f60beb82c032d265947ea195832ae0e807028b2932ac3f48cae034b⟩,
⟨92,0xd9169b81c20c804c81e40d0041,40,0x19ee39842720d6801623ec804184cd08e81e8402e0ca318fc65a872d97b732de3f44cb499651fa86560cab8aec32b238145948ea626e63f2ccae13d32c7e59bc9d119561fa462a47e78034⟩,
⟨257,0xd9183c41c20da06c82e813208603c81a0092041,28,0x287e51249ea16fd1f4a5ed4bda0bbe2eee3eb4b910acc17bc4ed09d90de5328c65307e818a91f9e2bb09e9966f274461d0cbf9977⟩,
⟨259,0x6c8f4dc0e104c824410c0790340124082031,31,0x4f50938932e238610f408091ab23f83cb44c3099d13886258c500fcc32b0655c3250b2926e63f2ccae13d32c7e59bc9d119561fa462a47e78502⟩,
⟨396,0xd9183c41c20da06c03401740a004d82180f20680300160092041,17,0x13d42892509c73f0e7d177c5ddc5660bde32283f30c548fcf15d861d0cbf9977⟩,
⟨493,0x34dc12805402180f20680248104074030,15,0x239c14907ed00000c50184034203e42148cac195732ac3f4857603a0⟩,
⟨501,0x1b23cdd03c41c20ba054826412208603c81a0092041,20,0x195001740c6010125f665a4cb28fd41d4c37b870299561fa44dcc7e593d32cde4e88c548fcf⟩,
⟨503,0x3647af6d6383c01c20d904c81e4092041,11,0x36706bd8bbc179c4ed09d90de530e865fccbb8f2d⟩,
⟨259,0x1a6e070832013209103c81a0092041,40,0x2d765e6cbc992a000ba07dc0fa92d003da040c7c218c8323c3f40c500fcc32d265947ea195832ae2ca46f70e0526e63f2ccae13d32c7e59bc9d119561fa462a47e78034301265fccbb805c⟩,
⟨259,0xd37038419009904881e40d0041,57,0x90810ee239c67c087d252e3aeca02056326ae164c99b16231440573c8e191cd23960d5c18e898610a401749dc17392f7265a863f01031fa86280c560fcc32bc6560cab8aec1bdc38149b98fcb27a662a47e78b0a16526570b1f966f274465587e90034301265fccbb805c⟩,
⟨257,0x6c8f4dc0e104c82180f20680248104040011,38,0x6528cf7031813906b40e56058004041a58f8432ca3f507028ea626e63f2c9e9963f31523f3cbec073e1e5a301839984cd16526570cac195732ac3f48576166f2744606ccbf9977⟩,
⟨92,0x69b81c20c804c81e40d0041,55,0x151c1d883e20d62509c70b0cf81d023958b9f13b82e723608cb50c7e02023ebc7968c0e180c3ec8399873e099a11d03d0810330365fc8cbf997700b84dcc6f70ea616523814b1f8fcb27a659bc9d10fd432283f30c548fcf32b0655ccab0fd200682bb0cac995c⟩,
⟨257,0x1a6e07903a01740b805802a4110086,14,0xa5b17812a5e5238a4611dd23b63f44c640fd032b0655ccab0fd2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨259,0x1b22d37092c1c009904301e40d0041,35,0x61d0cbf8ade1e543ca4a8f810123f84e6423a0986099a27100418e9917fa1ec46e697b71d203f44cb499651fa86560cab8aec32b230a8b1f8e05165265587e9195c⟩,
⟨396,0x3b00f807983801b20c8,3,0x5ae4ba19734⟩,
⟨501,0x3647a6e07903c41740b805802a4110086,2,0x809520⟩,
⟨503,0x1a6e125832013209103c81a0082031,43,0x28809ab0a5a1b904f5099711c3087a2ff40c60e8d03ea47f09cc8f2d130c26744e20f84314064107e6196932ca3f50cac19570c944f4c7028b290206017028112a41f966570c548fcf2c7e65587e90034⟩,
⟨532,0x1b23d3703c81e20ba0548264122086,8,0x3ea47f09cc92e532b0655ccab0fd2⟩,
⟨567,0x35920e003c81a00b4041,2,0x5f48e91⟩,
⟨570,0x334824b0a003cc1c00c805c02a414007902080c0030010,11,0x10f035f818c1d1a3e10c820fcc32d265947ea0034⟩,
⟨591,0x6c8f58e0f0070036813207903401680b0041,9,0xab81d322fac7968acc15d861d0cbf9977⟩,
⟨503,0xd37092c19009904881e40d0041,33,0x23a04284e640f681f725481408c548fcf0c946564b1f8b293012606ccbf9977049e328863f196a046e040c70299561fa43f2ccae005c32d265947ea0034⟩,
⟨259,0x69b84960c804c81e40d0041,47,0x537c71b0d6817fa538c160073303da0d2c26684740f4207dc1278bbe17bc2b306510c7e32d408dcc3a181b30125f60cbf997702062ca4702963f1f9630a87e80fd132d265947ea195832ae65587e9003415d86564cae005c⟩,
⟨503,0x7903c416e0b00548264122086,6,0x8f1951f23f83f44c640fd0⟩,
⟨536,0x1b22d3709281c00a804c824410c0790340124082031,36,0xab20a3453b044830e800003628a2632fe08604c30c031f086560cab99561fa465b0576195c07404e7851297750f622ff474c8ca61d2065a4cb28fd40a044a944c8966f⟩,
⟨570,0x1ac707802000f207002c0124070037,5,0x187432fe289c795196c⟩,
⟨536,0x6c8b4dc24a070026412208603c81a0092041,28,0x301265fc1bc0218180621480fb92ac1f086560cab99561fa40e80b3795cf2f6e08e86530e9917fa3a40512977515d865a4cb28fd4⟩,
⟨776,0x1baad916b1c1c008003c81a009203801b808002200a,14,0x25102a130a4609ccbd987230e265b4514196c194c0d2c2730e90⟩,
⟨536,0x6c8b4dc0c804c81e40d0041,28,0x14ec1288c3a185432fe0c2023a0218194c31f85fe87b132d43a40cb78fd232d265947ea003415d80e80cac995c144a5dd4081805c⟩,
⟨776,0xd91e9b84940e004c824410c0790340124082031,39,0x514c3ba0b11146a26184d992a11bca29685260991133c1e087e898c831be3f40c500fcc32d265947ea195832ae65587e9195932b84e78cbb92a5255859bc7a20e361c5829345129775⟩,
⟨776,0x6c8f4dc24a070026412208603c81a0092041,25,0xa561e5a37940fb92a110a40de01840e36149a63207e818a01f980e8051295cf2eea6024c3a197f32ee4a94956166f⟩,
⟨776,0x69b819009904881e40d0041,36,0xd701b743588fc015322a286f28f2d14b43a645fe8e9132d431f818412ac254a3f50c6f8fd031403f30cab99561fa400d0cac995c2cde2894ae7977502060170cbb8218⟩,
⟨886,0x1b23d37099c1c00c104c82180f20680248104062011,43,0x1ac424713780dba51447e094f2162228d47900f2d14b4293026684d6132226783c109c41f9c6320c6f8fd032d265947ea195832ae65587e9195932b84e78ae7885206c06024cbf9977074038d85268a25⟩,
⟨1084,0xdbf6c8c3e00f107402c00f20720340160092041018008002200a,16,0xa2004d82b605600ccc19b0d682b462ef85ef17d8305465fccbb834b⟩,
⟨1096,0xd3703a01820bd05b82c0152086,9,0x14732ac4525cc640fd032b0655ccab0fd2⟩,
⟨1186,0xd3703c419009903c81a0092041,59,0xff014682840000197006006b10de24de036e94511f821120651043c0fa653c8574952015143e107e718c831be64b87e8195732ac65a4cb28fd415d84e78ae797f22fee21481b0180932fe65dc1d00f441c6c38b05268a2506ec11d01840fd232b2657010c17752cde040c02e0034⟩,
⟨886,0x69b819009903c81a0092041,66,0xb911393152c4d6490394532d124bfc49d0faf265c4de0b2a0a601c081ac46f289351498124c52b04e7180c3cb4251037632f83d107160e36149a3f3cc6f8fd031403f30cb499651fa86560cab995615d84e78b3795cf2fb0606cc3a085206c011d01840fd232b26570512977502060170c04997f32ee08601d00034⟩,
⟨92,0x34dc0c804c81e40d0041,47,0x1ae035886dd26f03f04a28844829e42ba45450f201e5a3a6474897b932d431f81bb085206c011d0184180932fe65dc10c15cf144a4e78bba966f02060170cac83a032b83e107e70fd43190637c7e8195732ac3f4801a0aec⟩,
⟨68,0x35920f107082a413209104301e4092041,23,0x292c7d90a1f0b8c37947d981f7008846ac96991fc32ac3f48c4b0fcc0c9465bcbdc8ea62cde4e8895312fb⟩,
⟨259,0x1ac90f003c41c20d005002640f20720340160092041,13,0x13b81cf0399472b9777177c2f78cbb996f27a63a98b3793a2⟩,
⟨68,0x6b241e20e104c824410c07903901a0092041,17,0xaff0cf83814652810300884bec7c219561fa464507e6065427a659bc9d112a6⟩,
⟨68,0x1a6f070826412208603c81a0092041,43,0x287c8e58a6723f838c84bc8aff1f52260833e06831c0a4ee05e00467180c3cb402212a60a0465587e918a032283f30cb499651fa83d38cbe196832ea61fccbf997732de65a8cb3865427a63a98b3793a2⟩,
⟨536,0xd3781a00b00500278134092008,11,0x3ae861a0c4b06660cd8c15197f32ee65bccb51967⟩,
⟨776,0xd3783c41c20a9050026410c0790340160092041,35,0x538c34b11e31c9a0d5c10c15cf2dd833e069a17032de65c146b40103177c2f787e898c81fa06280c8a0fcc1e9c65dc32a13d31d4c59bc9d1152032de5ee4cb51967⟩,
⟨886,0x1ac9d6383f81f008003d0178082037,8,0x14ca3ebcbdc9976310a65fccbb996f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1171,0xd4e83380bc0500250124022007,9,0x411050c0a5869a183a32fe65dccb7996a⟩,
⟨776,0x69bc1e20e1054828013208603c81a0092041,44,0x1cdc380072b8e6a2e0a124c00004e401f033e072b1777088e3ea433606830d1a1a18366068b194a37941840f841fa265587e919141f985ee4c1a187f32fe65dccb7996a32ce4f4c753039a0ca859bc9d10044⟩,
⟨776,0x34de0f107082a413208603c81a0092041,52,0x2e7c5c90b2e869627d83d6ca718acd08782ef87d90d9c1b3c13306528bc01b0411cc9eb1404164638009bc937d0fa20c20a900f841fa265587e9192e32983f40c548fcf15d83d38cb417b930e865fccbb996f32d4659c9e9839a0ca859bc9d10044⟩,
⟨1084,0x1500900430124014009,3,0x11501a1033f⟩,
⟨536,0xd3783c41c20d10340160092008,7,0x86067c0d342de65c146b41967⟩,
⟨1171,0x65dc1c20a805082640d0049,7,0x2bfca020b2326f24df4b3793a2⟩,
⟨259,0xd3787801e20e105002640f206802c0124082008,5,0x10304303d38cb51967⟩,
⟨259,0x1a6f078838413208603c81a0092041,20,0x10d422e87028ca50206124c21e03081f0865587e919141f9865a8cb3839a0ca859bc9d10044⟩,
⟨68,0xd37838413208603c81a0092041,57,0xa672ef6289472f8cd919f034d069b0b011604255426384e7098a195c2238fa913044ee0336067c0d061a3c70286cc1c082f006030f2d0206011075313d30ca859bc9d119561fa464507e618a91f9e65a4cb28fd41e9c65f0cb417d83036619cc3f997f32ee65bccb51967⟩,
⟨68,0xc804c81e40d0041,15,0x5dd432a0a250d0829345fe82371d1e0110cb7996a18fe659c02e0034⟩,
⟨92,0x3755a6e08003fc1fa0f106802e8152086,13,0xfc92a3e53907e8995832ae65587e917b732ee65a4cb28fd4⟩,
⟨259,0x34dc24b078838410c0790340124082019,37,0x1ed134001707d70d6817b40a84cbd996d32ee5ddcc391827300c65fc5ee17e32fc45f941768b291c0a58fc615195832ae65587e9197432d865a4cb28fd432b818ac1a083a0⟩,
⟨493,0x9281c2068,2,0x772966f⟩,
⟨259,0xd37038410c0790340124082019,26,0x399899d18303ca8c0c997f2fc65f941768103068218ac7c2196932ca3f50cac195715d80e8061505fc03da6570cab0fd2⟩,
⟨259,0x34dc0e106401e40d0041,46,0xa6f92fe10c4214823a059206800cf4318850405a261d0bf28faf1e5a2f78cbf8c0e180c1514cbb8abd1b045ee4cb7996a18fc18e00818b0a165238142fe163f03da3f447ea19561fa42bb01d005c900680110cac995c⟩,
⟨776,0x1a6e125838010c0790340124082019,26,0x3230bd51bda305ccbb987232fe5f8cbf282ed1f9638146150f8432b0655ccab0fd232d865a4cb28fd432b818ac1a083a0⟩,
⟨776,0x1a6e070036010c0790340124082019,16,0xf6217a414d02992fca65fc512829e2eea0c201a0862b32d265947ea03a0⟩,
⟨259,0x1a6e06401e40d0041,24,0x144a5dd452d0e050c7e2ff411b8e9132de65a863f030826dc040c2e4995c1f083f50cab0fd232083f3001a0044⟩,
⟨776,0xd6488c01fe0fd0788384152091,5,0x14df25a64beccb797b9⟩,
⟨1171,0x1a6f07f83f41e20e105d826c10c01b,11,0x5e14b2106962ca04fb89f613eb1fa265187e81777⟩,
⟨776,0x69bc1fe0fd078838415209804301a00b0049,17,0x21829be0d10a7183081fa43f407e8996f2f7265a8cb3839a09264f4c32a01ed⟩,
⟨1171,0x197706002a01360980340124036018,6,0x2ca86690cc22bfccac85da⟩,
⟨776,0x34de0f1070826010c0790340160092041,28,0x9760dc443504470cb20b8814c83410c46124c1840bbe177a3e10cab0fd21e9c5f94cbf997732de65a8cb393d318540e6832a01ed⟩,
⟨1171,0x6b272ee24b04c01e40b2049,8,0xb2a19b03660ca50c563e1032a13d3⟩,
⟨776,0xd37838413008603c81a0092041,18,0x2ca866c0d9818745e00c061e5a0c2024993d30ca807b47c219561fa465bccb51967⟩,
⟨68,0x6401e40d0041,16,0x2eea19505128684149a2ff411b8e8f061065bccb50c7f32ce040c0220034⟩,
⟨259,0xd376524130090034016009203a01b80a403200a,13,0x18062fc4180814d04ba0f9a11d0cac195732ac6564cae0341⟩,
⟨259,0x1a6e07883841900860340160092040,41,0x122f1f904f5093c9273233646ac97d81031f6e214851014f615f82e747e116802b5a637c7e8189631123f30c548fcf27a60e6832a163f1f962ca4a330bb732b817249d10bb232b0655ccab0fd2⟩,
⟨776,0x34dc12008c038419e0b704301600800380108078020008,24,0xb264954162944124d450e42a206dd088c62cc7e68ea628cc2edc2e493a217646560cab995608e83f48cac995c⟩,
⟨776,0x6c8b4dc0f007082a410c0790340160092040,65,0x1297282c154823302ca0e060c2014d15cf144a34cc67b8c931912321c23a02a109d83eb87d4197b30e85fecc1417e31e5465b4557062815a65a0c7d914561f845384a7b18df1fa062b07e6197432d858fccac8e051f965198cae061506820e6832a0bb70b924e885d9195832ae65587e9196f1ea065a4cb28fd4⟩,
⟨1186,0x1a6e07e03c015008604001e40e806802c012406e019,12,0x300c1808c3889b3159c22707c2196932ca3f5030a8852⟩,
⟨1221,0xd6383f81f80f004081e40d0037,5,0xf2a15163cd8cba196c⟩,
⟨1258,0x66e84960ff070830417e0ba0580244110086,20,0x1f724be08cb119b245e3f209ea1571287662587e618921f9a62a47e793d31f965198cab0fd2⟩,
⟨1186,0x69b81f80f007082a012208804301e40e806802c0124080037,22,0x5ce8fb209d4131425118df1fa065a4cb28fd42c7e5198cae05c927444ba45db8bb232b0655ccab0fd2⟩,
⟨570,0xd3703c015008604001e40e806802c012406e019,11,0x1808c0309b330e208e8567196932ca3f5030a8852⟩,
⟨1260,0x358e0fe07903c00f2070034015406e019,8,0xc6261d0547197f1e563ca87c2196c⟩,
⟨570,0x69b81e40f007082a012208804301e40d005802a8124080037,32,0x301218087d709b31e6813b011d04ea173a5a0825118df1fa065d0cb6196932ca3f50b1f946632b817249d108521b384ba45db8bb232b0655ccab0fd2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨570,0xd9169b81e00e1048822010c0790340160092040,50,0x150997b192860a0cb69402113818a056996831f64515857e15d21440289411d12e91f08637cca00fd032e865b09e98b2928cc18541a0839a0ca81724bdb8f5010a4360018413a217646560cab996932ca3f5070299561fa43f2ccae0bb7⟩,
⟨570,0x6c8b4dc0e106401e40d0049,33,0xf2a09ce65fc058874109741f3423a023a1f6e214818418891f9865a4cb299591652040c31c05c927442ec8cac19571fa83814cae19561fa42edc0220034⟩,
⟨776,0x69b84960fd0708304152086,11,0x5128a7098df1fa06560cab963f28cc65587e9195c⟩,
⟨259,0x34dc0e106401e40d0049,34,0x75907ef06340c184d9885206102b30c3a1809159665fc79699770474040c1a0839a0ca8185431c05c927442ec8cac19571fa83814cae19561fa400d05db8044⟩,
⟨570,0xd3704602000ff058028013008602c0100070014,21,0x340058a21482ca14f6173a2e6c7e718df1fa00e6832a0bb232b0655ccab0fd21f9665705db85c9⟩,
⟨259,0x1a6e07083200f2068,36,0xc0621c04e2023a1f5e3d6831898742fca65fc2a28ad432ee2af46c1196f32d431f808186380c2a1724a3313a21fa82ec8cac19572c7e3814cae19561fa400d05db8044⟩,
⟨1186,0x3645ac70a483f81f80e004001e40d005a02c0124040011,14,0x6cb8d75094636a0c2898721f5c3ea0c139828305465d0cb60e90⟩,
⟨98,0xd9169b81e20e0054826410c0790340160092040,58,0x6198cfa144a35d469b0a8a052e0a58cb6800032f60188199833605421288273044106ae2de4a8f8fd1328c6320c6f839a0ca85edc6f68e050f623a40cb499651fa819285c518a91f9e3ec8b4296862c5a2e24ad693d31f9c2ec8cac195732803f407e5995c2c7e2edccab0fd2⟩,
⟨98,0x6c8b4dc0f1070026410c0790340160092040,61,0x9200704239c75e07ed062c0bf01498a8c144a000064801b505420c70cbd9827300c65b4c38986e1f5c3ea05690abb06480d08450085200c458b4b4316851f642e247e719401fa065d0cb613d3073419507028fcb165265707480f5032d265947ea0f3d2b5a2ec8b1f8bb732b0655ccab0fd2⟩,
⟨437,0x6c8849610107883801b40c105d02180f206802d0160092019,27,0x289464803700bee5f8cc290fae1f5061c8c3a0abb2c5a5a18b428fb232803f40cba196c073419503d88e9032d265947ea0615⟩,
⟨662,0x1a6e08003c81e20c8054826010c040,20,0x1f6a4b180808b9b2a3e53d87e70fd131123f307e5995c2b5a2ec8b1f8bb732b0655ccab0fd2⟩,
⟨98,0xd9169b81e20c803c81a00b0049,66,0x57e15cf258c336069b0474190c322025d0b0405420c707ad197b0c8a2abc566996d30e4609cc3a997f2fc65f88bef97e505a20b482a28d9c1b00214814b01b5068218542e480622b5a637c7e8196c27a60e6832a0bb232b0655cb1f99591c0a3f2c594995c32ac3f485db80442f6e1ec4748196932ca3f500818034⟩,
⟨437,0xd3703fc1ec0a904c8218080036,26,0xa5a8a1b2ac45710b300b8831a83f405c518a91f9e4e785c494e117644f4cb1f8fcb32b82edc7e70a2032b0655ccab0fd2⟩,
⟨663,0xd3703c01c00a904c82180f20680308160092040,55,0x139823a0766254e1c00a5c86dd1da854e0a1c8edf28aa3ebcbb981b51eb628806e28a6b1f642e24a708f841f9c6320c6f8fd0329c3f309e9963f32b23f2ccae0bb70f622e28c548fcf273c2ec8cac195732ac3f487948e9930a861d0cbf93c432d865a4cb28fd4⟩,
⟨663,0x69b81e00e004c82180f20680308160092040,33,0xb8913883ec818e0342116c22804290297301265fc79493c41d323e107e7196c32d265947ea13d3073419505d9195832ae58fc70299561fa43f2ccae0bb7⟩,
⟨177,0x6c8b4dc24b07802180d006102c0124022008,21,0x182a32fe0a847950f2909a602c4273196932ca3f50cac1957073419507028b2932b865587e907b1⟩,
⟨804,0x3755b22d6383c010007903401840b405802480e0014008,8,0x30e460a055e02a1191865ec795196d⟩,
⟨804,0x3645af4d6383c010007903401840b4058024808003200a,8,0xb180b7cc3a17e532fe0c9030a8341⟩,
⟨98,0x6c8b4dc0c803c81a00b0049,42,0xbf2837032fe28807950afc1d2c3ec89748324258c11d005883410b920a5c03107b11bda3a40c6f8fd032d265947ea13d3073419505d9195832ae65647028fcb16526570cab0fd200682edc0220103⟩,
⟨177,0x1b23d3703c413208603c81a00b0040,46,0x5838b982994112076a997c2a3e3b7c7a208521e8e3ebc57b8aea11403714b430ad41f642e249cf0b8a1f083f387e898c831be3f40c548fcf27a63f2c594995c32ec61d0cbf99772b5a2ec8b1f8bb732b0655ccab0fd2⟩,
⟨663,0x69b823010007883801900a904c0218092040,25,0x37014401f447468ba617360a58a7b0fce32d265947ea039a0ca83f2ccae15ad176458fc5db995832ae65587e905c9⟩,
⟨570,0x1b23d3703801600a004c02180f206802c0100052008,37,0xa8e047418c42a28d691c6c1ec4174029a14402bf07c218df1fa065a4cb28fd427a60e6832a0e05165265705db99762fca61d0cbf997715a818542e48bb232b0655ccab0fd2⟩,
⟨663,0x69b81e20c803c81a00b0049,31,0x151034e82d105301f4411d0852052e2b501a086150b9202c4ad6839a0ca865705d9195832ae58fc5db804432ac3f4801a01032fca65fccbb8062⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨437,0xd91e9b81e00e0058026410c0790340160092040,64,0x98e26d423a11d9254e24c8a5c948c12303b54a9c156c1dbe51547d79773036a21487ad8af71140371453c8ad41f642e247c20fce3190637c7e8194e1f9865789e999591f962c28b1f8b2932b82edccbb187432fe65dc5c518a91f9e4e785d9195832ae65587e9197c1e884f0ccb499651fa838b074c8f2d⟩,
⟨437,0x6c8f4dc0f0070026410c0790340160092040,22,0x23a035d10e04ab04e201b5073419505d9195832ae58fccac8b2932b865587e90bb7301265fccbb8f2d⟩,
⟨804,0x19ba12584602000c105e02e016008602c00e0032008,13,0x2980dba1f44a1c0fc231be3f40cab99561fa40e6832a0fcb⟩,
⟨1186,0x3647a6e078030417208603900e0014008,11,0xa804d98852144053d8ae9195832ae65587e90f2d⟩,
⟨98,0x34dc0c803c81a00b0049,38,0x23a035d10e04ba44e20324094459505658acc15a80d0430a85c9036a3cb414b987430125f94cbf997700c40e6832a0bb232b0655cb1f995916526570cab0fd200682edc0220103⟩,
⟨177,0x34dc0f106401e40d0058,34,0x4290340052c0b4456a05450c2a1724058839a0ca82ec8cac19572f723608702995c32ac3f485db80440f623a4408197e532fe65dccb7996a18fc01887ea0034⟩,
⟨98,0x1a6e06401e40d0058,21,0x5da1d32190c79680b11d225ee4cb7996a18fc01887ea19591c0a6570cab0fd200682edc0220103⟩,
⟨98,0xd3703200f2068,17,0xe911b9665a863f0ca200c4040c702995c32ac3f48cb499651fa800d05db8044⟩,
⟨177,0x34df9a4ca483c41c20d1034016009200a,4,0x67e11d010c12fb⟩,
⟨177,0x3c41c20c804c81e40d0058,66,0x99a147425fe3b549ac951f29c63b7c5108af810823ebc6e28a7b15c222a0bbc0fb21c4402c46cf17391b0437b89b98afd16523f2c70299590b8c2ebc5d88ea627443f44c640fd0314064507e618a91f9e6578cac195732ac3f4801a13d3073419505db804418fe65f0cb417b930e865fccbb996f32d4659c031064a⟩,
⟨259,0x1a6fcdd092c1e20b005482180f20680308160092038,30,0x97f15cf08e8478c19f8357054835a0ad00fa91f5e3a6c55f8abd319064b87e8039a0ca865dccb799591c0a65587e9151f1fa25ee4cb51967⟩,
⟨437,0x69bf4819ba12584001e20b0054826410c07903401840b0049,26,0x15204f506ae11d08f181f7144228c4081951f1fa26320c970fd032bc6560cab839a0ca85ee4cb5196732b23814cab0fd2⟩,
⟨437,0x10007883201800b004c81e40d0058,40,0x2b485c34b800d341f523ebc6b00c881ad03a6c55f83841170228042081b5325c3f40cac19570734195063f997732de65a8cb38e8f016201887028afd175e2ca45d899561fa400d05db8044⟩,
⟨663,0xd3783c41800b104301e4092040,16,0x1082220c7e389c432b0655ccab0fd2176e6024cbf997732de65a8cb38bb1⟩,
⟨437,0x3c41900c004c81e40d0058,36,0x54813981a5847403ee210451088b814f63ec80da829715fa2ca47029959175e2ec4caf195832ae65587e90034073419505db804418fe65bcbdc996a32ce3a3c0588062⟩,
⟨804,0x1ac912584001f40f107403781820b004c82180f206803081680b0038,25,0x171b27345da8ad00fa91eb63ebc74d8acd157e2af4ca318df325c65307e818a91f9e5ee4c3a197f32ee65bc6ce0d82⟩,
⟨804,0x34df9bb12584001f40f106f03041600a904c82180f206803081680b0049,17,0x3570548478c6480a1f144a28c4192151f1fa263207e8039a0ca85ee4cb51967⟩,
⟨804,0x8003c41900b004c81e40d0058,34,0xb7d0d601f520e106f4086a06484ff49ff14011f9638105c495791f9c6518c6f8fd000684f4c1cd0654176e011063f997732de65a8cb38e8f016201889cf01b5⟩,
⟨1186,0x34de1010788380182079034016009201b,19,0x30e029f8d821f5e3ea42a50dc50d0a5a18b428ad41f6461d0cbf997732de65a8cb38e8f⟩,
⟨177,0x1e20c804c81e40d0058,23,0x3f2043508832ad45524a7289c4064812880da80b1006819505db804418fe6024cbf997732de65a8cb38062⟩,
⟨355,0x1e20c806001e40d0058,87,0x3c807e1959124ec2840aee140924a450e873c8a210a843a44a2286cf1ad03ebc14605930f621f4436e865904f23d687ad82c505a23ec816500002e7236706cf06310a8a19101a081630c2a2bf46f70d820bb42ca47e58e0532b20a5c5d78bb131a864b8ca60fd0321464507e618b31f9a65a4cb28fd432bc6560cab99561fa400d09e9839a0ca82edc0220f4e18fe5ee4bf2987432fe65dccb7996a32ce018879e80b1⟩,
⟨437,0x6b240fe07903401680b0038,9,0xf5a159a2af4c3a197f32ee65bc6ce0d82⟩,
⟨633,0x8003841b40c105c02c010c040,10,0x9f40b971f9c62a47e793d32af22edcc6f8fd0⟩,
⟨663,0x34df97712587803b010007c03c41c20db06402600d0058,11,0x860b87034126da4ff49ff05d827a60e6832a0c7f⟩,
⟨804,0x66e823010007f83841820b004c022010c05802a8124080038,18,0x3e682d109d44fb02a28341173a1768a33195932ac3f48c6f8fd027a60e6832a0bb7⟩,
⟨536,0x34de10007883841820b605802a013008804301e40d005a02c0124080038,26,0x3f60c360fde3ae810c0a6a0684287c43503241f5e36700da8d82325c3f401cd0654176e5f94c3a197f32ee65bccb51967⟩,
⟨483,0x8003c41c20c805801e40d0058,46,0x2a402fc058a0a4c1460000068416540f18a1f10d419b033e06cc1c0a08607db94f62ba42be013c82971f0865587e91889320864507e6003427a60e6832a0bb7008831fcbf2980932fe65dccb7996a32ce01880588163⟩,
⟨259,0x1a6fcdd092c1e20b0054826010c07903401840b0049,6,0x30a85da02066564cab0fd2⟩,
⟨536,0x34de0f105802a413008603c81a00c205a02c0124080038,23,0xd1015212fe29be32347d48faf1d362da855f8adf1fa43f387e8839a0ca85ee4cbb996f32d4659c0818bb7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨663,0x66ec2000e806403041600a904c01e40d0039,29,0xfb52562478c5cb8a1f0bb028c430a8fce1fa265587e918c831123f30c548fcf27a65ee4cb5196700c455e4a7b0bb70088637c7e80034⟩,
⟨259,0x8003c41900b005481e40d0058,32,0x191a1d8c74d8b6a0d1a1a303420218157e0a5c081951f1f9c3f4432a0bb7008831fcbdc985432fe65dccb7996a32ce02c40b187b11d1e078c0310034⟩,
⟨536,0x8c01e40b0055024808003200a,4,0x5a215141a08615⟩,
⟨536,0x8003c41900b003c81a00b4058,40,0x2b485c34b800d341ac032206b40faf1f520e1074e0de810d437a4cac85da04303608cab0fd2325c3f401cd0654176e011063f97e532fe65dccb7996a32ce02c43d88e8f03c6018801a0103⟩,
⟨177,0x4001e20c805801e40d0058,38,0x512829a068432342ca886a0ec63a6c74e066c0d983814346868c0d08086008187b11d1e078ccab0fd200684f4c1cd0654176e011063f97e530a865fccbb996f32d4659c03100b1⟩,
⟨259,0x1a6f08083c4182079034016009201b,2,0x2511680⟩,
⟨177,0xf106401e40d0058,22,0x4280fc8110655a8aa489c40162040c0b18f3d006819505db804418fe6024cbf997732de65a8cb38062⟩,
⟨259,0x34de100078026410c0790340160092040,37,0x357239a0a8c9cc8d6815f4388c9b985c616523f2c7028baf17624e887488e990c943f44c8a0fcc31523f3ccac195732ac3f489e9839a0ca82edccb417b91e5a65bccb51967⟩,
⟨355,0x34df9ba125826010c07903881a00b0049,32,0x19b6164869b02c51e6606d46438c890c62151432203410c2a0dcc6c105da1c0a6564cab0fd232d265947ea039a0ca85f94c3a197f32ee65bccb51967⟩,
⟨483,0x19bbcbb892c1b60c806082600e2058,10,0x281039508ce5004a2414251c084f4c1cd0654⟩,
⟨536,0x69bf37797712583e01e00c806082e4130058,16,0x6e626b02d48a821bee0e4050f94f62ba40e6832a0c7f1e5a65bccb51967⟩,
⟨536,0x2000c805801e40d0058,38,0x15303440ce64ac43e88e8f172e09e4abc821803c62ec40b181031f083f38cab0fd231be3f40c548fcf00684f4c1cd0654176e011063f985432fe65dc79680b132de65a8cb38062⟩,
⟨663,0x34de10104c82180f20710340160092040,38,0x1b18474136801748e68afa15f04dcc2e30b291f9665645670baf176237189d10e911d321928c548fcf32b0655ccab0fd227a60e6832a0bb72f7261d0cbf997732de65a8cb38fb2⟩,
⟨804,0x34de10107083040f2071034016009201b,18,0x3f58ec018703ea43448faf2d045a0c6e28fb230e865fccbb87f315a865bccb51967⟩,
⟨2,0x10106401e40d0058,45,0xfaf2d12313c7d4820d1c1c34340010759054c37b86c10764191819cc3d88e8f0648078c5d88163052e28946e28a7b1f6465587e90034073419505db804418fe60a8c2a187432fe65dc79680b132de65a8cb38062⟩,
⟨2,0x6401e40d0058,33,0x39527dc1a5034912d110de21a84260883176227100b182180206000879680b132ac3f4801a13d3073419505db804418fe6024cbf997732de65a8cb38062⟩,
⟨2,0x3200f2068,18,0x5d893a21c0a3a446528ca609260008cb50c7f32ce01885db80441f0865587e90034⟩,
⟨68,0x12583201200790248104022008,43,0x564c67b8e2509c82ff415d073e0e6613343d08c2a15d864b87e80f031d7632bc65697d8303665fccb6997b197c65b0cb499650ca84f4c7e38ef71e026560cab8fd41f082ca4cab0fd20068657077d0002⟩,
⟨68,0x4960c804c81e40b0049,51,0x1b3432c84a30e001d9427307b11f5e3ea47128fb22d0c5a149d10b891764011022091fc06ae04047e58fc72c7e4f4c32a0fce1e063bdc7808f841df06570c2a197f32da65ec65f196c32d265947ea064a1df86560cab99561fa400d077d0002⟩,
⟨68,0xc804c81e40b0049,53,0x48e099a1ac449e06dd26f03f0423a144c089007dc52695cf144a2ff43d897751c4a539460d8dc72cde2edc0220efc1f9c3f44c6418df1fa03c0c77b8f0132b0655ccab0fd21f083be0cac995c1df4606ccbf996d32f632f8cb6000232d265947ea0034⟩,
⟨98,0x24b06401e40b0049,45,0x2e60f6232e87d48e2515b458b4b4316852d003ec814b0c2a1f9658fcca00fd01dee3c047c20ef832b861d0cbf996d32f632f8cb6196932ca1854176834107406560cab8ef91fa865587e905c9008800d077d0002⟩,
⟨68,0x6401e40b0049,47,0x1ec474a877a29e450f0a2894160d3a1ac436e82e20532371c5db806229ec539417683410b920110cb6997b197c3f38c6418df1fa065b0cb499651e063bdc780995832ae65587e90f841df23f5001a03a032b2657077d0002⟩,
⟨98,0xd64892c19009003c8104022008,38,0x7d795a3181c35a039982ba0e7c13343d08c2a15d864b87e80f031e883d4877c17d8303665fccbb996f0ca84f4c7e38ef71e026560cab8fd41f082ca4cab0fd20068657077d0002⟩,
⟨98,0x1ac91258320132079,33,0xe2509f84e885c48bb200c411041ab821402023f2c7028fc72c7e4f4c7e70f031dee3c047c20ef81fa86570cb7864a1df86560cab99561fa400d077d0002⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨177,0x6402640f2058,51,0x123826686b112784de036e94511f8211d022401f729e4573c5128bfd0f625dd471294e51836371cb378bb700c43bf07e718c831be3f407818ef71e026560cab99561fa43e1077c195932b83be8001181b32fe65dccb7996a18fc01107ea0034⟩,
⟨259,0x24b06401e40b0041,56,0x2b263a44044836b0d8219642bf05730a7a288003a006723c600001ab850405140bb42fe0c2a1fa26320c970fd01e063be077c83a02fe465fccbb996f0c2a19509e98fc71dee3c04cac19571f0815146c10e0532ac3f48cae196a18fc01107ea05c9016200d077d0002⟩,
⟨259,0x12583200f2058,36,0x5a21ec41ab8e2502025a00a7b02961764040c2a28d821c0a3f1cb1f8f031dee3c04cac195732ac3f487c20ef81df26570cb50c7e00883f5030a85c9016200d077d0002⟩,
⟨355,0x19a412504001e20e8054826010c021,17,0x145129e4505874a87a50f621f447e719561fa46320c6f8fd0176e5394a7b166f⟩,
⟨68,0x3200f2058,39,0xd5c8f1829a2b9e2894bba877a02c653946e3966f02061724058997732de65a863f00441fa263207e80f031dee3c04cac195732ac3f487c20ef81df23f5001a03a032b2657077d0002⟩,
⟨98,0x92c190079,15,0x172431c00621c0a65587e9195c1df465a863f0ca7008800087ea0034⟩,
⟨177,0xdebe9b82000c105f02f01700b7058026410c08002080dc040011,17,0x4cd091c24f035893780dba51447e098df1fa06560cab99561fa46564cae181b⟩,
⟨259,0x320132079,51,0x1c5c26696862d0a28d40588474089007dca7915cf144a1ec4bba8e2518363f38c640fd032d265947818ef81e7a6564cae0efa1bb8606ccbf997732de65a863f0ca700882edca728f011fa83e10a7b166f00c43bdc001195832ae65587e90034⟩,
⟨2,0x190079,27,0x58c3bd16801d2218fc2e481032cde0188cb50c7e194e0110cac995c1e023bdc77d0f0300046560cab99561fa83f4801a0f84⟩,
⟨52,0x4001e20e105802a413208703c81a00b0041,16,0x28de2f7899e114922ae43948f9916f31dc53649cb903c27585b10a838002⟩,
⟨68,0x3755a6e12584001e20e106002a413208703c81a00b0041,54,0xc3a0acd330e2a1cb280ed42ef8650c8a998ea31d247188f990e0225a5c9481407cf13fc4fb834a06960d244fb09f58d9c1b3c5390cbd8d75041e5edccb699770ca84f4c81e0ea627585b105761507000427106df8e0325a6140c23d996932ca21d001a08e1⟩,
⟨98,0x69b84960f105882a4082021,7,0x1a78a720490092c12b4cae047b⟩,
⟨259,0x19d012583a01c20d006482b8158099,5,0x13892a564e44b2013ac⟩,
⟨355,0xd916b1c2f010007f83e81d00e106d034017c0a904c821c0f206802d01600ac038,15,0x4d2c7ad973e21c02b348968da51b3840a06f68d752f6e40f09d60002⟩,
⟨483,0x6c8f5edac708003f41e60e806c02ec15209b04c821c0f206802c0158070037,12,0x23ee44b4ca2194727da38580f10d7d2f66003481e0002⟩,
⟨52,0x1a6e12584001e20e106002a413208703c81a00b0041,48,0x2cb85e2cb9596502c8e650cca418ea31d247cc896902803c6058c7d78c0e1bdc27f860993ee0d2c4fb09f594e4020661d0c0d8bde32fe0110cb4996525a65330a6708741c0636fc01a150711c219509e9903c27585b100010aec⟩,
⟨68,0x4001e20e407083681a80c905d02c014009b04c824410e060,17,0x18a627a86258a0e169a21da390073e911431c662888398fe01fc240f09d616c4⟩,
⟨355,0x33a024b08003cc1e20e4070830016009904381e40d005802080c005200a,37,0x1918328c39f4b271427282e1ac802318172fac5f30cc39805300e600cc0484ad01b00cf823a80442f765ed4bd9973427a6003475313ac2d88000857616402ec04e44cab9958⟩,
⟨483,0x1baace8092c2000f107483841800b0054026410e079034016008200a,22,0x94a96dc23645e10b6c0163130e21b8584996532d25e189e9903c2d885b58b6a00022c802ca8bb01391⟩,
⟨527,0x6eaf34423008003f41e60e106c03401400600208080022005,10,0x36086b201a83e9473e994732325fc8cbf8fad⟩,
⟨532,0x1babd37674049610007983c41c80e106002c013208703c81a00b0041,39,0x3142768d362dd61b7cae790ed270a62941078cf732ca21b8256816308ea261002217b92f6a5cd01d013d3001a5b1001a164016545d80cab99582fb065fc72b0bde1d4c4e449d60002⟩,
⟨483,0x69bb3a024b08003c41d20e106002c013208703c81a00b0041,20,0x2e46395c88a9914314a5e00bbe16d804282f780f193912ec00e8075316c400685b58b6a0002⟩,
⟨536,0x1babcdd65dc49623008003fc1e60e106c034014007c,7,0x5010a248fa51cfc651cc8c8ea6⟩,
⟨663,0x1babd37674449610007983841a009904801e40d00580268104052005,36,0x1210080c76688e71d7020103ec8a20270a08607d78c0e101801d03ea03061652223023a93ac000406347d68bde159861d0576047801c86024cbf995c2f6e65a4cb2995f⟩,
⟨804,0x3757a6ece8892c2000f307203841a00cc058026410e0790340160082029,21,0x11ed2d3463b8c73107320f00a5c67b97b92e6840f09d6000232ca657c23c00e4301265fc006995c⟩,
⟨483,0x34dc24b08003c41d20e106002c013208703c81a00b0041,31,0x396088a9914314a5df0bc196d80648395844e847801c860245ef197f2f0c65a4cb2886c32be078cb6a16d632b8003475313ac2d8800085760034⟩,
⟨355,0x69bb3a024b08003cc1e20e106002c013208703c81a00b0041,20,0x32ca21b8cb481632f0c2610022021427222ca8b20000207404f4c75300342e685d70bc9979b⟩,
⟨355,0x34dc24b08003cc1e20e106002c013208703c81a00b0041,17,0x15902df60c905ef178632d26594436195f02c65ed4bcd97932d88000801a01e3⟩,
⟨532,0x33a024b08003c81d00e10680324132087,21,0x18ec1ca847cca0f90e527a839f48e190ed322c62acc52938920504e44bb0164027a640f075313ac⟩,
⟨804,0x3645ac712588c42000f107403841b40c90580280132087,22,0x9eb16eb2ede507cb7b159f1cfa39f8b9295cf3258645888a938527124f4c75313ac2d8862ac87698a5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨836,0x6eab4dc24b08003c41c20da06002c013208703c81a00b0041,46,0xb2819452f0c568480e0fae17b461c4cc39806301203609f593d608f04dcc2d613790fa20c9087698ab314a40a0cae13d30c94003481e13ac15d821b001a197432d865dccbd996d32d26594caf821402c6078cb620002⟩,
⟨867,0x7842000f207883a01b00d006482c0110087,10,0xbbf96a5231c56788c511f3325a63acc8b9916⟩,
⟨917,0x92c3c0100070836c1b00d0,4,0x2e1c4ff49ff13d3⟩,
⟨355,0x1a6e12584001e20e106002c013208703c81a00b0041,28,0x2808509c23a8e7d20e611e0072180921da2f78cbf98a5068840a01ca836310d808500b181e332b8003481e0ea627585b100010034⟩,
⟨483,0x375424b07983c41c20c005882640f206802c0104014005,38,0x67c8e56006e661cc03980901b00cf825684751af84bb46f6995716120634b200e0632b02c9843a195f32ca65a4cb6946f32ee3a989d6000215d827106df97342eb85d0cbdd97be⟩,
⟨836,0xdd5e68846010007e83cc1e20e106482e81620a004c821c0c0041,17,0x20f0f3e11d497191141f4a5a68ca398e6001a5b10b9a17931f5a655c72b13ac⟩,
⟨836,0x1babce8092c2000fd07983c41c20c9058826410e041,21,0x121227a84cd891610ed1fe44b90c4818b1315662941a20e5627225900cac13d320783a989d6175c⟩,
⟨663,0x1a6e12584001e60f1070830013208703c81a00b0041,49,0x15b82ca25978ca3994d20d21a489f613eb25b84b947d78297181c33dc4060e562f6e11e0cb487d401c80634cb2886c32be0d10c048bde32fe078cbdc97b52f685ecc7a6995c074019509e9800d1d4c4eb0b62000215d800d04e20163⟩,
⟨1171,0x6eab3a024b08003c81e20e106482c4132087,10,0x94a96dc25c85e10b6c16d42dac0850b2016c4⟩,
⟨1186,0x3645ac7cdd092c2000f207883a01c20c9050026410e056,17,0xe011bda507c6d297251cfa0e5488a90ed322c62949c48e3c20783a989d616c4⟩,
⟨355,0x1baad37092c2000f1070830013208703c81a00b0041,61,0x2af18b6026c018853b0cac1ab00230fad302e00dcc1f97d6308e5f98be6198730106014c0398043006602408d0d9c067c03606ba8b24280811e06ff92a626f24df43e884a22db865b4cb61969031a6594436195f092665dc662000232b80e8032a0f3d001a3a985760034138836fc0b18297⟩,
⟨1187,0x33a024b08003f41e40f10708324132087,15,0x395072b91c3322e6294bbf96d82da85b5810a139120783a989d616c4⟩,
⟨1258,0x358e10007e83c81e20e907083681920a004c821c0e4060,11,0x396088a9917314a5dfcb6c0f142da85b5879e96c4⟩,
⟨52,0xd37092c2000f1070830013208703c81a00b0041,36,0x31d247ccb8f90e51cae44548e19916314a4e2471e04ea113a11e0cb480e432ca21b0caf84a3159861d0c048bde32fe058c14b803415d86570006903c1d4c4eb0b620002⟩,
⟨355,0x1a6e12584001e60f1070830016009904381e40d0040,28,0x239e401c9cc950710da06d802213d3001a40f075313ac00045900bb01391176465805d99734301265fcbc3179332d265945db179b⟩,
⟨355,0xd37092c2000f3078838418009904381e40d0040,14,0xdb12ed1084058cc04997f2f0c5e6cbc9800d176665a4cb28bb6⟩,
⟨52,0x69b8496100078838418009904381e40d0058,31,0x6d8c04998632fe5e0cbc316d42dac21b410a0b8702c66558cab996932c04e44bb0164032b065945d98bb2176c00d09e9800d1d4c4eb0b620002⟩,
⟨663,0x69b33f82090a004a01800a803f81f40e806802080e8070005,8,0xd814a41830938031a261c4368b41⟩,
⟨483,0x4960fe07e03cc1e20e1060026410e079034016008200a,35,0x473c80393992a0e0a5ccb00b091eae2ca8b20181a300c3ea0caf987330e261bcc3a196517b265a45ec01e328de5edcbdf800d20784eb00010aec32ee65f0cbf0bde⟩,
⟨663,0x37540f207883a41c20c90580280132087,9,0x12952db841ccbc216d82da85b589d616c4⟩,
⟨1260,0x1a6ece8092c1e20e106002c013208703c81a00b0041,38,0x350181b0d72661c36f84ad21da261023a9295270a62947f0902827120a5c5248f8427a63cf481e13ac2d8800087d90aec17bc078cbbc177700680e80b200b2a2ec04e44cab9958⟩,
⟨1260,0xd3767404960f1070830013208703c81a00b0041,35,0x1a80c0d86b9330e1b7c25690ed08ea4a549c298a525c640a09c495b7138813b0cab93912ec05900cac0f841e7a40f09d616c400043ec857601e32ef05ddc01a03a0⟩,
⟨1346,0x1baad37674449614007883a01c20c906002c014009904381fc0fa041,20,0x12702230510086c20e64e149cb902a1cc864589c493d320783a989d616c432d865a4cb2995f⟩,
⟨1379,0x37ada6ece885001f80e1060028413208003c81a00b0041,11,0x13343a4998708f01f44cae0aec32d865a4cb2995f⟩,
⟨483,0x69b84960f1070830013208703c81a00b0041,41,0x1385144040a849c0e64138864582a113890ac660687d4187330e82f685ec16db1e8a65b0cbd99691e866594571995f09d8078c5ef0aec1f080e809e9903c1d4c4eb0b6200021f645ddcbbc0034⟩,
⟨1260,0x1ac7d1f03f01e608003c81a00b0040,11,0x21b45d308a014462b4853d97862f6e5e6cbc99960⟩,
⟨52,0x34dc24b078838418009904381e40d0058,40,0x1134288c0db197b270a6618cb6902a32ee2b48450086d170e13b0cab196c32ae65a4cb013912ec05900cac196517662ec85db01e32ef05ddc7d900342d884eb07530f8427a6003481e0002⟩,
⟨483,0x1baa12583cc1e20e003c81a00b0041,31,0x4abc23a8987099c1cbcc0d187317b637b4cab879616545900703195832be6594cb48e8e32f851bc60b196d32ee65f87c2000227a62bb0bae17be⟩,
⟨1260,0x37afb2303c81c80d005801e00e006e030014809c048014,8,0x102e14985610ecd1d641f64c049874⟩,
⟨1346,0x69b036c0f3053026410e036,6,0x50710df27362890bda15c6⟩,
⟨1379,0xce8092c1e60f107483801800b0050026410e07903401800b0041,46,0x3c284ec0e281508c69194d328e01b040608231fc23fac18307fa031a11d44c3886e16120420cb299691bcc3a347c213d3001a40f05760f4d2eb85eccbda17b52f746024cbf81e31c0c5900595195732b05b18a838002⟩,
⟨1379,0x67404960f307883a41c00c0058028013208703c81a00b0041,24,0x1d7036c86be996932ca261c38f8ecd16882abc5670dc50f2c2ff42b1950700042bb0c0d987432fe078ccaa0b2a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨1478,0x3757a6cce807f83f80f307883801920c005d02c01520a004d8264082038,10,0x23a84df255e2858bae17b32f685ed4cab9958⟩,
⟨1478,0x67404960f307883801800b0054828013208703c81a00b0041,31,0x36c87590d7d1d9a2abc5670dc517fa3a34cb493ab32ca1718ca69947239e4408803939927a640f00010aec1e9a5d70c3a197f03c66550b200563⟩,
⟨1538,0x1a6cce8092c1e60f107403801800b0054028011008703c81a00b0041,30,0xad10faf325e30387f592f1101811d46f307fa01c822ec4c3886e161200080068f4d2eb85ee85ef1809303665fc0f18e062c802ca8cab9958⟩,
⟨1576,0x1af6d6385e01e60e003c81a00b0041,12,0x1b643ac86be8ecd155e2b386e28bfd2f6e3a345760f4d⟩,
⟨1379,0x33a024b07983c41c00c0058028013208703c81a00b0041,12,0xc0417182b1903c00046594cb4862832a861d0cbf81e3⟩,
⟨1478,0x34d9a3ecbb092c2500f105881a0082005,4,0x1c811d443a12ed⟩,
⟨1379,0x19d012584001e60f1070030013208703c81a00b0041,41,0x14082d7c5d8c9ef990e2b3c543ca6f100a2732541c43700ee01b0133823c85630b8c6580584996532d218a0cab8b2a2c806550cac13d3001a40f00010aec2e685d70bda8bde301261d0cbf81e3⟩,
⟨1379,0xd37092c2000f3078830013208703c81a00b0041,41,0x7d4130c21b04fd882125ca3ac834f07920fa2288076687f60cd819f033a06cc14b22b386e28dee17fa18a0bdb8e8d32d26594caf856330e86150c04997f03c65d707a6995c0ca84f4c01a0aec⟩,
⟨1538,0xca403c81e20da06482e81600a9050026c132087,8,0x318a4ea8806137022044e64a83903c⟩,
⟨1579,0x6eab3a024b07903c41d20c90580280110087,8,0x252a3facbc417842db05b18b6a16d6⟩,
⟨1592,0xda769b33a024b11803c81e20e806c02a011008703c81a008200a,18,0xbeb180709400d7825684751ad0431081400022ec0655ccac0b092c8021b84c38b2a⟩,
⟨1668,0x33a024b07883a01b00d506482c0140091,2,0x95f12f1⟩,
⟨1592,0x1baad3667404960f207883801600a004c821c0f2068030016008200a,43,0x276c566856530e26038c03180306bc11d434206f114e61b7c2c997291b4c288c7fc91c3222a4e14c5286381d1839646f30aec1c0c65dc315903c161221b84c3860232ac655ccac17602c804f4c0010b2a⟩,
⟨1592,0x1baad3667404960f207883801800b0050026410e079034016008200a,28,0x1d583b344108ace1b8a2b303ea1870300a605cc0a897417fa18e00c6898710dc00345760b2a0c046558cab99582ec059009e98002⟩,
⟨1668,0x7883a01b40d806482e81600a004d8264122087,4,0x27123f84978903c⟩,
⟨1592,0x6eab4dd9d012583c81e20c0058028013208703c81a00b0041,43,0x1ba0413069f12080d7835f871f0e6e11d44c2068430346018c39987117d01e58cbd8e90182e65b4cb619692756659431c062b0c043e101d013d32078000801a0aec1c0c5900595176032ac655ccac1977⟩,
⟨1669,0x6ea81e40f107483241740b1,7,0x4a5497217882f085b60b6a16d6⟩,
⟨1673,0xd9169b33a024b07903c41d00e006002c414009904381e40d0041,31,0x3ff8c528da6205039646f30d681176128025698172fac11d4c02980725da53a02e308741612003481e00021c0c5900595176032ae65604e20dbf⟩,
⟨1592,0x3755a6ece8092c1e40f1060028013208703c81a00b0041,34,0x3b816c0204240a0c2918a530e43ff88c68aaf0f2c36946ba8e90182e65b0cb493ab32ca1a243428dbf0c7037b4cbb8f842078000857616402ec008dc7030034⟩,
⟨1720,0x1a6ece8092c2f012807903c41d20e0058028013208703c81a00b0041,39,0x2ff47480a7632d22884cb2938510da21b89d380d82e4411d44c211151fd66294bbf8f142db05b18b6a16d61e7a003481e0e061654654c5660aec0c046558cab99582ec059009e98002⟩,
⟨1733,0x67404960f207883a01920b00500264122087,10,0xb9213a727523fac34212f127a640f0b201760⟩,
⟨1877,0x1bd7d91eb234dd9d012587c02000ff07e83c81e20e806482c01500300140080022005,21,0x15a61e1255e0248818e0d3e246041300c5083834cc04f96c01ad0568059519532fb021b4cb2886e⟩,
⟨1879,0x1babd37674049610007903c41c00b0050026410e07903401800b0041,45,0x16c72b9e40b09c293aa31d664acc96192f0eaa3ebc6070ab81d20379c81e02371c0c2f78cbe0f44159812b4cb4996510dc036023a8aec13081b1435c1874301265fc595000d0c046558cab99582ec059009e98002⟩,
⟨1720,0x34dd9d012584001e20c0058028013208703c81a00b0041,27,0x2d10567071f17fa1d5c256847513081b1435c060200044f4c01a0aec2c802ca8bb0195632ae6560c04981b30e865fc31c0563⟩,
⟨1879,0x197609403c81e20e906d03241740b1050026410e07203401680ac038,16,0x32ca21b8cb480d81b4a11d488a8ded25c8629478a16d829cc3cf400689c4⟩,
⟨1881,0x67404960f207883a01920b10548280132087,12,0x2e484e9c88a9531239e4068a6614ce273240f0b201760⟩,
⟨1999,0x4600f206d0364192099,3,0x5c909d393a9⟩,
⟨2058,0xd64674049623009404702200f207883a01c00c9054026410e06802b0104070030,26,0x6b4816d017a1b0434f80c51a6633dccb4996510dc036025696c02d7c35a023a902821881f3c006903c1c0c5d80cab9958⟩,
⟨1720,0x1a6ece8092c2000f1060028013208703c81a00b0041,40,0x16882b3838f8bfd1bce3694cb4996510dc03602568475222a4b90c52880a0eb21d5c6df89c40d702b30c3a181b30125fc8bec197f0c7000080068aec0ac65900bb0195732b008dc7030034⟩,
⟨1879,0x69b81e40f107483801800ba03c81a00b004101d0080022005,23,0x2d10567071f17fa3a40cb4996510dc0360c3a181b301265fcbc204d52f065b70a8396d42dac00085760503⟩,
⟨2179,0x69b33a024b11205e41e20b005081e40a004f02080a0022005,27,0x4970abc0fae27c820c048d8c0e0dbe107021b072f018a027cc0d17d530e661c4c3a13d315d81f4494b0502161259002670b2a⟩,
⟨2204,0xdeb6c874d824b0d006601e20e006d03601a20c005802a4142099048021c0fc0790340160082030,16,0x25104cb89f211bc2240437cae796c71f5c66009e9903c00041f4494b1399⟩,
⟨2179,0xdd567404962240d006601e40f107003601a20ce06603001600a9050826410e07903401800b0041,36,0x266046f06c790de0d8c1b7c34f8495018a5fc8bec089c17b4220c26719651a6a33e4cb48de61d203a30006903c0004381859517600fa21408281847932ee23849cc8d68⟩,
⟨2204,0xd3667404961a00cc03c41c00d806883001600a9050826410e07903401840b0041,26,0x1d70da9155e2b30047811730e01a7c36a1817113803244ba0dc3099c0034576164016545d803e885020a0611e46b40bfd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨2179,0x6eab3a024b11804001e40f107403801800b0054828413208703c81a00b0041,31,0x2fa0c38197b30a065b43b8196932ca22705fe8883317855f08c01028318c6320c6207cf201863b8bb002371c0c1f44805101a2732590081e0002⟩,
⟨2179,0x37559d012584001e40f107403801800b0054828413208703c81a00b0041,8,0x2756540c9cb98c911060008bb01977⟩,
⟨2206,0x69b33a024b05401a00a00410180080022005,8,0x300a5f5007204a010dc2c24b200b2a⟩,
⟨2336,0xdd567404960f107003441800a803c81a00b00410180080022005,22,0xbf8985301da12907480c1719ee34cccb49965113c5b00b5f0d681f08000811b85031bda65dcbb00e06⟩,
⟨2389,0x11803c81d00da0680324132087,3,0x40a03e7903c⟩,
⟨2419,0x1b22d36668849610007903c41d00da06803001740b0054028413208703c81a00b004101d00c002200a,36,0x2ef864a8ac1101c2b444f749ee0fae0d643964607004612e81cbcc0b97d62f986600c0298073006602419f00e410dc2c249e9800d2078000857619570fa2140c94b0502⟩,
⟨2179,0x3755a6ece8092c2000f106002c013208703c81a00b0041,48,0x105c5050359090419ee1afc38f80d801da6068c0317ed330e61ccc38986f30e82fa0cbd8e90182e65b4cb4996512e6248026a888332ee3e101d00aec32b05d8011b8e0632c2654c281875708f21f4435c0b2a2c80158c01a000d⟩,
⟨2419,0x6eaf4d99d012584001e40f107403801800b0054828413208703c81a00b0041,46,0x92b972222a4108021a84362b9e027c74417031ad03ebcc5e157c230025543e7994731dc3038c6398c8318853783978dc3099c47ac584800d15d82ca8bb007d10a0411e45ef17d8303665fc805101a2732590081e0002⟩,
⟨2484,0x6eac4fc24b0d006601c00da06c03301800b00548284132090044021c0fc07c,11,0x4a2099713e42378448086f95cf1f3e3ebc9e99399⟩,
⟨2598,0x6eaf5379d012588c01e40f107403801800b0054828413208703c81a00b0041,31,0x60855c0c0e136862f0b8198c82d805af86b4100c12aa1f3c0068e062ec01f4428104791f5a2f78566187432fe2bb080d13992c8040f00011969⟩,
⟨2419,0x37579d012584001e40f107403801800b0054828413208703c81a00b0041,17,0x13ab20204e5cc648a2632ca25cc9cc903c00045d80cbe0f44159861d0cbf8aec⟩,
⟨2598,0x1bd7da86b234dd9d012588c01e40f107403801920a804c821c0d004101c00c0040011,34,0x76113a8121038587480491031c02e80bb86c1104c1a7c20e041b2e4834cc67b809f1b805b00b5f0d681014255459517602fb05fc8cb4996510dc0390c04800d⟩,
⟨2599,0xdd5eb234dd9d012584001fa0f207883a01c00d905802a013207903401600700300140080022005,17,0xabf1f5e379c3aa992b2e504eac9d513a727520008703176032fe65a4cb2886e⟩,
⟨1077,0x34dd9d012584001e20c0058026410e07903401800b0041,62,0x6c6816d0d8210d434f939b0836573c6998cf7013e5b1cb6016be1ad040b0ca198eb325664b03aa8faf181c3a4055c0de720785d8028117d82fe465a4cb2886e314a62f4513197c1e882b30c3a0002144e13544b980e4301265fc5ef08830eae2ca8b2004790fa21ae011b8e060ac62bb001a000d⟩,
⟨1077,0x1a6ece8092c2000f106002c013208703c81a00b0041,21,0xb44159c1c7c5fe843509aa25ccc3a181b32fe220c576075708f21f4435c0b2a2c80158c01a000d⟩,
⟨2179,0xdd56c8758f9d012583800f205802b013408804101b80c0040005,11,0x60681008d9c0e2634186ba8e90182e65dc7c20e06⟩,
⟨2179,0x1b21d3767404960f207883a01c00b1054826410e0790340160082020,42,0x6070f9f0e263eb4c0d8bde32fe220cb818cf7188c2870ae796c0204247bccb4912b12aa1f3c8bb99652a5654c4c6218ed10e85330a6714e229c64e64470800d20780008b201760046e38184e20dbf⟩,
⟨2419,0x6c8b5e80da06c83001320790340158082030,12,0x30e0605c557897417fa35f072c93ab274e4ea40010aec⟩,
⟨2599,0x1b22cd1092c33010007883a01c00da06c03401740b1050826410e07903401800b405802080e802200a,41,0x13de0d645c000230cf9302e00dcbeb17cc3300650cc02980730066024c75033e031a17188f98874161244dc8c699651b4c35fccb48de61d204f4c006903c00042bb0cab87d10a04140c4e20dbf⟩,
⟨2600,0x1a6ccbb092c1e20c005d02c40f20680308104074005,6,0xc0318180b8c25d058489c4⟩,
⟨2336,0x6eab3a024b08003c81e20e807003001620a8050826410e079034016008200a,48,0x27bc5c003590cf732861afc07698ea30345fb4cc391f330e661bcc3a1137231a2abc6d28d7532d265945140bfd144e25ccc5289551bda2480cbb93d3001a40f00010aec2c802ca8bb0195732b008dc70307d10a0611e44e20dbf⟩,
⟨2419,0x1ac70bc03c81c00da06c82640f207203401680ac041,9,0xbfd155e379c6b60da5274e4ea40010aec⟩,
⟨2599,0x3591a9bce8072434011008003fc1fa0f607a03c41c00d806b83241800a104d826410e030,19,0x33dcb8004ed27bc031494406df1a664f94ca190dd226a63a8c74800d0fa2140823c90e0⟩,
⟨2600,0x3757a9bce8092c34019808003c41d00e006c030014209904381e40d006002c0158082030,42,0x34f86c6083614f46998cf7013e3118b6016be1ad047bc8f98a271eb63ebc5669137231a303808d0d9c1b4a2ae06b48de727a6003481e00022ec008dc70307d108f22f78bec0acc30e865fc5761969⟩,
⟨1077,0xd376740496100078830013208703c81a00b0041,41,0xb44159c1c7c5fe8a2812e665a4cb298bd314a21d0566080a01c861d0c0d98092fe45f60cbf8920110636fc4e204350eae140c23c87d10d7008dcbb00b2a2c80381800103a0001a00d05760563⟩,
⟨1720,0x1baad63e6e84960e0050826412007903401600a004f0268104020005,21,0x6fb0cb21d980bb98522fda61c8c378be808ea118832a13d3182e65b07c2197b32da1e487481977⟩,
⟨2336,0x369dac712583000f20680308104076020,7,0x61c0c0b8be80cde19f032a13d3⟩,
⟨2600,0xda76b1c0f2068030816809a04101d0078036005,7,0x5dc32b17ed2fcc61bcc370be8⟩,
⟨2635,0x3755a6e12584001e20da06002c013208703c81a00b0041,53,0x73a303461c07c5185330a01a3c33a0a280192133449006b819ee34ccb8187922d7c35a08c010fc218825549d5995c0ca800342b18c1732de3a40cbb950731886324c5218ed319064b0c63116832f600089cc8c2000683e10cb6996c32d26594caf8435⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨2635,0x1baad37092c2000f106002c013208703c81a00b0041,52,0x2d4e5c348c616c01a6c3eb838106fb0e001d74514185219ee61c8c3a157c17d02ca034b13f927fc19d8b9e8e04149663e8c6498c422d065ec9cc8e9032de65c860b996d184065dc7c2000232b819509e9800d0068158ccba196c32d26594caf8435⟩,
⟨2636,0x6d436460f207403681920b00548280132087,5,0x11090f9e45a48811399⟩,
⟨2419,0xd3685e01e40e006d036413207903901a00c0041,11,0x36584b98d7b18c44e9c9d48cc4000465a4cb28e93⟩,
⟨2637,0x3757b23d3767444960f207883681b009904382040f206802c0104052021,25,0x955270a5b1c5100a2509d801b03ea03061f5e1e143c08c0e17bc60243e88f141e7a2b30c3a197f15d800080c6800d⟩,
⟨2666,0x1babd3767444960f207883801b40b004c821c0f20680300160082021,28,0x130c1f5033e080c157029344b9818d10d8293078a0e90000419509e98f3d001a65a4cb2995f301265f07a20acc30e865fc57607d1⟩,
⟨2666,0xdd5e9bb3a224b07903c41c00da058026410e0790340160082021,18,0x83990c4274e5c8488a98a21fc21a7897886e30d781e4853507d132b84f4c81e0002⟩,
⟨2667,0x1babd91e9b849623007f83c81e20da06c026410e0790340160082029,22,0x5610eb210361f643ea15cf144a2230b6390c412aa2f78c048f141e7a2b30c3a197f15d800080c6800d⟩,
⟨2730,0x3757b23d37092c1fe0f207883681b00b0050026410e0790340160082029,18,0xad011d62d8e4394ae791c3270a6294535903c17bc3c5079e8acc30e865fc5760002⟩,
⟨2732,0x364607f03c81a00b0041,3,0x2b406070aec⟩,
⟨2730,0x1babd91e9bb3a224b07903c41b40d8058028013208703c81a00b0041,14,0x4360aaa149865f07a20f141e7a2b30c3a197f15d800087d78aac⟩,
⟨2733,0xdd5ed4364624b08003c81e20e807003681b00c906002c01520a104c821c0fc07c,16,0x13685c0cb5f18bc314846008620955325e63b8c6418c4272e45a49cc903c⟩,
⟨2734,0x6d43647af4d6383fc1fa0f207883a01b00d006482c0110087,4,0x325c63b4ad0102c⟩,
⟨2730,0x34dc24b08003c41b40c0058026410e07903401800b0041,43,0x3ac856107d910442894b638aae1bce11883ea00e4031a16b04360aad15543ebc5560f1412e63a40cae064a1e7a003481e0002006865a4cb2995f086a60247d68bde32f83d10566187432fe292c5760563⟩,
⟨2730,0x1a6e12584001e20da06002c013208703c81a00b0041,31,0x28408a911e221be28805b2075314d81d505a20f5b0ce82abc5670dc517fa2aa853506542078000801a0563086a606cc2a0acc30e865fc5258aec⟩,
⟨2785,0x6dfb6479d108003fc1fa0fa07903c41d00db06c83241740b00548280132087,17,0x14ae2be84548bc597812b9e5d6cb5596c3328e6310ad19102201240289cc903c⟩,
⟨2793,0x1a6ece884001fe0fd07903c41d00db06482e81600a004d8244110087,5,0x10542a5e46a495992f1⟩,
⟨2785,0xdbf6c8f4dd9d112584a02000ff07e83c81e20e806d83241600a004c821c0d0038,16,0x2eb640c8ca38ae1220440249cc81ef15d2003481e173128021a5832a13d3⟩,
⟨2810,0x6dfb6479d107f83f41e20e807003241800ba05c02c01520a104f0270110087,7,0x4a20c5e12f13190568c804900a⟩,
⟨2926,0x36fdb23d37674449612808003fc1fa0f207883a01c00db06c83241800b004c821c0d0038,29,0x118e04da4150c951783104654bcad015970fa84acc978818d03de16b04360afa26b04e38325103c00200034a1294480d2c19509e98ae1⟩,
⟨2810,0x36fdb23ce883fc1fa0f107403801920c005d02c01520a104f0270132087,3,0x2be89cc903c⟩,
⟨2810,0x1b23d37092c2000f106002c013208703c81a00b0041,32,0x2f064070acb92f103de2be85b70ae11f5e2ab078a0f3d001a40f00010034086a2f78c048f44159861d0cbf8a4b15d8158ca1294480d2c2aa832a13d3⟩,
⟨2635,0xd37092c2000f106002c013208703c81a00b0041,35,0x28408a911e221be2d903a98a200ea82d107ad8a76159c371433b0bfd1d202be87020aaa30e8606ccbf8a4b32b819509e9903c000400d0576056332d26594caf8435⟩,
⟨2730,0x1baad3767444960f1070030016209904381e40d0041,25,0x181a182661cc9d58ade0d2c65ec70194e425a6541c7480c1732da3080cbb8f84000419509e98aec32d865a4cb2995f⟩,
⟨2810,0xd37674449610007e83c81e20e806d03601800b1054826410e07903401800b0038,29,0x112b3288573cbb18e162c7656cc0f1105e13fc35a49f706940d244fb070194e425a64e64001065427a600346df8e9032d26594caf8034⟩,
⟨2926,0x37afb23d3767440f206802c010407403701800a4048014,9,0x8e7120820102760acc30e81f505761809⟩,
⟨1379,0x1a6e12584001e20da060026410e07903401800b0041,46,0xaf00a0d141e4cd498490df273628805b7066d149a2030411806c31aa1f501830a6b031a21b057d0faf15583c504b98e900004195079e800d0ac665a4cb2995f13882f78c04981b159861d0cbf8aaa149610d401a0aec⟩,
⟨2637,0x1a6ece8892c2f0140078830016207903401840b0041,12,0xd3c4b9437187920e3e2d1056706bf17fa657057609c4⟩,
⟨1077,0x69b8496100078830013208703c81a00b0041,18,0xf794e425ca1a582b18a4d30e8606cc04997f1554292c21a865427a6003401a0aec⟩,
⟨1379,0x1baa12584041e20e003c81a00c005802080e8040011,9,0x73b099c6594cb48e901d1865dc0f18503⟩,
⟨1851,0x34d99d012583c81e20e807003001600a9050826410e07903401840b0041,15,0x2270c5e09550f9e6320a6f11eb16122ca8bb0101a2c804e6481e0002⟩,
⟨1851,0x37559d012583c41d00e006002c01520a104c821c10007903401840b0041,22,0xc2918720ee02b78b6016be32f62554cb6939732d24eaccb2873b00042bb00f1996f32ee3818bb007d1⟩,
⟨2204,0x34d80c005401e40d006102080c0022005,5,0x180501c8605c4370974⟩,
⟨2204,0xdd569bb3a024b08083c41800a803c81a00c20580208080022005,25,0x6f90d3e3eb835f87372f646068cc3987330e82b78cbd996d32d2659444e04d515d83ec870316401654140c94b0502⟩,
⟨1379,0xdd569bb3a024b078830013208703c81a00b0041,16,0xe76220c44e05630eae140c23c87d10c702ca8b20000d1f6410d40f18034⟩,
⟨1592,0xdd569b84960f106d030013208703c81a00b0041,53,0x73a303461c07c5185330a01a3c33a0a280192133435c09201a665c0c67b87d12d805af86b410c421f825549d5995c0ca80034cb78e9032ee5b6cc6498a4319045a0555000227323080cbd8f4315c63e107d9043515d8078c01a196c32d26594caf8563⟩,
⟨1720,0x69bb3a224b0a0036c18008003c8184082030,8,0xcb01afc3708aec0cec657032a13d3⟩,
⟨1851,0x37adbaadd4edec4001f00be05e82020fc07d03c81e20e807003401800b003c816808203a,8,0x18083c24583159d1f603ea0b368f84⟩,
⟨1879,0x369dac8d4de6e84961cc076036c1a008003c81a00c205802a810403c005,15,0x31186788cf70a3228a032c065415d865a470213f927fa4f4c594011a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨483,0x6eab4dc24b078830013208703c81a00b0041,66,0x37b06f90eae35d46d80f0e1f5c567058297b22f543eb439d92f108ea133435c181a30f461d4c40187330de61b8c3a0ade16505d78a008e040c7064b0ca818f5318c631cc62997822d04e64cb996db1e8a3080748196c32f665a47a1996515542b8ccaf856332de078ccbb8f84000465709e9800d00682bb07d90435⟩,
⟨483,0x34dc24b078830013208703c81a00b0041,32,0x14d419d05268e902f6e65a4cb2995f1c0c38106b58ad01d9a367076f8db51f5e2b386e28acc2f6461d0c2a181b17bc65fc0f18fb2086a2bb032a0034⟩,
⟨1077,0x1b7cd646a6f3a024b0bc84001e40f106c02c015209904381e40c2058,39,0x4f5099713e42378448086f95cf2d8e3eb87508e9c0ee055f08c018a60fa22554c7718c422124e5c80d100a22d04e647c213d320785900bb0197432f65b70cb61969000461d0c291872⟩,
⟨1379,0xd3767404960f207883a01920b004c824410e040,3,0x1b142da064a⟩,
⟨1592,0x37adb2112586683300f106d03601a20ba05802a414209904382040f2061,17,0x13d4265c4f908de112021be573cb638fae1d423e109e9903c000465d09cc8e9c⟩,
⟨1879,0x1bd7d916b1c2f00e003c81a00c205a02c014009a0380100074022005,11,0x35d46d78acd04481d8c5a206c708fa045cbf91854⟩,
⟨1879,0x6d3b645ac7d1f67404962300cd06602f00f107003601a20b0054828413208703c81a00b004f02680e0040011,34,0x5610ec114e64ea05118d8d21be341068311bc0ec64f7499706fb0d641a7c3ab98540c702b789e9800d20780008cac164032d837b46f30e062ec065ac9cc8d68⟩,
⟨1077,0x6df3645a9bd1f674049610007883801b00b0054826410e0790340160040011,38,0x9ea132e27c846f04fe90df144628c43ab8cf71a6655f08c018a612aa63b8c62043522124e5c80d100a22d04e649e9903c2c8065bc6f30e062ec065acbdb997b2db865b0cb48002⟩,
⟨1077,0xdd569b8496100078830016009904381e40d0058,44,0x23ac562c8c60d3319ee13c06b400ce09405f58c0381b609aa21b421a800d207859005951960176665bc9d587c01bcc3818bb0003432d611d42b196dc32da65b0bdb997732d265945db000232ae65605d901e3⟩,
⟨1879,0xda76c8b537a3ece8092c1e20e806c02c015209904382000f20680308160040011,31,0x4cb88de06b221be11f45118aeb0a9429d856f18702fda6140c27877019ee5b00b5f0955272e40689cc903c0004656070316402ec065bcbdb9969⟩,
⟨1077,0x6eab4dc24b078830016009904381e40d0058,34,0xc399808116e06d843687571f6410d423a87c00ac60034cb00bb332ae65606f30e06006865ac9d5976017645edccbb997b2db865b4cb6196932ca2ed80f18002⟩,
⟨1077,0x3755a6e12583c418009904381e40d0058,57,0x10dd31d23eb869991f31eb63a702780d68159a22dc25018712fac6018c03980921c046346ce04750f8006d84500da51afc4bb44210ba51b7e271021a96dc32f64eac6f30ded32de65b4cbb800d2078000801a0bb31c0c5d80cab9958176465accba196c32d265945db01e3⟩,
⟨1879,0x6eaf6a1b23d7a6b1c4600f107402a410207f03c81a00b0038,15,0x5a5ca7f97911b1a3b086ce0f5915842b347d48f5a1efa0008c3a197f⟩,
⟨2179,0xdd5eb1c49610007883801b40c005802a414209904381e40d006002d016009a038,27,0x36c86b48eb2159a08941150f57155a1d5c55c000d30e865fc6f38f141e7a63249d518c522d23a409cc997c1e8838b80010e8d⟩,
⟨2204,0x347c19a0cc03a01b40d805d02a414209b04c822010e036,8,0x27a84cb89f211bc13fa437c5119399⟩,
⟨2179,0x69b84960f106002c013208703c81a00c0058,49,0xfb2110629ec518889c19ee5af84aa93aa314c6324c6298c40c0440688b4939910da06d82b1997c1e283d107170e901d1a3a449e98f3d001a40f000100341c0c5900bb01960176665a4cb28bb632ac655ccac0bb203c66024cbf8435⟩,
⟨2227,0x35edac70bc03cc10007903401840b0029,5,0xd7d11662abcbdb88a0⟩,
⟨2336,0xdd5e8f83f81f008003cc1e20d006682c00fc07c,5,0x15352aa63e707d38fa9⟩,
⟨2600,0x3f81dc08003f41e60e006d0330132095,7,0x5020b27132e266e5cd0bd997b5⟩,
⟨2635,0x69b845821d0ff07d82000ff07e83cc1dc0e906c82d815e0ac054026c132094047021c0f2040,17,0x135a04da4c54a5d8b9027ce5720b570f8420780008008000d2f365da8bda17b5⟩,
⟨2635,0x6eaf4dda3e12586602000f307883a41c00da058026412208703f01f00f2040,34,0x8608a4b2a6a5574c4d18962b484158853970d2e065bacae78ff014502480bda95071f5e6398c77190e325e64d4ca3994d236416d0325103c2d8c00089e98fa9⟩,
⟨2635,0xd37092c1e60f1074830016009904381e40d0058,35,0x3ec85258e9b116662887f085b4157e06d8450086d2a0e5b189e9864a001a40f0001003432a85900bb00bb232c02eccc04987432fe10d444197b732d265945db01e3⟩,
⟨2637,0x1babd91e8f84960f307883a01740b0054826410e07903401840b0040,15,0x5b1cad10fa91f5e3a6c55f8a7b1462288cae7900a174c4e6481e0002⟩,
⟨2635,0x69b84960f3078830016009904381e40d0058,36,0x2b443ea4c978faf1d3646c897885b4157e22cc0db08a010da293452597b727a61928006903c00046550b201760176465805d9996932ca2ed80f1980930e865fc21a8883⟩,
⟨2637,0x69b82500f207883a41b40c0058026c1100790340100030005,10,0x8d905b4036c21b4b6c15072d8c0008cb00bb3⟩,
⟨2666,0x3757b22d36e7404960f207883a01c00c005802a413209004381e40c2058,29,0x9b41d363a70b81877031785b00b5f18c812aa40309cb93ab32de6594c2a197f0f8040689cc903c0c045900bb0195632ae65609e98002⟩,
⟨52,0x34dc24b078830016009904381e40d0058,47,0x26d074d8abf2e0629ec51896c02d7c22704aa98bc27546298c6498c8318a63108068a6a0c0440689cc886d036c158c5268a4b11064f4c325000d2078000801a0bb62c805d80cb00bb332ac655ccac0bb203c66024cbf8435⟩,
⟨52,0x1a6e12583c418009904381e40d0058,10,0xdb12ed108400d0c04997f086a2ecc0f1800d⟩,
⟨483,0x33a024b07403601600a90500264110087,4,0x239e401c9cc9640⟩,
⟨1077,0x1b5007981e40d2029,6,0x75b08bf11825e4cbcd97bb⟩,
⟨2179,0x37adba9d1f07c02f010007883a019a0b004001e40b0037,9,0x15782a6a29f8aaa97002b3e5678b5f0002⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨261,0xdd5092c1e60f106002c013208703c81a40b0041,62,0x9ea1059265c09c47f8115221be573c8c604f81abe04144418cf901da61c0bf69817302c606c4ba04ce08ea4abc60b0e5927586320c5401e323d64404803900a142c4e6443704351612655c595164032b0657ccb299692f6e51bcbdf97b52eb83d347c213d320780008008000d1e0665dccbe197e⟩,
⟨2179,0x35e5a6cce8092c33014106c0300170099044021c0a004f02680c0040011,15,0x4cc08de0d8f21bc05b436f869f0da80314bea97ed303060580069640⟩,
⟨2635,0xdeb674049619a0cc03c41b00d105802a414209904382040f2041,22,0x9ea132e27c846f089010df2b9e5b1c7d70c1a1f084f4c81e00022c805d809cc8503252c140823c8c0e⟩,
⟨2179,0x36459d012583c81e20e806002c015209904381e40c0041,49,0x13302378363c86f016d0dbe1a7c36a00c52fe45f6052587131106227069a8cf9314c5b00b5f0d68318813385848955201865949cb99691cb23798748000d1c0c2ca8524901a273240f03e884790c045900bb0195632ae65609e98002⟩,
⟨2635,0x1b22d1f08c41d00da06482c0152099,3,0x4eaca6f1397⟩,
⟨2667,0x1ac6ce8092c19c0cc06002000c20580208080022005,10,0xbf680ed309e13383ad99651a6a33e4cb48b2a⟩,
⟨2667,0x6bd3591a6cce8092c19c0cc06001e40c20580208080022005,12,0x19a0129007698522fda6064c0b0974099c2ca85358bfd⟩,
⟨2730,0x6c8b47d9d012583c81e20e806002c015209904381e40b0041,30,0x47704c2098003b4bf6984f0ee033dccb28a6b2d805af84aa8a4b001a65bc6f68e060fa211e430116402ec06558cab995827a600085fe8883⟩,
⟨2730,0x6eab3a024b07903c41d00c005802a413208703c816008200a,36,0x710130826000ed2fda613cc27077019ee5b00b5f102a272e65a49d5996516122aa85fe88830a0611e43e8860227a6003481e000232de65dcb200b2a2ec06558cab9958⟩,
⟨2810,0xdd569bb3a024b07883601a00c0058028013208704001e40b0041,48,0x13b615945398a6d0de220dc470197b1ada3d0c56d1870301c3678c0d1817302a5c7c35018e90d7247cc3d006df21ca164c4c212951ff2470c88706c51ffc3e1079e903c15d838185950aaa074062944aa8f032ec0041401a0002⟩,
⟨3002,0x6ea81f00f207002a00d2060,8,0x32ca21b8cb488e01d203a3074a1977⟩,
⟨3003,0x3755a6ece8092c1e20d006002c013208703c81800b0041,15,0x2be87d902141cb265dc001176027222ee85550f030740041401a0f84⟩,
⟨3003,0x1baad3767404960f106002c013208703c81800b0041,10,0xb620bbb17743e100010aaa020a3c0c01a03a0⟩,
⟨2810,0x3755a6ece8092c1e20d006002c014009904381e40b0041,26,0xcbd88e01e8621b87a593ab274e4a5457d06c5222a3e106f68e0632ee2aa81d00bfd177662944aa8f032ec0041401a0002⟩,
⟨3004,0x3755b21d7a03c81b40d905402640f2069,11,0x65ec4700f4310dc3d2c9d593a727523e100011977⟩,
⟨3005,0x34d824b05402000f206902c0104060020,7,0x2b04c0b88bf11821cbc4370aec⟩,
⟨237,0x67404960c003c81840b004d02080c0022005,9,0x6bf30321a7cbf800c901da13b87530bfd⟩,
⟨3006,0x34dd9a212588c42800d806002640f20700308104060020,9,0x1309265c1a8035906bf1f0800085760bfd⟩,
⟨3008,0x6d3b643af4d63e9b846221809b03601700a804c825010e08003c8184070028,10,0x6d2856921c0164c41b91bc261240f000118a5⟩,
⟨3009,0x6bd358f9a208e026412a0610208080022005,9,0x6c9075e023c3608d8d0d644cc09970552⟩,
⟨3025,0xdeb6ea76f9b2110c08543e00f407883601a00cf06682c014808804382000f206903081680b0037,19,0x365c29d011a1f5029b4bd50c421d90563476097882906562cc75102500040034781997b⟩,
⟨2810,0x1baad3767404960f1068030016009904381e40b0041,58,0x67b8bd12c52525841b8bc026122f048eb118c1a661290c2917ed301c6068c0c9816302a606c5df00ed32f665b4461196932ca2ef45de129609aa140c952047915f462ac4aa8f3d001a40f00010aec32de6560b200b2a1bda3818bb0197715540414781803407402ff43cb0bbb⟩,
⟨2667,0xdd569bb3a024b078830016009904381e40b0041,27,0x33dccb280ed14d6261023a96c025e25af857d079617762aa86f699572ec02ca8703195800040e800068f0332de65dc0828034⟩,
⟨2730,0x92c3520f207883a01c20b0054826410e079,40,0x268a55c8ae7915c2dd6567099a96942d4a46f081914012d6e455c87297032ef045e84aa91f323e044cc8b796c427583e109e9903c00044e64c6498d0324a64c0c6218a431da6320c9618c6⟩,
⟨2810,0x69bb3a221d10007f03e01c80e206603200fa07903c41d00e006e03501a00c005d02e01600a004c824410e079,18,0xb36959d2c9842807eb1337267454bc8f711bb20a8417482b91aa208e3e1081e0002⟩,
⟨3003,0x1bd6dd56a6c4602000f805f82f817a0bc05802020fa07903c41d00e006803001600a904381e40b405802080e8040011,28,0x9e01d806998adc1b3835d46d80f0e1f5c567058297b22f543eb439d8aec32de65d0cbd996d32f065cc7481977182e65b0cb48f84⟩,
⟨3003,0x3755a6ece8892c46021d10007c01e40f107403801b60d006002c015208703c8160082011,38,0x32c00c902ee13b867b957e17766148c38187a2fda61d4c401819302e6058c0a981b0d701334006996f182e65b07c20e0428021a58594067632b83a40cbb996932ca657c32a13d3⟩,
⟨3008,0x45a21d0c8034019e0cd06482e81600a904b0244110087,7,0x48c8a5a119904f04158008000d⟩,
⟨1782,0x5f80fe07a037018408201f,2,0x37c86f6⟩,
⟨1851,0xdeb6eab5362000f804041f40f207883a01c00d606803381800b003c81680b004d02080e804001f,26,0x37b0f0e1f5c567058297b22f543eb439d987a30ea6200c27984e0eba1c08cb9197432f065cc7481977182e65b0cb48f84⟩,
⟨3025,0x1c008003081600a004d020808003a005,5,0x184f0ec85fb43638177⟩,
⟨1794,0x1baad4de6e84962000f804041e40f107403801b60d0067030016007902c0134082005,23,0x61503ae873b0e0419605e88cfc32e4305ccb60f841c085cf4a008b280cec3a40cb4865427a634cccb79977⟩,
⟨1794,0x6eab4dd9d112588c045a21d10007c039819007903c41d00e006d834019a0c005802a412c08804381e40b0041,31,0x41507ec152f2f10573c6770cf619f41c08b818bc02af80008006996f32ee65b0cb6996932ca657ca0093f90d2c19509fe93d308ea2eecbaf195c⟩,
⟨1851,0x21d10007f03e01c80e206403180fa07903c41d00e006e03501a00cc06002e816009c048822010e079,10,0xb25166d2aa25674aa315592366408c7c20002⟩,
⟨3003,0xdd569b84960f1068030016009904381e40b0041,51,0x46e49ac10e50e041cec57d047517765d789fe869628025094b98895532b819509e9900b20786310c64988d31c463d4ca198c5314863b4c641950318e64b0c630aaa22d04e64001197b32da65b043608c232d26594caf8f3d14d604147818034⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨3029,0x1b22d37674449619807003681800b8050826412008704001e40b004f0268104038010,32,0x15b61d5053986f11b4a2880c0d187021c0437cc29985023781d7499706fb1bda1ac4224846208ea656481e0aec0f243a40cb4996532b84eaccaf8002⟩,
⟨3033,0x1af4d63838013209504001e40c20580280134040005,9,0x18500a701d901038d041b3836349980552⟩,
⟨3035,0xda76bd34dd9d111807203300f207003681b00b804c821c10007903481840b00500278134070020,26,0xc380adb30a03b203ae8ec114e634f0b4b8da52e4847bc51010e021ca437c8de0bd9001a40f00010f0332d865a4cb2995f⟩,
⟨3029,0x1b4ed9169bb3a227e12588c039019807903801b40cc06002a413209004382000f206902c014009e041,29,0x181a0e322894c2984cd1f1419d033e068f1bda2f6c5ea91082756000832a13d315d84e645e88cf732de1e48cae0e9032d26594caf800d⟩,
⟨261,0x6eab4dc24b078830016009904381e40b0041,47,0x32426684750cb02ca0baf0bd517a234ccb81879219ee5b0097896be1ad02eec60b8e90155463b4c5218c9319045a09cc997b10d865b4461196c32d26594caf8a6b020a3e10001195c0ca84f4c79e800d1e0600d0cb79977⟩,
⟨2667,0xda86c884960f307882c40f2069,5,0x196510e865a421a97b7⟩,
⟨3003,0x33a024b07903a01a00c905702b0132087,3,0x2554a989760⟩,
⟨3029,0x369db22d37092c1e40f107403401800b1054826410e079,55,0x5c34ae6926122645c1cb8196eb2dc4520cc9818fa31de5e1cc7518e922a64168a4215cf226e47cc8e3112c314a43808c6905e12aa5c949d593ee0d281a5834914e417763e1032a13d3207800089cc92d3299c5330281847b1b3c35d4cb4996510e823847018dbf⟩,
⟨3035,0x6eab4dc24b078830015209904381e40b0041,34,0xa72069e01da2f440648cf7182e3a40b5f16c41ad02f54cbd996d32d26594281887400c411ec4708f84000465700068f0332de2710535810532f865f8cbb8034⟩,
⟨3076,0xd7a67404960f2070834015009904381e40d205802b0104060020,13,0x196932ca36945de91151f644e4410a18a512aa5d807818002⟩,
⟨3076,0xdd569bb3a024b078834018009904381e40b0041,63,0x3eb886e8a8c1eb663a456d902521c0367041b8d33261236946ba88c209482f0467b996930a461c0bf699653032605cc0b181b177a2ef80768bfd177430102568bbc08ea4a549720da412aa37b4cab97602c803818cac0f841e7a003481e00021e062bb0cb789c41b7e29ac082997c32fc65dc01a0bdb⟩,
⟨3099,0x6eab4dd9d105401e40e0069,5,0x196911846594436195f⟩,
⟨237,0x3755a6e12583c418009904381e40b0041,28,0x32ca33dc5de80ed0f2c2ff423a8bba25e25af8b6219571808656060d8bdb14d62710082996f32f865dccbf0f8400043cf40068034⟩,
⟨261,0x19d012583a01c20c905802a4132087,4,0x3c64e449d6103c⟩,
⟨2667,0xdd5e9b33a024b07983c41d00d006483001600a904c821c082038,24,0x22a4150851184df31a0653423a98c429bc419c8f5950f16124f4c81e175c2f665ed0bda96401654655ccac0105⟩,
⟨3035,0x67401d00da06802e81600a904d826410e010,6,0x840110108ea11e4cab9958⟩,
⟨3076,0x1ac7ce8092c2c011c07983801000580268104022005,11,0x35f468206fd0d3e1d903ae817709dc65503cb0e8d⟩,
⟨3124,0x1babcd107f01e60f1066826412a0610208080022005,16,0x1c2c59301d7808f0d825c003590244265c4cdc2a917f232fe5eccbda8502⟩,
⟨3124,0xdd5e7404960f307883a01c00cd05802a4140099044021c10006102c0130082011,22,0x37d8d360ecc1b7c67d04f821bc573c8dd8ff01868651c881000d30a865fcbda9958200e59009cc8796⟩,
⟨3128,0xd403a01920ba05802a413208701d00b805800a,7,0xe1ca46115123b64e5081e1399⟩,
⟨3151,0x6eaf58f9d012587f03e00f307883a01a00cd05802840c205f02c0110038005,17,0x17aa1f4e3ea4ace853f02343ebc6be93dc0e001bf4359069f27a665fccac1954⟩,
⟨3224,0x1babd7b6b1f3441f007983c41d00d006682c012006102f817403a005,8,0x1f5e56746d717001afa091036486cf⟩,
⟨3151,0x6eaf58f9d012587f03e014407983c41c00d006682c014209004001a40b00500260120040005,13,0xc3e186031086278c980ecc1d90781985432fe6560caa0e8d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<102 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x82010001f803e007a00f001d803a007200e001b8036006a00cc0190031006000bc017002d005800ac01500290050009c01300250048008c01100210040007c00f001d0038006c00d00190030005c00b00150028004c00900110020003c007000d0018002c00500090010001c00300050008000c0008000 else (if page<2 then 0x10e0218042808401040204040007f00fc01f403e007b00f401e403c007700ec01d403a007300e401c4038006f00dc01b4036006b00d401a4034006700cc0194032006100c0017c02f005b00b4016402c005700ac015402a005300a40144028004f009c0134026004b009401240240047008c01140218042 else 0x192032006380c50188030c06100c1018002fc05f00bd017802ec05d00b9017002dc05b00b5016802cc05900b0015e02b805680ac015602a805480a8014e029805280a40146028805080a0013e027804e809c0136026804c8098012e025804a8094012602480488090011e0238046808c011602280448088)) else (if page<4 then 0x21404240840107020c0410081010001fe03f807e80fc01f603e807c80f801ee03d807a8c0401e803c807880f001dc292807600eb01d403a407400e701cc039407200e301c4038407000df01bc037406e00db01b4036406c00d701ac2f0410780d501a8034c06900d1113c033c06700cd01981d5406580ca else (if page<5 then 0x29205200a38146028a05100a181420282050009f813e027a04f009d813a027204e009b8136026a04d00998132026204c0097812e025a04b0095812a025204a00938a4d024c0494092012302440484090011f023c047408e011b0234046408c0117022c045408a011302240444088010f021c0434086010b else 0x30e06185ec8c4f030a06100c18182030206000bf817e02fa05f00bd817a02f205e00bb817602ea05d00b9817202e205c00b7816e17a205b40b6016b02d405a40b4016702cc05940b2016202c205800af815e02ba05700ad815a02b205600ab815602aa05500a9815202a205400a7814e029a05300a5814a))) else (if page<9 then (if page<7 then 0x39607280e481c8038e07180e281c4038607080e001bf037c06f40de01bb037406e40dc01b7036c06d00d981b2036206c00d781ae035a06b00d501a90350069c0d301a50348068c0d101a10340067c0cf019d0338066c0cc8c5c018c065c0cb01950328064c0c901910320063c0c7018d031606280c48188 else (if page<8 then 0x41208201038206040a08104fd0203040408042e3020003fe07f80fe81fc03f607e80fc81f803ec07d00f981c103e407c40f801ef03dc07b00f581ea03d207a00f381e603ca07900f101e103c0077c0ef01dd03b8076c0ed01d901a006680ec01d703ac07540ea01d303a403cc0e881d0039e07380e681cc else 0x4a00938126824c049609281248248048e09181228244048609081208240047e08f811e823c047608e411c0236046a08d01198232046208c0117822e045a08b0115822a045208a01138226044a089011182220442088010f821e043a087010d821a042e085810a821304240844108020e041a0830105820a)) else (if page<10 then 0x5220a40147828e051a0a30145828a05120a201438286050a0a10141828205020a0013f827e04fa09f013d827a04f009dc13b027504e809cc139027104e009bc137026d04d809ac135026904d0099c133026504c8098c131026104c0097c12f025d04b8096c12d025904b0095c12b025504a8094c1290251 else (if page<11 then 0x5a60b4816882d0059e0b3816682cc05960b2816482c8058e0b1816282c405860b0816082c0057e0af815e82bc05760ae815c82b8056e0ad815a82b405660ac815882b0055e0ab815682ac05560aa815482a8054e0a9815282a405460a8815082a0053e0a7814e829c05360a6814c8298052a0a501498292 else 0x6280c4c189031106200c3c187030d06180c2c1850309060e0c18182830406060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f405e60bc817882f005de0bb817682ec05d60ba817482e805ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b6816c82d805ae0b5816a82d4)))) else (if page<18 then (if page<15 then (if page<13 then 0x6a80d4c1a9035106a00d3c1a7034d06980d2c1a5034906900d1c1a30345068610f01a1034106800cfc19f033d06780cec19d033906700cdc19b033506680ccc199033106600cbc197032d06580cac195032906500c9c193032504740c8c191032106400c7c18f031d06380c6c18d031906300c5c18b0315 else (if page<14 then 0x7280e4c1c90390071e0e441c7038d07180e2c1c5038907100e1c61c0386070a0e101c1838207020e001bf837e06fa0df01bd837a06f20de01bb837506e80dcc1b9037106e00dbc1b7036d06d80dac1b5036906d00d9c1b3036506c81f881b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab0355 else 0x7aa0f501e983d207a20f401e783ce079a0f301e583ca07920f201e383c6078a0f101e183c207820f001df83be077a0ef01dd83ba07720ee01db83b6076a0ed01d983b207620ec01d783ae075a0eb01d583aa07520ea01d383a6074a0e901d183a207420e801cf839e073a0e701cd839a07320e601cb8396)) else (if page<16 then 0x82a1050209841208221040207840e081a1030205840a081210202038406080a10102018402080210001ff83fe07fa0ff01fd83fa07f20fe01fb83f607ea0fd01f983f207e20fc01f783ee07da0fb01f583ea07d20fa01f383e607ca0f901f183e207c20f801ef83de07ba0f701ed83da07b20f601eb83d6 else (if page<17 then 0x8b0115c22b045508a8114c229045108a0113c227044d0898112c2250449088e11182228444088611082208440087e10f821e843b087410e421c0437086c10d02198432086210c0217842e085a10b0215842a085210a02138426084a109021184220842108020f841e083a107020d841a0832106020b8416 else 0x930125c24b0495092812482488490091e1238246848c091612282448488090e1218242848409061208240848008fe11f823e847c08f611e823c847808ee11d823a847408e611c8238847008de11b8236846c17b611ac235046908d0119c233046508c8118c231046108c0117c22f045d08b8116c22d0459))) else (if page<21 then (if page<19 then 0x9b0135c26b04d509a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c40986130826084c0097e12f825e84bc097612e825c84b8096e12d825a84b4096612c825884b0095e12b825684ac095612a825484a8094e129825284a41784128405884a0093e289824f049d0938126c24d0499 else (if page<20 then 0xa32146028b85160a2a145028985120a221440287850e0a1a1430285850a0a12142028385060a0a141028185020a02140027f84fe09fa13f027d84fa09f213e027b84f609ea13d027984f209e213c027784ee09da13ac27484e809ce139827284e409c6138861a04e109c0137c26f04dd09b8136c26d04d9 else 0xab0155c2ab05550aa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a085400a7e14f829e853c0a7614e829c85380a6e14d829a85340a6614c829885300a5e14b8296852c0a5614a829485280a4e149829285240a46148829085200a3e147828e8b6e09d8147028d851a)) else (if page<23 then (if page<22 then 0xb3216602cb85960b2a16502c985920b2216402c7858e0b1a16302c5858a0b1216202c385860b0a16102c185820b0216002bf857e0afa15f02bd857a0af215e02bb85760aea15d02b985720ae215c02b7856e0ada15b02b5856a0ad215a02b385660aca15902b105610ac0157c2af055d0ab8156c2ad0559 else 0xbb417642ec05d70bac17542ea05d30ba417442e805cf0b9c17342e605cb0b9417242e405c70b8a17102e185c20b8217002df85be0b7a16f02dd85ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a60b4a16902d185a20b4216802cf859e0b3a16702cd859a) else (if page<24 then 0xc36186830c86180c2e185830a86140c26184830886100c1e1838306860c0c16182830486080c0e181830286040c06180430005ff0bfc17f42fe05fb0bf417e42fc05f70bec17d42fa05f30be417c42f805ef0bdc17b42f605eb0bd417a42f405e70bcc17942f205e30bc417842f005df0bbc17742ee05db else 0xcbc197432e065b0cb4196432c06570cac195432a06530ca41944328064f0c9c1934326064b0c94192432406470c8c191432206430c841904320063f0c7c18f431e063b0c7418e431b86360c6a18d031986320c6218c0317862e0c5a18b031506290c4e189831286240c46188831086200c3e187830e861c))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then 0xd401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c34506880d0e1a1834180630d041a04340067f0cfc19f433e067b0cf419e433c06770cec19d433a06730ce419c4338066f0cdc19b4336066b0cd419a433406670ccc199433206630cc41984330065f else (if page<27 then 0xdc41b8437006df0dbc1b7436e06db0db41b6436c06d70dac1b5436a06d30da41b4436806cf0d9c1b3436606cb0d941b2436406c70d8c1b1036186c20d821b0035f86be0d7a1af035d86ba0d721adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35106a1 else 0xe461c8839087200e3e1c7838e871c0e361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c2838487080e0e1c1838287040e061c0438006ff0dfc1bf437e06fb0df41bd837c86f80dee1bd437a06f30de41bc437806ef0ddc1bb437606eb0dd41ba437406e70dcc1b9437206e3)) else (if page<29 then 0xec61d883b087600ebe1d783ae875c0eb61d683ac07560ea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e782ef85de99870e741ce439c07370e6c1cd439a073301061cc839887300e5e1cb8396872c0e561ca839487280e4e1c983928724 else (if page<30 then 0xf461e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e583ca87940f261e483c887900f1e1e383c6878c0f161e283c487880f0e1e183c287840f061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b28764 else 0xfc6660c3f087e00fbe1f783ee87dc0fb61f683ec87d80fae1f583ea87d40fa61f483e887d00f9c1f343e607cb0f941f243e407c70f8c1f143e207c30f841f043e007bf0f7c1ef43de07bb0f741ee43dc07b70f6c1ed43da07b30f641ec43d807af0f5c1eb43d600620f561ea83d487a80f4e1e983d287a4))) else (if page<34 then (if page<32 then 0x1048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c4048808100e201840288041006200840088000ffe1ff83fe87fc0ff61fe83fc87f80fee1fd83fa87f40fe61fc83f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e4 else (if page<33 then 0x10c8218c431086110c0217c42f085d10b8216c42d085910b0215c42b085510a8214c429085110a0213c427084d1098212c42508491090211c42308451088210c4210841108020fc41f083d107820ec41d0839107020dc41b0835106820cc4190831106020bc417082d105820ac41508291050209c4130825 else 0x114e229845288a41146228845088a0113e227444d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a22104410881110021fc43f087d10f821ec43d087910f021dc43b087510e821cc439087110e021bc437086d10d821ac435086910d0219c4330865)) else (if page<36 then (if page<35 then 0x11cc239447208e311c4238447008df11bc237446e08db11b4236446c08d711ac235446a08d3086a234846888d0119e233846688cc1196232846488c8118e231846288c41186230846088c0117e22f845e88bc117622e845c88b8116e22d845a88b4116622c845888b0115e22b845688ac115622a845488a8 else 0x124e2498492892412462488490891f123c247448e091b1234246448c0917122c245448a091312242444488090f121c2434486090b121424244840907120c241448209031204240448008ff11fc23f447e08fb11f423e447c08f711ec23d447a08f311e423c447808ef11dc23b447608eb11d423a447408e7) else (if page<37 then 0x12c8258c4b1096112c02aac4af895e12ba25704ad895a12b225604ab895612a8254c4a9095112a0253c4a706b8129a25304a5894a12922520cc40947128c20284a28944128625084a08940127e24f849e893c127624e849c8938126e24d849a8934126624c84988930125e24b8496892c125624a84948928 else 0x1348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c909911320263c4c7098d1318262c4c509891310261c4c309851308260c4c10981130025fc4bf097d12f825ec4bd0a2712f225e04bb897612ea25d04b9097112e025bc4b7096d12d825ac4b5096912d0259c4b30965)))) else (if page<44 then (if page<41 then (if page<39 then 0x13ca27904f189e213c227804ef89de13ba27704ed89da13b227604eb89d613aa27504e989d213a227404e789ce139a27304e589ca139227204e389c6138a27104e189c2138227004df89be137a26f04dd89ba137226e04db89b6136a26cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a5 else (if page<40 then 0x1448288c5110a211440287c50f0a1d1438286c50d0a191430285c50b0a151428284c5090a111420283c5070a0d1418282c5050a091410281c5030a051408280c5010a01140027fc4ff09fd0a8427f04fd89f913f027dc4fb09f513e827cc4f909f113e027bc4f7089c13da27b04f589ea13d227a04f389e6 else 0x14da29b05348a6814ce29981bb0a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a5114a0293c5270a48148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d851a8a34146628c85188a30145e28b85168a2c145628a85148a25)) else (if page<42 then 0x15602abc5548a6b15502a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d0a9915302a5c54b0a9515282a4c5490a9115202a3c5470a8d15182a2c5450a89098a2a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a14f229e053b8a7614ea29d05398a7214e229c05378a6e else (if page<43 then 0x15de2bb85768aec15d62ba85740ae715c22b985728ae415c62b885700adf15bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b443ab8ad0159e2b385668acc15962b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abc157606d455d0ab915702adc55b0ab515682acc5590ab1 else 0x33022cbc5970b2d16582cac5950b2916502c9c5930b2516482c8c5910b2116402c7c58f0b1d16382c6c58d0b1916302c5c58b0b1516282c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc57f0afd15f82bec57c8af815ee2bd857a8af415e62bc85788af0))) else (if page<47 then (if page<45 then 0x16da2db05b5816316d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b16942d24cc20b48168e2d185a28b4416862d085a08b40167e2cf859e8b3c16762ce859c8b38166e2cd859a8b3416662cc85988b30 else (if page<46 then 0x17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b8417062e085c08b8016fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b7416e62dc82b18b7116e009e414b0b6f else 0x17e02fbc5f70bed17d82fac5f5023717d22fa05f38be617ca2f905f180ed0e042f885f08be017be2f785ee8bdc0c502ab05ed0bd817ae2f585ea0bd317a4093c5e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20d0217862efc5dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac)) else (if page<49 then (if page<48 then 0x185c30b46160c2b185430a46140c27184c30946120c23184430846100c1f183c307460e03441834306460c0c17182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c30143448c03180430046000bff17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd44418bf412e62fcc5f90bf1 else 0x18e431c46380c6f18dc31b46360c6b18d431a46340c6718cc31946320c6318c431846300c5f18bc317462d8c5a18b2316062b8c5618aa31506298c5218a231406270c4d1898312c6250c491890311c6230c451888310c6210c41188030fc61f0c3d187830ec61d0c39186e30d861a8c33186430c46180c2f) else (if page<50 then 0x1982330065f8cbd197832ec65c8cb8196e32d865a8cb4196632c86588cb0195c32b06550ca41942328064f8c9e193a327064d0c97192c325464a0c93192432446480c8f191c32346460c8b191432246440c87190c32146420c83190432046400c7f18fc31f463e0c7b18f431e463c0c7718ec31d463a0c73 else 0x1a08340c6808d0019fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c86780cee19da33b06758cea19d233a06738ce619ca33906718ce219c2338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd219a233406678cce199a33306658cca199233206638cc6198a33106618cc2)))))) else (if page<76 then (if page<63 then (if page<57 then (if page<54 then (if page<52 then 0x1a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d371a6c34d469a0d331a6434c46980d2f1a5c34b46960d2b1a5434a46940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b1a34346468c0d171a2c34546898d121a2234406870d0d1a18342c6850d091a10341c6830d05 else (if page<53 then 0x1b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d48 else 0x1b8c00d06e28dc414d4370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db91b7036dc6db0db51b6836cc6d90db11b5e36b86d68dac1b5636a86d48da71b4c36946d204a21b4636886d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d88)) else (if page<55 then 0x1c0c38147020e031c0438047000dff1bfc37f46fe0dfb1bf437e46fc0df71bec37d46fa0df31be437c46f80def1bdc37b46f60deb1bd437a46f40de71bcc37946f20de31bc437846f00ddf1bbc37746ee0ddb1bb437646ec0dd71bac37546ea0dd31ba437446e80dcf1b9c37346e60dcb1b9437246e40dc7 else (if page<56 then 0x1c8839087208e401c7e661864c8e3e008838f471e0e3b1c7438e471c0e371c6c38d471a0e331c6438c47180e2f1c5c38b471604ea1c5438a47140e271c4c2ee87120e231c4438847100e1f1c3c387470e0e1b1c34386470c0e171c2c385470a0e131c2438447080e0f1c1c38347060e0b1c1438247040e07 else 0x1d0e3a187428e841d063a087408e801cfe39f873e8e7c1cf639e873c8e781cee39d873a8e741ce639c87388e701cde39b87368e6c1cd639a87348e681ccc39947320e631cc439847300e5f1cbc397472e0e5b1cb4396472c0e571cac395472a0e531ca439447280e4f1c9c39307258e4a1c9239207238e45))) else (if page<60 then (if page<58 then 0x1d8e3b187628ec41d863b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb41d663ac87588eb01d5e3ab87568eac1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7431c0e9c1d363a6874c8e981d2e3a5874a8e941d263a487488e901d1e3a387468e8c1d163a287448e88 else (if page<59 then 0x1e143c247840f071e0c3c147820f031e043c047800eff1dfc3bf477d8bbc1dea3bd07798ef21de23bc07778eee1dda3bb07758eea1dd23ba060d8ee71dcc07b47728ee41dc63b887708ee01dbe3b7876e8edc1db63b6876c8ed81dae3b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b287648ec8 else 0x1e963d287a48f481e8e3d187a28f441e863d087a08f401e7e3cf879e8f3c1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f241e463c887908f1f1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f131e243c447880f0f1e1c3c347860f0b)) else (if page<61 then 0x1f103e1c7c30f851f083e0c0010bd515542be839d8f801efe3df87be8f7c1ef63de87bc8f781eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6c1ed63da87b48f681ece3d987b28f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea63d487a88f501e9e3d387a68f4c else (if page<62 then 0x1f843f047df8fbe1f7a3ef07dd8fba03ee01747dc8fb81f6e3ed87da8fb403ea04047d98fb21f623ec07d78fae1f5a3eb07d58faa1f523ea07d38fa604303e947d20fa21f423e807cf8f9e1f3a24807cd8aad033026d07cd0f991f303e5c7cb0f951f283e4c7c90f911f203e3c7c70f8d1f183e2c7c50f89 else 0x1ff83fec7fd01e31ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde15d23f747ee0bc01fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc8061001707e384481f8c3f147e20fc3)))) else (if page<69 then (if page<66 then (if page<64 then 0x207040dc81b1035206840cc8191031206040bc817102d205840ac81510292050409c81310252048408c81110212040407c80f101d06c62ab880e101b2034406480c1017202c405480a101320244044808100f201c4034806100b201440248041007200c401480210030c56400880090001ffe34507ff0ffd else (if page<65 then 0x20ee41d883a907420e61b14839107120e041bc837106d20d841ac835106920d0419c832868420c8418c831106120c0417c82f105d20b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d2098412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1039 else 0x216c42d485a10b3216442c485810af215c42b485610ab215442a485410a7214c429485210a321444284850109f213c427484e109b2134426484c1097212c425484a109321244244848108f211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e40d59078)) else (if page<67 then 0x21e843cc87910f121e043bc87710ed21d843ac87510e921d0439c873060221ca439087190e221c2438086f90de21ba086486e10db21b4436486c10d721ac435486a10d321a4434486810cf219c433486610cb2194432486410c7218c431486210c32184430486010bf217c42f485e10bb217442e485c10b7 else (if page<68 then 0x225c44b4896112b225444a48940a49224e449808291252248448c89111212240447c88f111d2238446c88d11192230445c88b11152228444c88911112220443c887110d22180a5c192110b221444248841107220c4414882075922064408880910021fe43f887e90fc149843ec87d10f921f043dc87b10f5 else 0x22d245a08b3916622ca45908b1916222c245808af915e22ba45708ad915a22b245608ab915622aa45508a9915222a245408a7914e229a45308a5914a229245208a39146228a45108a191422282450089f913e227a44f089d913a227244e02519137226c44d410a0955226844cc89911312260124c5dd912f))) else (if page<72 then (if page<70 then 0x235246a08d391a6234a46908d191a2234246808cf919e233a46708cd919a233246608cb9196232a46508c99192232246408c7918e231a46308c5918a231246208c39186230a46108c19182230246008bf917e22fa45f08bd917a22f245e08bb917622ea45d08b9917222e245c08b7916e22da45b08b5916a else (if page<71 then 0x23d247a08f391e623ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb91d623aa47508e991d223a247408e791ce239a47308e591ca239247208e391c6238a47108e191c2238247008df91be237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d791ae235a46b08d591aa else 0x245248a09139226244a489091192222442488090f921e243a487090d921a2432486090b9216242a4850909921224224840907920e241a4830905920a241248209039206240a48109019202240248008ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d08f991f223e247c08f791ee23da47b08f591ea)) else (if page<74 then (if page<73 then 0x24d449a4934126724cc4994931926224c2498092f925e24ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a249249209239246248a491092192422482490091f923e247a48f091d923a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a else 0x25564aa895492a8254e4a9895292a425464a88950929f253c4a7494e129b25344a6494c1297252c4a5494a129325244a44948128f251c4a34946128b25144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b) else (if page<75 then 0x25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c125804afc95e92bc25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac else 0x26584cac995132926504c9c993132526484c8c991132126404c7c98f131d26384c6c98d131926304c5c98b131526284c4c989131126204c3c987130d26184c2c985130926104c1c983130526084c0c981130126004bfc97f12fd25f84bec97d12f925f04bdc97b12f525e84bcc97912f125e04bbc97712ed))))) else (if page<89 then (if page<82 then (if page<79 then (if page<77 then 0x26d84dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ac935826ae4d589aa935426a64d489a89350269e4d389a6934c26964d289a49348268e4d189a2934426864d089a09340267e4cf899e933c26764ce899c9338266e4cd899a933426664cc8998933014504cbc997132d else (if page<78 then 0x27584eac3e793aa27524ea09d393a6274a4e909d193a227424e809cf939e273a4e709cd939a02064e649cc0a4b272e4e589ca939427264e489c89390271e4e349c6138b27144e249c39386270a4e109c1938227024e009bf937e26fa4df09bd937a26f24de09bb937626ea4dd09b9937226e24dc09b7936e else 0x27da4fb09f593ea27d24fa09f393e627ca4f909f193e227c24f809ef93de27ba4f709ed93da27b24f609eb93d627aa4f509e993d227a24f409e793ce279a4f309e593ca27924f209e393c6278a4f109e193c227824f009df93be277a4ef09dd93ba27724edc9db13b527684ecc9d913b127604ebc9d713ad)) else (if page<80 then 0x285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee else (if page<81 then 0x28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e else 0x295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f))) else (if page<85 then (if page<83 then 0x29de53b8a7694ec29d653a8a7494e829ce5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af else (if page<84 then 0x2a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f0 else 0x2ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a989530)) else (if page<87 then (if page<86 then 0x2b5c1a14ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab89570 else 0x2be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c4ad815af) else (if page<88 then 0x2c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f1 else 0x2ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb191631)))) else (if page<95 then (if page<92 then (if page<90 then 0x2d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb49169101de5a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b399672 else (if page<91 then 0x2dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d760630b5d16b92d705adcb5b16b52d685accb5916b1 else 0x2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e072a5c34b86170b1a1e5c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f0)) else (if page<93 then 0x2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e else (if page<94 then 0x2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e else 0x2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae))) else (if page<98 then (if page<96 then 0x305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee else (if page<97 then 0x30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e else 0x315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e0c3b987630ea61d0c39987230e261c0c37986e)) else (if page<100 then (if page<99 then 0x31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af else 0x325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef) else (if page<101 then 0x32dc65b4cb6196b32d465a4cb4196732cc6594cb2196332c46584cb0195f32bc6574cae195b32b46564cac195732ac6554caa195332a46544ca8194f329c6534ca6194b32946524ca41947328c6514ca2194332846504ca0193f327c64f4c9e193b327464e4c9c1937326c64d4c9a1933326464c4c98192f else 0x197f32fc65f4cbe197b32f465e4cbc197732ec65d4cba197332e465c4cb8196f))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 17, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6481) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6528, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971) j)) : ∀ i<6481, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
