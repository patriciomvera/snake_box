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
    let pair : Nat × Nat := if page<102 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x1c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c0602019d3291281807050c101e290a032f8501eb04400c307f090107201f0c0303c0082418040303c00829130403019d5b2eab02bb552b4020080501c3041910040432de0266670205030708080a0401f630e601c0160a09070f0803019d5b30e6018040160a10010e0a0302019c2f8502bb01d30d0907020d0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b0803048632a9640a0c0614070436ef100f0520030d070436fb182403090309070203b50818081a020309080301b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050303b1010703ad04031138050336ee04350305040321140321060336f22d0803041d060337820c2518040301b55b34ed1112130b0d080303b00451030402bd33d2205b39050401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c0309050137a401020402040300,560) else (if page<2 then (0x110e050c140b0d070231880180043d3b080c070230a40482020601b433fb01b629120e150808021b02bb1601b119100f070330fa01b60c36070901060809030a09080305039b3a080715030507080106010133d973450107071f0702049d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f0702019d31a801e802080707090f09031c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d377402910010e070331b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070236d7032404282506023484671040392f060304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a40201018090203b1030809270503070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d03150702028d432eac02eb064238080f111f0b03019c31e128561107020f0821071103050e00,553) else (0x20401f09080f11110803019f1031030501af11200110050301c0011f030501c10619030502e9019d32d11f110f07030710010e0c02019f1c44030334e820020401c11a0204019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c03040301e11c0203033a03d61a02010c060201fc030309040201c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200b0403019f2138030433b101b7071921050401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c044557290708022d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0c070301c13b03030402ae0201e01a020109030c09012c5b34ce09080e1a090e0907090b0d0102e9019d2eea03e80b2401020f020408041b0e0301c020100f04030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f10040336a04338040117070c080208010231c604172107018806033c01031c01030c01032f8502b301e11e08040807012d32cf0180700c06013d080236e6052b1421050203db2fb103a310542018070201bb061a2404033381500190030533ad01cf111c031107050800,515))) else (if page<4 then (0x623707071a1a02040121020f0c010201f72f8502b320600187070201b732f45036610502319368184057050202e9019d329128180721470802018733cf58080b090201053f0a022d2f33f1026319060433fe17020501a70a020733d70180080707020f070334b30198010e040301e0100b04040333ac10107504052d32cf01807012050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c050301f72f8501eb44291360280b0c0a0334e24f01190f083007025b01f72f8502b301801f192808032f8502b3018040202706023192743b1819050303db31ff0c0401ac11060301882c2e5901f92ef22b6c2108543b070a161a050219070809081f070a1a035b019d31f61b4005065b019d31f0211f08192721081f0b0236e605300f040336eb2b11031c050233fb300801c7040301af084803035a33de205137050434a601b730030401c027020431e121380718081807035b019d329b7c040401f83291473f040401b5019d32d8073811060301b5019d32df38030e060308130908040332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040401c03008030401c1300707040336f22d0b041805022d02a531860183043420070404892ef202b0030a12090830401f0b04018732ff38019f09110e0821090331861f1c0401a11c0603019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a1708032f8502bb01c106190504019c2f8503a340180f111008036001900f091820010f080302bb01af14030602bb01c0031d04054601dd1801c01602080709090301b45b5a019e2f855b01f001020b01091f19087808080f1302318a0180610304318a7b085e180e0c050800,642) else (if page<5 then (0x1c039020401f1070106040301b22317030401c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a2003040187339d021c124e041b070a190b0401b718020533b101be11030501c00f12030431a27a060838200117080336de24190a12050302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f1801060602028f31a257202818091723050a0204872f8503ea0c38050336f60c14240403028e34e80722180304070231a2572028213a0203080237820c2c0202140601319e5b200907300643080202a5328804082f2029070232c63601080f1a1015130f1128280d022f9002f8041f14240f1a080231865b2011353b060331884f350704311b2108130a0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f0809220802318a01800858180a0602328a5d030117010207080201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090233a01c0464210341070201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201b901e0080f0508030930080f050c00,592) else (0x36d7030413020a02170a050e0b0236974304110c0601141109031f0c012d33e747041507180908032d0b0201e401f72f854f0c01ac51021110031d0f111017110804042815022d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f050302bc01cb2f8502fd024c0718090818180c024330df7a064021060331850185241802021c0401170a0231e628100b04190603019d5b30e672020c2f180f0a0a0302eb33ec03300c0a07100802318a018040200f05035c02fd31d9780f19170a0e0903328a260e0c17110709080230b724740c1c251a0a0708081b0c0136e313090314050301bb140c240402000636eb3c0204038c0c350c031006025a32fb20401f1a0f200803038c044106090c060234d43209140403038c0441060e07060236da250335040303ad0403082d0503601f0908030c21070301c708111c04033191247428251a0a070808030b0201bb061a0304601f06031722060301bb061f1d0218060133d160100309062f07022d32980401dd01ab090c0709031b020f0e0e0236de241a03140916070101c0201c0304039538040612030315080101e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be061427070232c46e0c06402e21070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b0090718081117080236d70711112e05032d33fb01b7030533fb420273040533f930018601300504182018030330a302f043030830a103a310082810200f080301c00120030410570a4f270a0e070334b3774903042d35ae45030401c038020401b72819030435b2350408040436a05f2107071014050800,621)))) else (if page<9 then (if page<7 then (0x36da301d0328050103ad30ce3017100801a0070201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f0702019d2f8602d3370709212027090331b8018037030401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09032f8502a20191430c050334e8070a072005021f01402830050332f003a641071424060304872ee903f6102005032f8502b301804017050331b80180400116050301b7280818040232c668301711281707022f8502b301801f211b140702029059019d31e170030c21070f110b0230a302a34d4b2830060334970807110f050201c11e020401ef010701bd2001b61a080712070301b5019d32b926013007030e090230a402f1017930050301da071f0304030702021b050401d6030710080719070332c7600187030432fd2858030601e430e002e64048090827080433df01f8020501c01f020501885b34ed0208070811080330fc019008292f050402850804032d050403860d0102190607110804048631d97b0507370208080302e9019d32e0091b0c07020107070b0231a93001873a04042d33f901df1208062407012d018702d231a01426350a17300f09180f092310012c5d2d34a57c0711070534a77c07070a1b15112209012d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e13080236da28020603a024020636fa081904060e1f050800,590) else (if page<8 then (0x1801030c0c04090403080802021c01030c010304044003012d32b301f00f031e203711240a0236e3080403040333d9770d060121060203a4180403113f06012e01c82eab02a337404927080233d23037030331e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a0180083817050232b206083809020c070201f92f8502b301804f050333d4371803032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a013297039308091b0c0603019d31a90180401f05042f853f02fc2f18080735080130a302a367190708310703019d2f8602a34d33182830080230a102b31818271107114020330b0131b87a060859050201f92f8503b337040303db31d45b09082f2a07020230fc01d3780e010908130c09081020071f0221120233ce06084f0403019e3190245b190708193f090333ce010631b87a0640170a060231b86f0b0e1f3109070235aa110c04031d013208012e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a93030081878080230b71b02ff4c0601080938090201f730cf0180103137060230a402cd0184010805055b33ca30025307010918200a0235a307020501091b1d08022f853f02fc03053192740c2f1805032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a93030206711070201b733f308091b0c070a080231f320700804024331d9021c1f061a0a080301b401b733b50f2f070a270505072b0c0101805b150c030917070201b333c50f110f38042c080336e6240c1428050600,621) else (0x1b1020e020d053c070201e102060205051c070230b630024e304f0504081002120c030201de020e020d050402060a0031c204052801c305012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e10205318958042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c070132f326020c67050332d470103709050231d901ef02070601090810031d5602530e0102b343020402db1b3d4104022602b31842040402f63d3809520501338e08085428050202ba33bd145324050234a21030480216060436da180409035006012e2d30fc02db583e060332df02db1642281606032e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090130da443c1f20081901021c09084b0d0133a31812025a18040849090136da15020433af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336da0421030436e31309030805022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa0401830128060236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f1015033818070202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f060236da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a011b02834902018c09100f080301e0100807040301d709100b040341070101e133844043210502101040050400,583))) else (if page<10 then (0x1c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d06013801020801023e01031e01030e020803010401011e0102300103101002020e02020133fe1903050741060231a93001801030080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c0380601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04060800,482) else (if page<11 then (0x2d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f1110060402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c020190404517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c06015b019d2f8603a32f3f29070230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d10030c0602019d5a30e7754b160a1005090332dc01cf0220040a060201895b30fc02cd1e064218031c073a0708090f010a290609060516070201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f28082104045b32dd4f0a1109041226310a0501c020020501c11f100f040330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f0803348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080201e330fd02ea6711103f070331a2183f0a072a2e170a1e0a033001a70907180821070401c0011f18040401c0211707040301c01722030401c0201801060f0208080002a301c11e19072206013e01030e0103060220070400,574) else (0x1c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b0333ae297738040433ae2901882718050331bc03f02e11040435ad7e12070920060f080301af12020501c001300e0403634f2907050906035b34ab0801c0040401a70e231104044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027030608018720110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb01804020100602019d31911871373f0a0707090a0235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d01328a183f0a071102150801019d5a30df586805032f8502b31801211d11100f0a0e213f0d0230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060210019f070a040a061d0e050b0b0201895b30fc02cd041a60031c090f290c0333d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e0011701020411070101b22c040e050e060201c0201807040301e0180304030e060131bc03ee11030701ee0280070a2c040f070432f003f33803075a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060334a9780a021c172107050c080b00,611))))) else (if page<18 then (if page<15 then (if page<13 then (0x2d31f11302b4110f121806080a5e0c03400103041c0240203e021e080101cb2fa1018801b63a0107019708025f01031030020220200202380810030140020e030138010230100202100808030101c0201008070501400206030120100f0184040501328c01051008470303180a3d3f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070101e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d30060135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b060201b5338e301008120d111018170b02039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c030040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c03807031e080600,478) else (if page<14 then (0x32dc50301f280502038320181f160a080702019f2f8503b32721073f070131f3120e78040201f90109019501f0010d010918160a090231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c0272030401c01f0f0a0710124d08040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f08013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e3380710050201b7181217040301c0012e030432f004b7020536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f06012f8602b27709404406024330df7a064f1101170c090201c12e0907040332d4620e7018050501e0010e090106050a0801019501f0010d01091b130a1f0a0234a601af112718050333fe3a020401c0270a030401b70930010e050334a601af1127110504019d31a901af08092e0a0718090201f00807030213060235901d04387f070218080302eb33b5373f0a0e05040f090201b70c1e1e0807060131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad0204084740090700,522) else (0x18060100f04040180601c0305018070020601e0100c030306380701048631d908420234060c2513220b0136e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603a5010603a00106039d01060398300c030918060130e60180400719100602542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060133fa0920030533fa1a0807051b1507022ed801ac01825e031b0109050307670c03048931e1045c41050304872d31b604702d06032d30db1f1c04019c21070331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050401d101f93f0a0710060404182504060e0403080301e11b010204033501f901e0030702fb5e020702ae01aa1c0218021a0201090a0201fc03030608050101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090101c020100f03020c070036c6010134e3010133b0010132bd010130010122010101801d020110010101fc03040e040101e01e01090b0501040101020b0200,495))) else (if page<16 then (0x18060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c0109070201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf7e026b06170702027e6010020d0603018060100c03050302bd60120a02010907022d32cf0180700c0606380c0900,429) else (if page<17 then (0x32ae01802808103f090820090101c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd0968180402107040102f060310080201c0300f030301c0350a09040201c03f03020418060134e7030840301f11070131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c060131e110019903022eef02ea4003032eef038a200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e02400301018001032001031001030208020201f00f043804014001021001020220020108180201201010030140010320010302040c0301329c0608413709060104040803012f8502cc0231330201860702451731e202087d290702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100e020f04000180600d060c023f070133a16a060e060502018060100e01053c0e0800,429) else (0x32dc01af180f0a11060240010320020e030132d05c643e0d050101c00f3003061b060230df03d10408070c060236eb3c03090705022004020202e933c618103f0a0605379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902120e0a18040302060202040408030101bd12111f040332ac22019e251a0a07100109050b0101bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4002020382200b02137906012f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f1822060230a302cb0e0130181007032f8502cb300f2107060331e80e0a160a070e0212090230c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac02f06a03022eac03ad022b040202ea202011040303ad020c1f6105012eef02ea404604022eef03aa083e4b050101b50130a202cc020b011005082b180a151218100201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a27050132ae01801f0819480820100900,548)))) else (if page<21 then (if page<19 then (0x19d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e0908050259019d31a9357a3f02080709020206020201c0300b0303040418030136d830020636f018110e01091507012f8503ea02032eef02f07a030332a2374003022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090232bd61020c09085a061f0504380c0232bb7010124e1f09013709022d01f72f8501eb01e01f09092f09025931f63850304007110e0217210c0202ff2d2eac02cf0c10601f07201a0b0202e932ee3f03020401071713063f0a170e026e2f8502bb6858050402a132200717014f200803018701885a019e2f851b02be01090817210f121f27100502a5328604480f09081008026001900f091f1a0f070233fe21020536ef180f18040302e9019d32e0091816110703309f01a90f300a0e090f110900,506) else (if page<20 then (0x711070903110c1b080202a4601f06031c1c070301bb061f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070101c0201c0303060601028e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090231a76977201005025e04018d01f807112a02040f0503080d0201e32d34c7071148060301ef382801980721171110070a024028170505180605080101be1d021c010207070201c02018070302140700368f0101018001012ed41c038a5060050103db328f045c50050104892fd901c91f0c05070f1a19270b0202eb2fda1b5101fc0254070502eb2fda1b02cd0202523709084f0b0130fe02ca10304818074908011b02d1018903031b03d1092004021b02cc02019c04031b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c102010070203db2f8502d8020908131d0709071101071f090c0b30130131f301b820081949060231f06f1009170a060202bf019c2fd2020282040203317f0901260d0133c401032e3380061277050233cd010333ae4f02033398010418374020110500,564) else (0x36fc010701be1d030912050301bd12110f0f0109070101c0201e030403aa1d030912010504080134e807221807031607000180010130a901c02e02080722070231d21603071007080a0802041c02720401600101080102044002012801012401011e0101100101380802013288018302023c0102040415030001872d0187019e2d5b2fce01af490722730c01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136ee042a030123060136e4010534d4010503a10105039637020432fc7d0334040407061b1c040401c30402180414060236e3390301130502039535030404040395380202021206022d2e32b141028d0a79030e360a030390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a09060301b401b5019d32d811101707030707050c0201b435aa070a101c040107070203100d0132ac245c5f081a070107100a020c3303020406020c040c0a0135f7601f060317051f09140a00,461))) else (if page<23 then (if page<22 then (0x31df40037a02040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a020103180700019d5a30f83e0227018107010180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020238082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030102e94330fb3c47100c050314210b0201ef3801c007110f181108032f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a201060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070201804d022f04044001883601051c1e060418600b05018040380601051c07014201b60711012906010e130a010180403807040301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040336fc1d0304170109160800,448) else (0x2d31df02022eef01042eac02f043030231d702f5023c040230a3038a02022505022eef039023030230a3018b01c03f0908100808022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a2010040230a3038a10190705022f8501b301c0170922057908012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e0301019d2eeb02f40109071808111f0a042eeb02f510180811120d0a0e610b0101b52eef02f21069050202d12f8602da21070811100206070a27480e0102ea20204604022eef03b30203039023020303ad02043d04022ef002ae1c460307100404070901260d03028f31c80109080817181012111506430e015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f807020512060103020c30070133cd1051030202d32f8502d91a2f091947080232a738312804012eef03b3020302f0435d23040101b55b30fc02eb600711070918091f0c0130a302cb0e310a0e0908070a510b0201b5019d2f8602ca400a0707090802050a0e02030c240e1e1401019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f060233d6084f07091906012f85028b43250b370e083f030608180d0130a303a3170861100601019d31910180281f0851070230fa01a20204183f0a0710090203f12ef002ca3f040607100807090149020103060e040814015b32ef0d010908220e0711080907071806132912025b5b2d2d30a402ca010d12220e071108090707110d2a110107170131e120018503023288010431db047c04180500,660)) else (if page<24 then (0x34b377221628050132be0e0377392706012ef003a33737210501329118020333ae0612030333b80e6f030240010208200201348818103060050334ab08701f2a050201a0070a0720050331b2018d0208291d060330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f31040201872d31bc03a6483818070210010230a402db01c0030335bc03072a040330fe03d24108071006010830481f07120f070132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f0303202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f110703107040071812071008022f8602a3101c018b1d2b09070901028b01ff03020c110602028b01ff050c01100602081801c00303400103200202022f31970298271711380a0e421701060d0108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d011907002f851a02d0091b01a506012f850104432eac038a03032eef02ea202001890501328a0180180300,530) else (0x1c0402027c01033c01031c0202030102b001c0201e04024331dc020431df40020431bc207d030301c0201c0303200c020e02011b070004b1010134d4350321040136dd010503920105038f0105038b3c030918050131b2018d0208291d0a1706090101bd0a160a18050201c007160a1701051a080033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805010232cf01f807110e06025a33d77908100741070134af13018703022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e7671f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c03015b30fc02f1423e01053b0801348101042f33d4019a03030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040233ef0708090720060234c2087803030851271f040232f70187161a0402590e201828190600,417)))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then (0x32ae48380a36102f090810040b012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050230a35b01f001020b01091820100f096a0e022ef002ca2047080a690702019d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e0103020201800301018a0a0401b20a041c10050a09016c0d0120010201fe0109081305020401020240020134ec043e03012e349a650a7207110d033d0a015b34ea04033b05010180601f0603083507011030020101ff041e1a04025b32cb0401fb0408090f0c0c260b0101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801403e02020180601f03060833070220200202600103201e02023c04021b0400,482) else (if page<27 then (0x180601f090906290702019d319101804048050401c03f06030810011f080032b2010232870102173285018003012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101fe0105040810060134b1100f0301039023084f20031e07000180010134e801031c0440030103f0010204023e0301200103040838030120010304100202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f0701028b01c71820111306011010020101cf102003150c06012020040301018061021c03063807022d2d01cb309372026c100f09012c1a0a1703100104ac01020180601f060b310602338f6030072a0502038d0242030436d8023f03041806022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e101c0600,481) else (0x359815019b030634a5047720040601c31c2003052d35ad018b0918030c030609030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c57382006042e01b633c90c7207110f180a0a0335aa08380180040534a30608783705060434a30e77111215030205090301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230cd0199100f300a0e07022c5c2d31d7018a483840201f050c102007202907091301308501f601f1182711070504200a000180010135d81e384704031e0240030102043c0301200103020838030120010302100202080830030101ff050c0d202206013e0220030134e8437e0a080d23070201fe01090522111f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020201ff02160626050301061e1d030418070136da221d030913060132ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f03032020021f0400,531))) else (if page<29 then (0x1807f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101b543319742021c300708020180601f0a080629070132ac01804708302106010180400b34031e0601019d319101801828441c070135f760031c06031a070335f760031c060b12070301b55b33e7600324100b031b0a01318a6f200305318a018708022f200602318a018008391f050202eb308502e73f1107101101073f090c02432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c04035b5a5b32ef0c0109081f1137180702170a1002018040013e050517070135f7630c10061d030a11090132e102c908018841050202e933c610121e38060230a102bb01802f18050330e60180430419050235af3c473804032d31bc03a7470805042d34e347030530060301cc2ed71a01f168182720090f200b0330a103a328071011060401b534a53c47040601ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050201f72eac028b01804048060333ae3a0607111020070335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f300404338a02b0042c02085620080402a532860408400f09070334b8757c3f0405018a34a5040187040635b03b450a30050535af010734b07d019b2003060810200900,630) else (if page<30 then (0x2eac03ad0204570502432fdf01b7090f1101170708500b02712dfe03bb030332b20e020332860104329c020c03032eef03b30204329c060204328801050204084f04022f8602ca20291e080a070332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f03031731a24018111126070320202003010701090e02170181070202b1261909080503019d309101c046030770070234e70b0769040233862d0b0721481f07010180021e0301018001034004020202021c0301018a01020180010340100202020e0202040c0202080810030113381070040233840847090847190721090002e9019d329118101860070130a402ca1f204859060132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f4011072008025a025930a402ca201f190f120707110f0e025b5c30fd1a02b0020c121f053c0b065b5c30fd02ca0e121f03020c0710120d075c30fd02ca0e121f28080a0707110d0d035c2d01b530a201d2780f111f190f120707110706023913012d01cb2f8501eb0192024c1f09090231ad01f0030c090830301f03060b025f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f090137090102bd30a202ca200817190f080a0707180605023411010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040830200800,569) else (0x39d0403101105020394090c03180920070136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060202cd3e050330050401b70a260a0e050231c2027701051c1d11080301af12020501b70a300707050235aa1237030434c90f053408010605080102e9019d2eea048e041407020f02030b0101c0300807030224070001c03f0307040302ca430607018f05010180010102d0182a0678050132b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01018b01c018271805042704141809670601270414180a66060132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020430a402f043030428082f030231e40718050c2d060203b10104102802022f8602ca204712050331f0054a0a040340031518030726070203c40103254002010404380301020e0202040c0202080830030131d702f21e7a040230a302da40086805022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c02045720210600,465)))) else (if page<34 then (if page<32 then (0x1c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b4010240010308040c0301041ad00202041acf02024001020180700e010917060210010230080202020802013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f050230100202300e0202380802023801030801f702051a082707030806020301030c21200127060036e1050a180623060136e1010603a20106039e0106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e010108040321019b05022d34a107111020018f07023c0102380802020404250300028e31d901f00f21203c0c02220a0236da0c09030434e04d0190030536e3010603a40106039d0106039901060395010603900804032120240700,366) else (if page<33 then (0x30bb02b81f02380771070133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f290f69070130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090134aa0731192105023288380401050203190c015f0b0133c6225e0301348819210f50050131fa104148040101e15b7131f01008081031070809400d0101f008020506020703023c06012eac038a105633050101b55b5b30a102e3081f2911070721300d015a33a026182f1029070101cb30a901c0032e303f07022d5901f731e9070702212f010a0c04250e0201f0080721040201f00f02050609020501f80703021c20060132fa310a1307045819080132fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa107613040133b20971030337092051040302b31007201a050a09014706120c0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0130e101c829060802021d080431fe01c828010e090315160a080b0132cf30100183040233977902026f32aa205906050132d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c0204280600,536) else (0x36d30c20030101e334d70703021c1f070130e203ee08300402308803ee081020050235aa0809101718060135a301020c082b02130801319c435f030240010208100201019d2f8602a3280f1006033807121f08280f0f015c2d33f82810304807035c2d33f82b02047807420902018d01f90608090e2307022d33a901f80721050301f807120f21050235a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e707084105022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e070707014330e570503807051b1424120b02400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277280600,465))) else (if page<36 then (if page<35 then (0x3381010332910180060c040271329b01800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a75f020234aa092f19211e060235b2721d030235d3010334d0010333f6010334dd7a020334b301045d34b1020433d70104037710030231d908780f040234b3010401e333d5027e040335aa070903022d35b0020334d8010333fe010331d9018702030134a93057040308010335b1010434a901860108040201e334ce090740050110010308023e030110010308043c030132ee103060040202eb30a202ca20430412071f090232ac018047183805012ef003bb0a0d1e050202eb32ec204712071f0632090133ef0106018732cf01f80711050433cf08701008070731080134af020c6407070218080235a307070c0e05022f32cf018573071107092f09012d35b8020301e334de020334860103358c010433d70187020335b10104039709020308200202021e0202041c020201b432ee101001871120290800,411) else (0x1fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a200602070132d7780870081004171d012f0b003390010232d301024332d102024332cf0180030101f00f020401fe01091820050131d76b3f030232c2132c0c0401338a01044532c70878082e060031bc3e02019204010180010131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b0401019d31e530020a070c0c0a4d040a0c0131fb430c3a07040601349001027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d33970c022c0500,407)) else (if page<37 then (0x32c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad0185080918011f070101862d31cd5e018f0a073f0a070f090c0301f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c0780843041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f0402019d2f86028b651b40071820090234a5021b682117060201ff030607040401ff030904110f060230e601802f14040811070101f730e1019f0838110f092e090201e0019d30e101f00106080918160a0231fc01f00f09180102130a09012f86028a019f08191f29070232f37c0708091818070201f82f851b02880c0c1e01090817210f121f121509120235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607020180403f03020408070131f32071030232840f280742050235aa080801b0040335ad023c7f04034330b701a2021c050431907f2008190504432fdf58682001170711080a0430b85868170a1e1101073f0a03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a7010901882d34a3027c07080918180107300d00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c2f0200,590) else (0x3d9010502bc019d31e1486705022fa002ba35030205175f080235ba48184f040230a303a322030333c6180a4504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f03031030020231f201d429020c0c24070201bb440908101b060234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c6373007090501400808030134a220204838050301b532eb0f31192f110d1a0a06310c0031bb0304080903110c0801900a0131c2310f0189040131f3120e78040133d038192104022d01cb30872901901001020702031108010e091f060212571501018858338e1040115007012d592d32ab018f100849080401862d32ab018f0407339f1d1040110f09070201f00f03020438060132ac018047183105015b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f050517050235af7c0f09031520300800,500))))) else (if page<44 then (if page<41 then (if page<39 then (0x33c31059030202b13f03070406010d1806130505070a100a0305040105020a060109560a02071127030205070722470a0201b70a07070907120e1110180a0c01712fb2019501f5030c0c105c040a01019d31914a1e181706094a1e18090e090712073f050402360e00018001014201014001010a010101a50802014040020201c1370721210502780103380802020404020103da010303d6010303d3010303cb040333040036d703041e040436d70107038c030919040436f8010503ad04020436fa021d030336fc100d030905012d33eb018d02200e3b07080201804f20030501805f10090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a303902b030330a303a3020418181f0302019d018831b01018050233c6221540040110043c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a10310500,443) else (if page<40 then (0x33b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c070960080131b601c03828015f060102b2232005110603070a560a0102cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e10050331b601c34d0d040302b803152a1705043c01070e2e030707090712080201b7182603057a01b71b230a050401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e13080331a40201b00e021e110806021101510d01018733d0050c310707220610102b0c0131f006030f2907392a080133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f0a360900,583) else (0x39807051a040401f807070a070702041d090132f95506570402338c42061f3805025b01870233c90185080927080232f3018308102005020233c9067806050401b632c9018006067201051c090301fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d06022d35a4060816050301ff0e0a0c040333ef01021f02011a07022d33a901ff080404348821780e011906035c2d33a901807818060435a3010633ab01072d33a901f807110504019907070a040433ab01ff080910050334a57e07130e050333cd0183180904035c33c90c7904075c328701c00e121f0504081027100806030f0301e332cf018078180e0217080234a50185180a160502018d01f801060809121508023485018006731e0c140a0801400103083802024343173085019f1e410712460a033e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e04035d2d34a02020410f161d0902420180360710020f1a080201fe01110d0a19060201fe0111170811060231d901ff211a0630071008091703070d0135aa1030481e1d0205080135901b027c0e050435a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e070204010201fe01061b031d0304080130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c0600206348818103069050333d401f807111020060201f8030413020a02041c01370b0004b1360200,564))) else (if page<42 then (0x1f807030e13050201f80711070c1d060132a4200180410f0f050c080102bf019c2f8502d8020918070910071012460e0203f17130cd3c1818103f0909015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af010238080180030140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b3171030040332ac245b2008194907012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030135ad020183030335aa1030030435aa202048040333c9020c6f08113107010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134a2103069040234ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b0721060235a30711030301fb04080910050208105a0620050334ce10111f48190807025b33cf0f2020292607035b32cf01f807110e06035b5b33c90c720718020502210b01080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f02041d370800,516) else (if page<43 then (0x1ff0c1014140501329b0e67030202f0331057040238080201040101019d31de7a3f0139060031bf0450280a05022f32cf01970810311807033e0a015b01b5019d2f8602a32801020b01090d1219100712110332c401800f10021f060235af7c07030e050201f80703020c050231d9780d030301f807060b30050133ef07031504035a34c90206018732cf01f80711070722080130a102b30180083805022d31f101b80187091926220707050b0301f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030434a240020535aa202048040435af7c020501e343328b01212007130f07070b045b2d2f2d319702bf093f28020a0535a30106110403339e3111710e050301f80705030401ff03020c040301ff060b030335af01830205018831bd1b02ce2c08381808090a0377060308040333ab01f8070a0710060234ae106519040301885a2d32cf780f092c040807220707120f0301f807050d040332fa01f807080a0f060235a307080b0e050201ff030e030d0502038d0713020c05022d5b32b301ff0918203007090535a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07060534ca06110e04030188018731cb018478030c092c040807220707150a11035c33c6211f4811060533e76007070a08060220090131b801800839040201f807050c040335802d0183030501fb04080911050234a24048030401f9020421040333d401f8071110011f380800,567) else (0x1fc0303012c1106012eef028b018523183f0602019d31915f211f08200830090201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206016a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b070235a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101807c03030301807e020401fc02012120050131ba081870091816070132c208022015050132ca02022013050103f02ed51b03cd0203080223120a0131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e0370918085106070102bf32f07c010c0233043a090001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020390400,512)))) else (if page<47 then (if page<45 then (0x32a7102831040134a3013e0504010e2217090201ff0302040830060130a302cb0d02102127120e11280b012ed44302b34828202107010110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601056502144005000180010102043c030103f001020404380301040c300301019d329b096c040230a103a20266040240400202023e023f040001fe01050408050201fe010c053005015b32c8018e2226280106030d2b0b0135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f110701028101fe01092f09060134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005013801012d2d2d2fdb019f1c301107580a02404002023c040201018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc0303011d050201fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc03111304193c0700,522) else (if page<46 then (0x2fac02b31020090503020b0109180f0306080301c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e12013c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b650901030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b070218070201c03f030e04035d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a426190702080603019d2f8602cb1f060b19070431ac01c03f030502b126190a040426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a10070402a630d60117021e11090502590b0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040207029d071f19071a070330f301f92620040501993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906120702221d030e100109084e0901019d30911801c02e1109070331ad01d00a0e040501c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e480801180e19070a07090502120a022f30a25d3004018c670704019e2f8502d901091f1917080a0a021f031d0a071111070802019d31d1180e200a07091801470b011f071909082a060232ee0e01291f1112460801019d2fd502023801c003041f021e020711263a401100,618) else (0x1ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f06022e33fb081006591116080233e967110e040234d00105018732cf01ff11070719070134cc0c0c0c040235af7d0c120818060133d40104318a0180083804023384500828122e060202bc30a302da312712060402bc019d2f861b03101d10243c019e010908050b030d1007130e010e180334a70c700721050234a7040182030301fb04031e040233ab01ff080217050235af010501b533a97c030534881d018303042f32cf01851367050435a401052d33a901f906040435ab027e0511050333d77106090805032d33a901f8070a0710070234a77c07070e0c060201e32ed302cf190e09081f18110a0701e32ed302cf2709081f180809110e1806030f025c33d710064120110e02170a0101fb0411030301ff05030911050234b3772101160501318a0180082f040334cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070135af01891203035d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f050201af4d030923040c07012d32ab335301ff0513095710250b0c012f8502b30180400f08060134b21001800303104828101807410700048a010133ac0102338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e70400800,540))) else (if page<49 then (if page<48 then (0x44019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c0301400878030140100202020e0202040c020231a937290707090602080870030101e301f631d9183867060140200202021e0202041c0202101060030103db2f8502cb030a021018181812460c0101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810490502019d31915810180512100909073f0c015b34b60864023e060103105f04040202023c030134a30e6f08040202060202040438030135d806185f0937060135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d35aa03020330060101b6019c2f8502d9010908200f1107120e11270f0103d931d95047040235d80677030331cd02830816401a200702021e0202041c0202318a018008170403081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f3039070201b630a102db2750050302d22f8502d9010928100710120e190c021067070909050231f501861206014020070a081f0b0101fc03030618050201fc0309081005020389030b06060a1b410800,502) else (0x31a701e00e0a37120602338e092807090f0a070201b5338c290807090f03073f0a0132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07013384403703032f338c092807090f0a1509034031060228050101f008020506020703021c06013393014039090f060133964045030201e0180703040612060103020c070132b601e0031c0405018a308d02d0072a10050a03063c0b0201e0100f030204480700018001011001020801020220020104a01802012001020801020210020160200202101002021008080301018004040301100e02022d328402a70806425707031801030801030e0a06050403020602470400018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a463208022001020801020410020160200202700103101002027c0408030110100202100c020218080202080103040404030101d127020301e01008040345060007071a0f1907051d43440a00,397)) else (if page<50 then (0x19d31d9503f04025b01b333c6030434aa50221d040232f50878030335b250300f040233cf06027e0905022d35b0020333fe010333cf010432f50187020334bd02730303368237020335b101040393010434a9060180030401e3339836010820060108021e030108041c030130fc02d813483f050233d4130186030335bf010434e801045b34e60204348e010433cf0197020434da3037070110060108020e03010804020233e9630c19030c06011b02cc02018c04031b02d1018903031b03cc020c04031b03d109200402081802021b02d1019903032d31ab01f0010e09384f08031b03cc021c040332c51b03cd021b0503101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030134a906122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e40480900,405) else (0x40808030131d501e0100f41011620080210100202700103100c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c060678080132ad1802e5083875060101db150c03031d060301e7090c0309171c070231fa0201de100216270703031107150309081f0c450a0130023e018c0311030409020d3d0c0202b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c30400b0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd040301e32d30b51b02fa401302300901181b03d1030218038666030230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050104010202100201602004030101f00c030301701002020c0202030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020331d908018720490500,539))))))) else (if page<76 then (if page<63 then (if page<57 then (if page<54 then (if page<52 then (0x2087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030102040c03012001030208080301600103021e020210100202020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e0601380a070201e0100e0146050301f00e01054102390701020c090a0f0247380801018633a3200807110807220f2a4e0c0003b20102039a010202fd01021c01030c040180030110027e030120010310087803012001031040020208384003010c04200301100103040818030135af7c0609101406011010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070104020e030133cd019f030d04015b34e604070905012008084d0400,413) else (if page<53 then (0x39801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d0302349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c025b319702c80711073110010e230b02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a03032f3493020533e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f03021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a0010220020e03012004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c03012001031008784f0400,410) else (0x34a22068041d050130a302da3127120e11070201f807030e1005012ef01b018801a70f311810200903018901b5019d2f8502d90109082010071009090e18100202eb33ac100710120e11080301ff030509070958070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722070106022003011c01010801030210100301180741370a05011801021e020803010401011e0102180802020602020101f8010611040333c906087010081001570900349c01022d33f1018003010235ce1a185205015b028d2eef02cb0e01090718290712310d0101e333cf01800302028f33d2790422050135c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f302018003012f33e60810311f250701038d04030c15050104030c0312050101e134e411540400,428))) else (if page<55 then (0x2f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea4003032eef038a20083e050131d940103604012eef02ce0c190b1d1007080a0a022eef1a02e120100f09012c0901020220030132c443280201fa0f30180907120e1e0d011801012eac03a3102716050135af7c0f0c0a050131b41c2047080a260608015b028d2eef02da210719100f0a27050c011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f0701300a0e03050a070709071206020a0e10080a2e060108021e03010804020202021c030108100202020e0202040c10030130a403833037040260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d001045b34ce020433f6010433d47a18070159060032e102c9107821580600,422) else (if page<56 then (0x20b1111071217071209025b319702bf1704055b319702c80e1138060301a001901f090f19100f0803011e0a073705045b01f731de0110212707042e2d30fc02cb01021c070a161a070c045b33c7031c0702081608080f0d0307060b0f0a100502080a0d0201b430bf02bf170a0741070302b00e010907090f070502b00e0a07090807291809030b3d4801980e11070a161a0502110d031f05020307160608011e05020b150a10050a0901270d0134c20103135a26030118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0101e131bd01e1020d0f09083027190b0130fc02d3186804023395016118040134c2010333e76d020234f0066703025a1313030133c7030b010808071129071215120d01319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060135b20612383f050235ca6707010809060101e130ed5046019a100f0702080a0731995046019a1f0702010304161a052211081001045a20030335ca6e0c0204600600018001010404180301080810030103f1172ed902ea1f025e07022d01cb30c001bf041d100f090126025f0d0001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b060234cc0103041c0403012d03d92f8502cd02019b06032002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee5b0300,576) else (0x33ef01045b33ed0110040202e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b060402b00e1109010a2d013f09010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d080101e01f060338050301e01f060b040401ff0603083005030199030b11070204041609040196019a0e1104050b07050196019a0e110705080196019b0d110502020803090546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c801103004025b31e701e0031c070406080401e0031c0c053006030c10090b2d07390701338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706400208310801011e09080f2106051f03020c121e0109082e0a011f0302043807030e2809015b33c7180a0202030a04200a033818020301020b0a07090807120707220c020711070c050711181909021f0908010e0a181808025b33ca2304120c18071227600b00,598)))) else (if page<60 then (if page<58 then (0x80802020404020102650200339e420183030134e801022d34bf02022d34bd0180030135a406021304012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c0402018833d7018003035d34b10c740a0264070031c2019802010386010202ea018002012008780301080870030130fe02d208161a600601083840030101b534a5047720050102021c030101cd2ed803b21f040235ab027b030301b531d601b10201a7170207170a070808120608100202060202040418030102e9019d329118370502280102020e0202040c02020808106104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c600600,377) else (if page<59 then (0x20e026f04000180010104020e03010408080301040c046d040033d1010301e333cf08018704010180010102bd32fd0203019c31d908285f050135b208480302019d31d93003032e01e033ac03040328203f040133d70277030201892d34821801310f2010090135b2082850040235b23020300f050108020e03010804020202020c030131d908483609050101e333cf0187030233cf050182030232fa2b5703020808020231d602d30828071039070302d12f8502d3080f08402107090235aa01040394070108040102bc019d32a92f090706011004020202020469040002e979020102e92059030131e01018080b06110e0a0e0a0201b730a202ca201f190f120707110b0130a201d17920380f120707070a680c0001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102060267030001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01010801020c0408030104020a0208680402020e0a020c04650300,425) else (0x349e01032f33f10261040101f72f8501b301cf1118072608010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040134af020a0274050131c21f0169040130ff01f001132319013f080135b1010433ce104003025d34b8202004025c31d701f00e061c200739090135ba6020030101e3329f01f00f180a17070134a9087803025b34ba71030235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c0301040408030133d4024016026f0600,442))) else (if page<61 then (0x1fe01212040050103852d133f04011b02da20401705011b01b201bf110f0a100f0a0d7a0b000180010101e133ad0f04085c06014f01012c01b430a302d9010918100f080a0401a201b7010907310710120902019d2fb41d040c28042c08019608010908040804100602081007080a19021d040c28043404019208010908040804040c060a140b09010e18011c03c9020232e1038b3e030232e102ca0e0109180f0908101f080c0102020479040035b00102358701022d358502022f3583020234ab0102018934a902025b5b33cf030203ac31d90180030101b633cf067a040133cf12026c040101895a33de0303015a33d6030431e00820030230fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e10080133e8203a0302339520111012050231ff01d0101008030441010f780b00018001010206027704000180010104020603010404020108020275040035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a267730400,498) else (if page<62 then (0x2cb26190908101a07013f050507110613070101c020180711050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f0702013a07071005032eef02d91a2f0907080b080101c020100f040201c0201e0109050101c020100f040201c02018030301c030020401e010080703050101b532fc0137040632fc0a2e0208072107020e012120071a07020186090001800181020031d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070103f1432eac1b02b0010c12090830240c0133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a090202ed30c20c01f00d0221031d320a022d32f902b707310a0e2b08025b2d31d802cb0e01090806020f091007080812110302d32f8502cb030b0121031d100f090c0432ad3301ab0801b806020c0c1007080809080109027c13000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a2046050101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc032120407a0600,565) else (0x1cf0108019f1802201805045b32af01b707231706042f8502e31028070907070301c0380205121709060106060301d70a1a03041a0501040611030408030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f0807083008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f102086a01e13f090810060401c00f120f0f0503019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160307019d31d101020b01090d120f0a100c050a01b60a20030d050704019d2fa002d70a0f070a1002030a0b0310018d01c00102040f0a07130a04029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a02550401d205051404070438050b020b0c2f0703041d040101870a0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e022032070135aa01020c0918202a08012eef039d0226040130a302ce1c2018050202bc32ee01020c21161108022eef02da40080402338627040607070602010202350b0423070101c0300807040201c001053806012101860500,535))))) else (if page<69 then (if page<66 then (if page<64 then (0x180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e01006050198070e0c040501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f01990711100f0604019107071a040602b007070a1008071130090230bf02b00f030801e10e02092d2f2d33c8020b0109100906010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901087901c0020701b101070f0302042e050631d10e01090714130208070a0301f10703042105020804030d090204251c090203da2f8502d901082019101809020a350505070709011709022f8501b301c0172805035b32af019f1f3a050402ac07180238050401b70a020501c0013703042f8501b301d7041d07110101870900,500) else (if page<65 then (0x9100f08110504281703070717060302ac22370304080f041d040402d9082003052f8502d901091f1906050708090729050609100f110810060402e120070907050302ca20410304100f39030412200703040b1d100106050302ca49020501d70a1a04040302d90804200c04060402d4042d0303050332fb11060a16110e070402b423020b131a0605090e020f0f0a10070501830201be140c030e0905020a031a1f05010805021001d010080a07063107090201a71a090633050301e0031b0102070603038902081a0403050a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100404220708180405330c0a0e090f060332fa29080a0e100807032f8502d9220315080a060806200b0507030503070801019f1031030501c020020501af121f030501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e010238080201870400,461) else (0x5b32f901b7390f050301b709310e040301c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f00807030213060231d802cb0e010907061208055538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007036001900f09073106056001900f091820030d08030f05230305190f20030402cb260a0f07050501e7040311040401913f0a03050707310307050504060e03042d34c0020807090f190405019d30a901ab0c09072707060a072003040a07090f090201c31a020501bd0a160a18050301af1120070a050331df1018080b0608090803019f1e2a030501c0200717040401a8202307070709010e0902028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060434a60b0110072011070534a30e01100720060702ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f3005030702dc0205018d0401cb0424050301af121f03042f8502d911090b1d060418021717080a01870700,509))) else (if page<67 then (0x100f12030601d80a02063801073f0307030606070709040301c033020401b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e0106070201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a060430d60117110f0a07090502120b0130010220200202100102380103180802023e01031e01030602100301029e091e0108390602029e2701081805034201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f060302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c020020505051008071118070401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504041b1b680401d317020c08040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e06021b01a201af080a100f0704081c0c030430bf02b1090e19020420080332a101c02718180a01870700,496) else (if page<68 then (0x1a02b106120703021320090302c910111e040302c9010602bd01061001b010210e050302d40e2a07050906032d32fb01c03804042f8502d9011031050402c9070829040432a101df02052f8502e307181905042f8602cb180e19070a070401c031020502d921020507301203050e10019f3b07050525021a06010707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f02051008010612050402b00106071a1a0717080335b80108081805055b30fc1a02b10f0907071119100b0301b0071831040401cf010701b70107019801a618022f050402c9010602bd31020501c02102050f3003070e05042f8502d901091f1808070402b30141030502c9010602bd01061001b038030502cd010601e901061001c0020601a618022804052d34b10a0e111906051001db0d030502fa010602ee010602e501063e010601ff030e0b2a05063012070709071201870800,439) else (0x2d32fb02062e2d32f901df0405338701d00205019f29020501c31c1103045401a803180407030c0c0920040604019d2fa1018801a80e01211602080a03070402a5030701c107073b04040a0e02080712060401f201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070133d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e230602080d100f2005030117020807081807035b32e001d03304020f07032d32f901df030501af30020501f0030c0907090f070502ab1802080a0e0208071907031f090101c0300807051d06010117081f050506070731030205070709190a0102ba1509011127060202a022201c040201c0350a050c07060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f010417011807010c10030503042c070232f002070509110703130a13160c0101c020020501d7091e01051306012f8502cb030b011018070301a31e0204040d11030402a718070e04032f8502cb0e0a0711060402be0a0e0a040431a701e00e020807060301e00712030402a7150a08060503110c070804300602029e1e0a0e121e060203da2f8502cb0e011018181809022f8502d90a18071b021308022f8502d901090738101201870900,505)))) else (if page<72 then (if page<70 then (0x20b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060102e920020234a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b00f09030d080707032d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e120503010e03020427060401b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302b00e010907090f070402bd1002061f0208071905032001c018070514060301c02b0d030301c0032d08072201870700,506) else (if page<71 then (0x1b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102b13f030e07030618080101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906045b02d02eac2302d005052f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050302c9010601bf1001b0102f050402b401071001b0102807090711080102c9102f030501a201b20e310e050502c42807030d050301c038020418070804290504029c3f030e100706031f1a0303091504030e0901380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a0e0702018d0401bc04120a04100b0902308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336090201b72c040c03030603030a080b01019f2808210404019f1031030501c020100f030601880700,578) else (0x1e0100c030401400103200103100202018d040001e0100c0303063807010402a606022e02052e0801030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b24040d0501019f1c41030401c020020501c11f1c0309050201c0201f030401db2103030608060101c020100f0302018c07000201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c03011030020220100202380810030140040c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050120040401890400328101d10f1003050741080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f031d2101880700,441))) else (if page<74 then (if page<73 then (0x300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e1605051f03020408121e0704019f1e2a170109060201e0031b01020706021902f302072d02df041a010306070201c0201f030401e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c050202f404030904030803018e0900101002021b02d1092004030c044003012001031001030408020202063803014001021001020420020101c00b10081c050108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e03010206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c0300c03018d0500,414) else (0x30bc02be12030732fa0a0806020f2007032f8502f32708040330200410040201fb04030d040240010320010301c0201908040202d92117030302d908180810050301bf1001c017180907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030120010310043c03014001021001020220020101c01f110f051d06010818020101fe01091b040240010320010302040c0301040408030102e23e020220200202201e0202319601f00807180502300103101002018f0400,457)) else (if page<75 then (0x20200202018731fa020330a1010401f72eac038a03032f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020402dc070920040101f0030c091b1d1f070140010310021e030140010310041c030101ff090310251b0601319802c927030308040321031806022fd81b4f01fd020903090c20130b0201e130be02e80f020f06027901e702080e05026f32a00203400103019d31f62a0303100103019d32970908040233c907181819050331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100305029107090f1910060201c03f0505080f06020e2908030213090f080140010320020e0301030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f30030223060202d9170a1e040210180801910400,414) else (0x2c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040202cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f0302031040070120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d12903032001031008020202060202040438030132cd402001910400,404)))))) else (if page<89 then (if page<82 then (if page<79 then (if page<77 then (0x2bf020407030e060201e01f020501f80703020c30060101d7101811072906015b01f72f8502f52e10060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f03020401980700200102080102024002011030020103c010020133b5180803014001032001030204040301201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a380602241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090201b70c1d180403100f1907030607070202cb28170321040301960800600101080102044002012801012401011e01011001013808020140010304020603013c01022001dc030a13060e330802380802020404020102c40933090301950600,427) else (if page<78 then (0x8010301b53393020402be010502af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060120010201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e02014f3c26019a03112b111709012f8502e30711071b0213080110010232ef07090f072908070201e4308d02c90e11050402c9100f19040332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a20030202a8021e1d0a0e0308080102bc1d020301e107070119050301e107111038050202bd10080729050202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d9210e030302d928020402b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e01807113001980600,472) else (0x1fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c01031e6c01c00f111f210102020a0101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b3010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070102b20241050902120701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf01045b33e6020402ab11070140050120010308023e030120010308043c030102a4180d0308340601338e180202338e0612030231f302b007071811060220103001990400,391))) else (if page<80 then (0x1fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c060102b41c03080927060140010204200201100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c0328280d03070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f2106014020019b0300,445) else (if page<81 then (0x20023e030102023c030120080202040438030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e030140041c030140100202020e0202040c1001a1040001e01f03020408300701018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f0405010e03020c100f05080401c03f0302040503018b01ff060308050201c11e2005050710070121171803024e01fd3f051305025b01f62eea370c641801a80f30090f0c021a02b118270404018b01c31c2011070901a008001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128060101ff0504152022060102ea2102023e022003014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f05040830019e0700,441) else (0x2a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e040434a30e01050616180807090201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020101fc03111037050102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090102b81138030301c0012f010707060201c03107010605060101b7092718040301c030020501df110807030201a4070035b75201a10300,425)))) else (if page<85 then (if page<83 then (0x2c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e020132cd01036f31e040030230100202019d31e0020402bb010402ac370203019d3290020402e3070908040131f302b1020b01212007022e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f04190802028918070514050201e130be02e8030401cf29110303080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a0707070901010e09181908060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e0202380103080802023801030806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af080601212001a60700,399) else (if page<84 then (0x19d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b1010402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e06012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090502437c01b7092702070f080102b0010632ab01f807071a210e01a90800,394) else (0xc010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a17101010060102e3010402e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20c0201ac0400,419))) else (if page<87 then (if page<86 then (0x201fd020403053302010a0a0135b80108200f0502019d31e0020431ca010402c0010402bb30070904010206080301020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b3020730ce01f1020c040402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a0b060206080a0f0820060101f00f0504191f060101f00f03061b050201f3010601f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f09031605035b32b101f00f091801021d09017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c091305030c0602040809100b040811080132ef0f050718040c0d0801030c0903090c140702030c090304141107025b34a1030c0c090c070d0c0a0101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021001af0700,513) else (0x32ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a0a0601083802023e010302a607031502190208080101fe0105011b050301fe010e0a0905030501050c070320070201fe01061c021d060201fe01051c0719060201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917060302b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202041c200301103010030140020e030102020c01b10400,422)) else (if page<88 then (0x1fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f807030202013908012501f803040701020235090101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c9010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d01b70800,505) else (0x1ff0c1c080c050131d101f8070817110801c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc03180414050201fc0318090f1106011401eb0a0a0d03110c01bc0900338301012f85010201f72eac039003010202400301040103022020030102f520080e04013c0402010402020101fc0102110729060201fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03212001ba0600,460))))) else (if page<95 then (if page<92 then (if page<90 then (0x1e01030e0208030110100202100e020218010308080202080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200206030110100202100c020218010308080202180103080103040404030101e0100c030201db1d020301e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c010701f808090e0217060101fc0311130414060101ff040810040301fc031804140c01c10700,353) else (if page<91 then (0x1f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac0718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e0051307040201e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021001c70300,348) else (0x201d5020002b004031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041806016b01e01f03020406026b01e01f06030801d007000e02200301100103020818030101fe010c02101206011e0210030120040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120020e030102cb030309100302040b09012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c0901180201cd0800,358))) else (if page<93 then (0x40c02020808100301021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c0402011e0102020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120040202020204030133d001045b33ce18030302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f80601111001d60600080102042002011e0101101002011c040803010601011c010218080202040401d50300,360) else (if page<94 then (0x404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601022d34bd02025b01032d34bb020201e333e10202338901022d358b020334b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202101001df0400,312) else (0x1ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d02000288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c030102080801ef0400,291)))) else (if page<98 then (if page<96 then (0x1c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ca010101c6010101c1010101be02c7020001d0010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001c602bf020035a0010101e2010101d9010101d6010101d1010101ce02b7020001e3010101e0010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e302a1020035b8010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef029d0200,282) else (if page<97 then (0x1a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f10200019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001ad010101a9010101a602df020001bb010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c4010101bf010101bc02cd020001cd010101c602cb0200,282) else (0x1870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019a01010195010101910101018e038f020001a40101019c01010197010101940101018f038d020001a8010101a4010101930389020001930101018f010101870381020034d801010199010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c02fd02000195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f90200,281))) else (if page<100 then (if page<99 then (0x6701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b039d0200,235) else (0x3b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb0200,216)) else (if page<101 then (0x2b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f03f10200,256) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005935c90200,78)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6481 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6481, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨380,0x1babce8092c3f80f307883401920c005802a413209604382000d205802080e006200a,60,0x23e45494a2e920c162c53e89d30729249c4ed859a8260213e44a08b1159e19d8137826b017c30ee6284c4c9896312a0dc4bf70373095412a0641000f2fda5e18bc3959615f23f3c9b5077209d01324659978b01d86098be219500018114cb07972e274a3914c9d193614f843d475c1003⟩,
⟨6126,0x1a6ece8092c2800f307403001600a9050822010e0790380184082030,11,0x19fc4e506ef0d3a24a479d8abc2f0c56585e70772⟩,
⟨380,0xdd5e74049623007983c41a00c906002c015209904382000d205802080e006200a,27,0x310099610af02f86460c5f98b719041324659978b01d86098be219500018114cb07972e274a3914c9d193614f843d475c1003⟩,
⟨380,0x34dd9d012583cc1e20d006002c015209904381e40b0041,34,0xc4d017c06e212a825417ee099232cc0760453179c3914c9d193614f843d457c960f07144e94778800c20063ce475c0d7e15785f10bf6982632a02ec0b97178b⟩,
⟨881,0xdd5e9bb3a224b07983c41d00e106803001600a904c821c0f2041,24,0x9682bcc38e846026964d3c3d69563262059a489690af238c4730c5f98b729544d9c9bf992d20063ce4b831765⟩,
⟨1225,0x37afac7cdd65dc4960f307003001000580268104040005,17,0x2160e6634d432586da0c741ce40b693a52f885fb46d386550c6a6098722972e⟩,
⟨2684,0xdd5e9bb4819d1cbb887433419807983c41800ba05802a414009b04c82581100870400104070020,27,0x3da439195482460407c4f50b3511e2202839486e50d3e1a409d31301232264a8c9697ed32a05cb8bc3159611744da8c9798a1⟩,
⟨2684,0xd37092c1e60f106803001740b0054828013208703c8160082010,49,0x8c011ba14f43948cef0d9c32d835d09fb2b3c42a0854857914f8132456c99280ca011743b7189520923f307e7192d0c6a4e9400610031e722af0be497ed32a05cb8bc3936a179c39141b88bb0327464d8c98017c30f2433475c0d7e⟩,
⟨2684,0x69b84960f307883401800b0054828013208703c8160082010,26,0x360067f0cfa42f434e93be130229f079d992d274a3bc455e17ed32a05e185e70e4506e22ec075c0d7e327464d8c98017c⟩,
⟨4880,0x69bb3fd9d1cbb892c44221d0a003cc1800ba0548284132096040010407001c,22,0x367072913d42374a4288d428ba4b889d713010c741a40c95192d0c6a4e94bc297862b2c4da83d698a1⟩,
⟨4880,0x34dda40ce8e5dc49622d11088742800f306483001740a9050826412c0870400130082038,27,0x5b4c65b11622b3c098098d880a248e4ed837293a60d3e1ab098813a52006003c00617062e5c5c54bc388ba26d41eb4c991877⟩,
⟨2684,0x34dc24b07983c41a00c005802a413208703c8160082010,40,0x18804cb085793100992117493c18be316661dcc4c9896312a3f3856c8981088811003d68a7c190464b400610031e722af0bf699502e5c4da85e70e4506e22ec075c0d7e327464d8c98017c⟩,
⟨380,0x1a6e12583cc1e20d006002c015209904381e40b0041,30,0x4e50b350cfe1bd438a869d096819402490a7c179c39141b8993a326c64c00be0f3b0c6a3bc48018f391d7035f855e17ed32a02ec0bc31596⟩,
⟨236,0xdd5e7404961fe0fe03cc1e20e0066030012007902c010406e005,18,0x5e700ec1c8a32ccc9d1936098c1174c94192915785f10c1319502f0a5e18bc3978b⟩,
⟨236,0xd37092c1e60f106002c015209904381e40b0041,43,0x117425a04c90ca01c503b70bce1c8a32ccc9d1936326003b059a991426386464c4b1895225043cc854959e14005aecb69969025885a38b4a017c26d43ce4c96863500183ae06bf17ed32a02ec0bc3978b⟩,
⟨380,0x1e60e005401e40d2060,7,0x64d8424993a114639147230f01⟩,
⟨2684,0x1a6c125850015008002080e8070020,2,0x3858962⟩,
⟨4880,0x1babd646a6f3a024b0e703c41c00d0064824410e080030816009a041,17,0x16de1ed2339880e91620dba3760676067e0e721cdc0b6800c2f886098ca80772⟩,
⟨6126,0xdd5e9bb3441fc07d03d01e20cd06002a0132095040018408203a01c00c4050020,17,0x161a2da0373c7b18399073a0f6040086e50d3e1a44980930b0a725f10bf69950⟩,
⟨6481,0x34dd9d00a004781800a804c825c10e080030813c08203a01c00dc050020,8,0x11ba2004394853d0d9c1af08540579⟩,
⟨6481,0x34dd9d0125850023c0fa07883a01cc0da06803341800b00540280132094048821c1000790308130082028,49,0x13a62826402491b963b243659b8b34177c2ad854e0a4694842be409788c89088203a4588ca896d319de32d8409159e1f643cec007800c15782be4c5f98d0320064887d6987331223e8c801937f2058583c9d2877230ee619c8370f39⟩,
⟨6126,0x69bb3a024b07983c41a00c0058026410e08003c8160082010,41,0x69d0d225fb8980995119664c40451937e326c29f055e17c92fda65405d80f012eda5e14bc3978b15f26340c8c0fad20061dc80be137f20581174c9419292c1e3ae0b970461274a3ce40760d7e⟩,
⟨6126,0x34dd9d012583cc1e20d006002c013208703c8160082010,16,0x179c5fb80be137f205811742308f39274a3ae06bf172e01d8583cc941929⟩,
⟨6481,0x1babce8092c1fa0f307883a01c20d0064830013208702080e0060011,19,0x4e9885c0f5e30ec6454c3c80cd26b41c309b0937f1cbc4e94006172e3252583c24a8f67⟩,
⟨6126,0x1a6ece8092c1e60f1068030016009904381e40b0041,25,0x4de017e280033f06ef0d3a2f380be19510e3a12f024a97ee1e72003075c0d7e15785fb4ca80bb02f0e03b0b078af9⟩,
⟨6126,0xd3767404960f3078830016009904381e40b0041,21,0x19360e9825383b90bce12be05f0b4812c42d1c5a50bf70af91e7235f8bf6982632a02ec0bc580ec⟩,
⟨236,0x69b84960f3078830016009904381e40b0041,10,0x738193a112e2264c9b084732605fb80760d7e⟩,
⟨6126,0x1a6c125850010004101d00e0040011,2,0x25a870b⟩,
⟨6482,0x35e9ac7d37674049619808f0360170099044021c09e0410188080038011,16,0x7d81b386af08bb215442a48c91301080a1a4433f192915f2649025404aa⟩,
⟨6483,0x1af4d63866833011c06d03601740b804d8264110087026810404001d,9,0x1192260842a06a293a602c41a7c356000c⟩,
⟨6482,0x35e9ac8d4de9bb3a024b0cd066023c11c088036019c0cc05c02641100870280104040011,11,0x2f0ca9067e32a633b0659993a274a0030b079732⟩,
⟨6484,0x6eaf4dd9d012583c81e20e806002c015209904381e40c0041,45,0xf5217bc2f7cbf7193632a45b4cb48168e1a404420c46937c30ee6268c4c9896312a3f486d00bc51c922af0bd517c42f925fb4ca80dbf15f243e07ef936a20061eb427404612160649cc9419292e64583c9d28f39⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨3451,0xd3767404960f106002c015209904381e40b0041,35,0x5e0b48168e1a404420c4d0fd21af664d8bf70bce32a813a023087ad2160649cc9410f82e642be4b079929274a00308018f391d7035f855e17ed32a02ec0076136a⟩,
⟨3895,0x4960f207883a01c20b0054826410e079,7,0x3f449b38f3726fe400c79c936a⟩,
⟨6485,0x1babdbf6c8c4cc1f007883401800b004001e40d205802080dc04001f,14,0xab98f6314502c4450c07290d9c29d875c0abc2fca5fb4c231950⟩,
⟨6486,0x1babcff674419a0a904c824408203d,5,0x127c1ec6235058888dd⟩,
⟨6487,0x6eaf4dda40ce883e81e40f107403801b80d006002e81600a904e026412208703c81800b0041,47,0x5150a2f8a971d1a5d4c395080a0dca65587b6154b0f5a3cd479b0abc2fda654045d0fd0325e653477c0de7312a6178c599914312c61d4c5f189932426260c7e98972e064420c4d0fd21c9064e8c9b193020064da879c9932⟩,
⟨6487,0x1a6e12583c41a00c005802a413208703c81800b0041,41,0x6ba0e141af85ef8f6929601c7425a077a08ba655c56c8af72e604f3c33a93d328324fdc884192d0c6a4e9455e17ed32a02ec0c4d0fd21c9064e8c9b19301af63cdc8018f3901d84da875c0d7e⟩,
⟨6488,0x6eaf4dd9d1cbb89f8496230114088439019a0cc03c81c00cc05c026410e07903481800b0041,46,0x5ef8aac1eb23a005d60e7a148a59986af16f6238a27ecacf10aa215e42a48c913010d20654c3d6937c1b404688b980dbe2c1c64a8c9693a520063ce475c0abc2f886118ca80e48329a3be06f3993a19663924c9b1930⟩,
⟨6489,0x36a1b23cdd092c1e40e806482c01520990438104042011,7,0x18e4863847808fa1eb431a93a5⟩,
⟨6490,0x6eaf6a1b23d3767444fc24b07903a01980c005802a414009904381e4082011,25,0xf6c2c3842ec86106f50e3a567850004b42d762bdc9e793d3218e4e94bf69950322862587e9100326d46564c968f39⟩,
⟨6491,0x69bb3a214007403601800a9050826410e08002080e0040011,5,0x9d912521bd425a0728⟩,
⟨6489,0x6eaf6a1b23d3767444960f207883a01b40c005802a414209904381e4082011,17,0xf5417bc2f7c7b6195b26f82af0bf699501e6e62587e9100326d46564c968f39⟩,
⟨6487,0xd37092c1e20c005802a413208703c81800b0041,38,0x92e941927ee6564cad045d32b05b4cb4812c42d1c655cc5f188d30ea61dcc4d189831326258c4a994d1fa43be07240de720063ce45d8136a327464d8c980d7b1e6e03b075c0d7e⟩,
⟨6488,0x19ba12583c81d00d006482c01520990438184082021,6,0x88410ce0cae1eb431a93a5⟩,
⟨3894,0x69bb3a224b07903c41d00d006002c01520a004c821c0f2010,26,0x22e8f3630ea5cc09e7867527a65c0cc4c989522103f44c911918320062fcc5b90ce325a18d49d28fd020063ce49b50f37⟩,
⟨3894,0x6eaf4dd9d112583c81e20e806803001600a904c821c10007902080e8040010,52,0x294658ecb3195482ea641dc3950b3511e2202839486e532ac553079a925d279e4f4ca0c93f72e064420c9098be311a6450c59985e32646268c4c1899312c625456c8fce1f9e26042200f361e764e9455e17ed32a022e87e810031e724da8c978f37⟩,
⟨3894,0xdd5e9bb3a224b07903c41d00d006002c015209904381e40c2041,19,0x43ccc4d067f22101a7449404b41e6c1940cac0f3b1e7264b431a8ef115785fb4ca80bce⟩,
⟨6488,0x6a6c1f00e006703300e406102f816803e005,3,0x87436d06d8⟩,
⟨6490,0xd4d847019806102e810403a005,3,0x32cc0b686ab⟩,
⟨3451,0x69b84960f106002c015209904381e40b0041,46,0xcad937c2160625822e99271f9c18e831c867d32b465603a007420edc199cb4812c42d1c348079b0aab179c655c79b9936326035ec9b50f3b325a18d49d2800c20063ce475c0d7e15785f10bf69826308c65405d800ec⟩,
⟨6487,0x33a024b07903c41d00c9058026410e010,5,0x103a08ba1184c941929⟩,
⟨6492,0xdd5e7404960f207883a01c20d0064830013208702080e0060020,2,0x3861109⟩,
⟨6493,0xd37668833014007c0300140099044021c10007002080e0060020,6,0x7d913010cfe1a4434f86fb⟩,
⟨6494,0xdd5e9bb3440f207883a01b40d006002e81600a004d826412008703c8104060020,31,0x4fc88f61201274c54b4af90fbb26aa3ed09bc13792de855c47b48bdf1ed865748720f3b1de2400c55e17ed32a01c74c3b187c310461848840f39⟩,
⟨6495,0x34dd9d012585e028012806002a010007902c0104022006,19,0xd1c12008010d8a19f854a869f11ba2c503e806fb0e281bbc1c50abc092a12f057c960f⟩,
⟨6496,0x22808003f41e40f107403681a00cd06482c0132087,7,0x46b08b1956e2de85b409bc1003⟩,
⟨6497,0x674049610007f83f41e40f107403401920b00508274132087,16,0x22c85d388d618fb2ade552088091f727f04ebc90613a520065cc8c8b1571⟩,
⟨6496,0x1babd37674049610007f83c81e20e8068030016009904381e4082030,35,0x44b48d612352ade552088091f71b9e02c434f9247276c480034893a632c26580ab8995e30c261f088413a50018400cbe219503252583cb9904e80e3a1254cab8f39⟩,
⟨6497,0x69bb3a024b078830016009904381e40b0041,52,0x135e1be828708dd00d22004203029b011203106760cb3326c2b6008680970910567850016902d1c3480b4b8e49221a65807b48eac17be2f387b6195f0e3a12f024a995715f2583c79c800f00183ae06bf0abc2f545f6cbf6984632a02ec00760d7b⟩,
⟨6498,0x1babd9169bb3a224b07903c41d00da06802c013208704001e40cc06402c0104042010,27,0x3d8cba48a0121b236f87240d5608ba1db8b7b89fb20763f049ab987626fc4420c9690031e722af0c231950327464d8c9807ad⟩,
⟨6498,0xdd5e9bb3a224b07903c41d00d0058026410e08003c81980c805802080a4042010,25,0x18bf207647249bf90401c901de832b941927ee65884460aab325a18d49d290031e722af0c231950327464d8c9807ad⟩,
⟨6499,0x6b1c2000ff07e83c81e20e806a83401920b0050026410e060,10,0xbaa97631c903f849aa8e1026f2400cc741571⟩,
⟨3999,0x6eaf4dd9d112583c81e20e806802c013208703c81980c805802080a4042010,26,0x7cf877a0cea50649fb96f432c64390c3a15711ec63da45ef0bdf179c3db0cb107ad325a18d49d290031e7264e8c9b1930⟩,
⟨6498,0x34dd9d10bc05001800a804001e40cc06402c010404001b,21,0xd65138618dc48087140dea1af84600aac307a2584bdd069f11ba2c50733872815221cc85558abc⟩,
⟨6499,0x6b1c2000ff07e83c81e20e806d03401920b0050026410e060,5,0x16f421c8658cc3a1571⟩,
⟨6500,0x358e0e003c81a40c0029,3,0x228c6f38e48⟩,
⟨3999,0xd37092c1e20d006002c013208703c8160082010,36,0x23323834708046026fe6590c7418742ae23d8c7b48bde17be2f387b619621f3e64b431a90031e723ae0bf6984632a02ec00760899112e211c6bd8d7e327464d8c981961⟩,
⟨3999,0x69b84960f106002c013208703c8160082010,22,0x388076e179c1174433196425885a507cf8f39325a35f855e17ed32a02ec04238d7b327464d8c981961⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨6501,0xdd5e9bb3a224b07903c41a00c004c821c0f206902080a4042011,33,0x9152e945d246f998bd31744724857919913f6639cc3b135726b444209bf86390cfa659023c047d09241eb4c968635274a400c79c8eb8327464d8c9804a3⟩,
⟨236,0x69b84960f1068030016009904381e40b0041,44,0x1e08398cbaa961e27804ef49a299632dbe61e8c8b0fe31fc255c49bf8f6932c82f7c5e70f6c0e3a6588cb28635274a400c79c8eb82fda6118ca80bb001d8226444b8d7e327464d8c9804a31f3e211ccb08d7b⟩,
⟨236,0x34dc24b078830016009904381e40b0041,28,0x55619403b70cec32c85a40b4a00ec0652128c2740f9f327422b4c9b0847326065846bd8f39325a0e2831a8d7e2f545fb4ca80bb0⟩,
⟨3451,0x34dd9d107982a00f2069,7,0x39c0c9d0897113264d84239930⟩,
⟨3999,0x34dc24b07983c41a00b104c81e40d2010,20,0x26fc228c9ad0ad8107a4ad8960045d32501184c920af92c1e64a46bd84631e723ae0780972e⟩,
⟨6497,0x69bb3a024b0a003cc1e20e006002c415209904381e4082020,21,0x10a12152280033f86ef0d3a2f38722993a314864d8a7e084f293a527c45d0f3b1de22af04cf160f⟩,
⟨6481,0xd3767404960f3078834018009904381e40b0041,21,0xbce02f8657ccb099510e3a125479c800f00183ae055e17db2fda6118ca80bb0133c3e7c0760d7e⟩,
⟨6502,0xfd07883a01c80e106a03401920a90500264110060,7,0x4718b3498bf316e383c8d0137f⟩,
⟨6503,0x8a02000ff07e83e81ec0f407082ec14209b,6,0xa1f162b277e6470c8b13be⟩,
⟨6503,0xdd5e9bb3a20f307883a01a00c005d82a4136099048021c0f206002d0104060020,32,0x2d9a6460b3490fe238c4730c5e98b532ce65987b48bdf17c81c309bf8da020063ce455e17ed32a05c18b9717652f0a5e18bc3871d2f1064e8c9b1930⟩,
⟨3999,0x69b84960f3078834018009904381e40b0041,22,0x33e86be0d3a2f38cb394b51b781e206bd995109d03e7cc9693a51d7035f855e17ed32a02ec04cf00ec⟩,
⟨6481,0x67404960f207883a01a00c905882a4132087,3,0x4404a4e949f⟩,
⟨6504,0x6f5c2000fd07903c41d00e006d03401740a8050026c13208703c81800b405602080e8060011,29,0x161b27e464549d315f226b43eec87100e72e104de4c988eff15b003f4c9b193a1b3e35786af90e41e760030801987630f8442079c8da0⟩,
⟨6505,0x35e9a6c06d036415009903c8180022005,7,0x3f477f8e1226f24dec79d8f39⟩,
⟨6506,0x8c445010007e83c81d80da06a03241740a6050826c132087,14,0x9d312472760098488610aa22c65bd0c8b1003001e0030c3b187c⟩,
⟨6507,0x10007e83c81d80e006d03601a80d005d029814209b04c821c0f206903001680ac029,13,0x8a31b3e3bfc6af9163239262f4cb5100322103ae079c8da0⟩,
⟨6507,0x37afa6cce8092c2000fd07903c41c00d0058826410e079034818008200a,44,0x11ba230428d02e9021a27f896e0d2326083558cb5996901ce1ff8c9883470652061044b889915b0213c0060abc2fb65fb424a8da032d0654422e92b722103ce4c9419292e642be4b078dbf1aec267875c13a5⟩,
⟨6492,0x69bb3a024b078834018009904381e40b0041,62,0xa42148b32d45d8cbaa97142b762550c5e91c92218458c9bd96ff1c903578c9d193632d665a07b48da01c922f7c5e70f6c32be6544cae071d092a117495b9894311c61d888419282e642be4b078dbf32520e289d290031e72003c0060eb81afc2af0bd517db2fda6118ca80bb0133c35d80760f9f⟩,
⟨6504,0x69bb3a224b0a0030017608002080e0060020,5,0x69f0cfa1bec35f192d⟩,
⟨6507,0x1bab12584001fa0fa07903c41d00e106d03401920bc054826410e07e,24,0x29045c50b6e11292da65bc4ba70f592c2a5878b669914317c62ecc5d11c92b3c43f887e937f20063d9c8840f69⟩,
⟨6507,0x6eaf4dd9d112583c81e20e806803001620a904c821c0f2041,31,0x36805e70d5e26f64094cb58bdf1ed865a09e006730cea19c49de871d296a36f03c412a626d43ce431a93a515785fb4ca8099e1aec64e8c9b1930⟩,
⟨6508,0x6eaf645a6ece8892c1e40f1068030014009904381e40d206002b0104060029,19,0x4db487109fb1c3a2454c73974a2e924d686ae137f32c83ce4c9693a51d7064e8c9b1930⟩,
⟨6509,0x34dd9d112585001e20b103c8184082021,7,0x4ae033e86c00edc1a74c96899e⟩,
⟨6508,0x69b84960f1068030013208703c8160082021,40,0x1dfc5c406d38f691c2038d8b6f8bdf1ed82eb4c738aab1df636c49ad08a326fe65b0cb2196d0f5a3cec79c8abc2fda6118ca8099e1aec64e8c9b1930108e65ac7cf80ec17603ae06bf195c⟩,
⟨6510,0xd37674433819a0c603f41e20e106d03601740b104f026c132060,7,0x48088f413011c1e4e989a292b8⟩,
⟨6511,0x1a6ece8892c1fa0f207883a01c20da06803241800b1054026410e060,17,0xe0f206049e833892622a3e65b885c18a030c26208c3e1876221018d49d2937f⟩,
⟨3999,0x34dc24b078834018009904381e40b0041,43,0x5cb47f51914317862d0c7318e731ca5b20b6f93cf27a04f4cb81996f26fe65905e70f6c32c41c74cb608971132211ccb5993a326c64c0cae0f9f0c6a4e948018f391d7035f8bf6984632a02ec04cf00ec⟩,
⟨6492,0x69bb3a024b07983c418009904381e40b0041,21,0xbce02f8657ccb0800f001835f8bed97ed308c65405d800ec2d28125422e992832524b107cf8f39⟩,
⟨6497,0x1babd3767404fc24b07903c41d00cc05882a413208703e01e4082020,17,0xbdf0dde3d644fb959e21f84df4a7d9501293a527c79c97ed32a02678b079732⟩,
⟨6492,0x34dd9d012583c418009904381e40b0041,48,0x2c41a7c33f0d21080a64e86598cec326c392456c0bce0910657ccb0995c1ece025c38e849508ba64a057c960f1b7e64a4007800c1d7035f8bd517c42fb65fb4c231950176026786bb00ec1a405a50b4712c42da65a407cf8f39⟩,
⟨6497,0x69bb3a224b0a003c41c00b103c81a4082021,7,0x6590423996d0f1064e8c9b1930⟩,
⟨6508,0x37afa6ece8892c1e20e006703301800b105482400f20580280104040005,29,0x67d080a1a8c6598cec0a4a3484724806d00ca2f3801a19682a04025ca5a949d293e36f0231992d15785ea8bf6899e1aec64e8c9b1930⟩,
⟨236,0x1a6e12583c418009904381e40b0041,27,0x2f38cb11964112e2264423996c32c264e8c9b193032b85a40962168e2d2834807cf80ec308c5fb4ca80bb01e7218d40060d7e⟩,
⟨2992,0x6b1f3a024b07883a01920b0054826410e021,14,0x82492c40f3a391486690b021ea4e94b079732324e64a0c9487ad⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨3999,0x34dc24b078830016009904381e40b0021,43,0x35785210da613fc3f087b1888c15564d5cc3b17491ed83fbc884969426fe65903ce9846168a6540738089a112e226443c084817601eb477890031e723ae06bf0dbf2e642e18c988b87327464d85c500ec⟩,
⟨6492,0x6b1c1d00e006d03401920b0054826410e060,7,0x62687e911081c903914801936a⟩,
⟨6497,0x35edac707982000fa07903081740b0037,8,0x1a6a353c521184632a05d60bb69765⟩,
⟨6498,0x358fa3ece8092c3e00f307883a01c00d005802000f206102c014006e020,17,0x6a61a6a19f86b306dd1ed255c87b199610e801d08c92982632a05d60bb69765⟩,
⟨6498,0x358fa3ece8092c3e00f307883a01c00d005802a40f206102c0100040011,14,0xab90f631ed2394c72a196209bc27f8acf175816f45e1cbb69765⟩,
⟨6498,0x6b1f47d9d012583c41d00d005802a413208703c8160080020,15,0x3f489b4189a22106588cae0453274a5cc887a8fcf20063ce49b5160f⟩,
⟨6508,0x6b1c1c008003e81e40c005a02c013406e005,7,0x348410b8a42308c6540ca40e48⟩,
⟨6512,0x6b1c4fc24b0cc03c41d00e006d03301800b0054828413209004382000f206002d016009a037,33,0x14cf2ec6599873d0d451d0a35507868aac14be3d487b1996c00183680c4d194d1df0379cc23195032904df0c4b188d31323f4872410031e7239149b50a09⟩,
⟨3534,0xdebebd358e27e12587203300e806c033017009904382040fa07902c014009a00c,17,0x3c21b9c3af460a8f41238a567885790a923244c106a282170018400c79c9806⟩,
⟨6513,0xd7a6b1f3a019808f0360170099044021c0fe05702780dc040011,9,0x6cf07d8101435e10a823244c106a28d48⟩,
⟨3534,0xd4de8fb3a024b07883a01a20c005802a413208703c81800b0020,61,0x161b2616373cbb191920a4a3fd888610aa03fa043c6af0d2132e23d487b18dce1ed865c04e418be311a4df0c8a18b330ee5f24c4c9896312a65400448fd2329033b065990b01b4039207248e45274a00306df97323274649c87a8fcc2c1e4da88018d202d1c1174962192832525b4cb480f39⟩,
⟨6512,0x4fc24b0798330152040,4,0x2b3c5aec5bd1787⟩,
⟨6514,0x1af4d646a6f3a024b0cc03801b00ce06602e013208704001e40c205802800dc040011,25,0xad332e229087a08d5e2b3c42a88549842308e5f148c91822304005f43a6000c20063ce46df8af932745b4c6598cec⟩,
⟨3669,0x1b22d36e8fb3a024b07903c41a20b0054826410e07903481840b0020,62,0xaa3123211e823dc59a975307d8101405e137a0d78373c85410ad203c1cfc8c90cf4260834b46a298262f925ea810b0e551d5865c84e41877312e62547e88cec19664df86d31368328000306df993d327464d887a8fcc26d43ae08018d202d1c5a4022e92c42160649cc9419292c1e5cc89d28f39⟩,
⟨376,0x347d9d012583c41800b0054826410e0790348160080020,41,0xf521ca639500bc0a09139062349be187731326258c4a99501fa4652072a90b032e03738b69969025885a3869019621f9843d49b513a50018400c79c8eb82c1e5cc8c9d19361714649cc941929⟩,
⟨3534,0xdd5edf758fa3ece8092c1e40f107403841a009904381e40b0038,18,0x5560f0b14c23d8c4ff174a2e923db086f936122123cecc23195030ec4420b990f39⟩,
⟨3669,0x3645ac711883a01b40d806803341920ba050026c132087,9,0x1111274c5bdc7dd935d21c8400cc3b187c⟩,
⟨2656,0x3757af4d63e8fb34423110e83f01b00cf04c824010e08003c81840b0038,16,0x221435785300a4213fc3c3c96e0aac26023c2c11a0f631e720030c231950⟩,
⟨2656,0x6eaf4dba3ecd103c81e20e806d034019e0cd05d02c013209004382000f206603081680b0029,30,0xa2a146322185d3caa216f72aba55b09bc16d014c062f4c5d98ba1fd84df86d3088c155664e8c9b0878308c6540c3b1108235845888018f39⟩,
⟨376,0x1a6e12583c41800b004c821c0f2058,50,0xb6f0f692ade39507b60a60235845886760cb309ac0314cb20dce1a40122043197aa3298655c5a299501ce839c044d08ad112e226443c084802f03e7c778800c20063ce475c0d7e325236fcb079732170c64c45c3993d327464d85c500ec⟩,
⟨2656,0x69b747c17807403681a00cf06683001740b1053026c13208704001e40cc06402d01600ac029,37,0x9eb13fc4ff05309247249a429c1308f0f317442a85560e551fd835786aa137e1b4c348c4460aab1e76400c007800c10f0653073a193d314c62ac8840e70327464d88b10f39⟩,
⟨2656,0xd36e8fb3a024b07883401800b1054029813208703c81a40b0029,48,0x2dc25b40b6f0f631ed2394c72a0f6c14c046b08b10cec09ac32cc24400c50f3a65906e713a50018400c79c8eb81b7e583cb99099e1aec21e0456845d258064a0c948e70329839d044b993d11325ea8c231950113464e8c9b0ef1⟩,
⟨236,0xd37092c1e20c004c821c0f2058,34,0x3ce996409105a506900a600ffc0b9cbed97aa0652654022e8184113421e0960081d16f226780bc1928327464a4c9b0b87170c2e280760d7e1e720e28778800c⟩,
⟨376,0xca403c41b40d006483041740b0054828013609904381800b0040,11,0x27fcc9b0a5516f43918c9d0b4721606570a6b9374⟩,
⟨2656,0xce8092c1e60d006082a013208703c81a00c0058,18,0x552845410f003f4424993632743918bc40f011e7600302e1862b1b404dd06df9732⟩,
⟨3454,0x7903c41d20da06482e81700a004d826410e060,7,0x38487da17552d505a90b531003⟩,
⟨3534,0x35e99d012583c81e20d005c02c01500a004c821c0f2060,14,0xc9d19362df465a49bc937b32ae43886bf0f39274a0030b079732⟩,
⟨376,0x67404960f1068030416009904381e40c0058,18,0x530017c1b9c05e079c93a517f64dc0b0785c30c56649cc9419291b404dd06df9732⟩,
⟨376,0x33a024b078834018209904381e40c0058,18,0x6af10e4327461d4c9b157a170235d80bc0da01e722fec9ba0dbf2c1e170c3159732⟩,
⟨3534,0xdd4ec873a024b08083c41c00c103c81c80d006102c014006e020,12,0x147c29f8c230dc50e801d085020a091b7e3db0b299654⟩,
⟨3669,0x6eaf3a024b07f03f01c006102c0140022005,10,0x33f06dd0e8202e4c1317c41ed23d8cca80498⟩,
⟨3999,0x67404960f106803041600a904c821c0f2058,64,0x1a9e34d07ad0a4514be2ab07400e7114306118bf28dc50e801d086e70a04141226fc9bf0da6329a6520ca78e5509bc2cd4acf0b6c2ca8594c7b618ae16f45e44bc38f012e0c126027490e41f802d1c7de10cd2160114c7e614d7274a00308018f3917f64dc09ba0dbf2c1e170c3159732324e64a0c948178⟩,
⟨3242,0x358d9a20e607282c00ec070036818809104001fc0fa06102c014009e01b,7,0x32a86e786911a0e32e83220cf7⟩,
⟨4968,0x1ac60e703b81bc0d0063024410e04e,3,0x339c80e8cee⟩,
⟨3242,0x37adba9d6366883981ca07f03f01d80e006d031012208003c81a00c2058028013c07001b,7,0x6108c110a9e19543c2c7b40f62⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨6498,0x36a1af40bc03cc10007903401840b0038,9,0xe711d0a35a469a0a9e1afa29f8b831715⟩,
⟨6514,0x1a6c12585f81f40b604001fc0f205e028813c09803e,7,0x33cc59296d314be32d84ff959e⟩,
⟨3242,0xd6369b33a024b07983c41d20d006082c013208703c81a00b0010,65,0x13a6281640c4cb9187730ce41b865a8cb819ee61446550f6830806118cb11368278e2cd45b6167d2cce65347e005b1329e61ccc7218d0319463106d30aa31f463eb47d00aa52ee05dc4b2a16531ed8117422a0635274a400c79c8bfb26e04dd06df960f0b8618acb991928325205e0b8a97872f2221e04248f9f⟩,
⟨3242,0x6b1b4d99d012583cc1e20e9068030416009904381e40d0058,46,0xad7162c2dbc64787b40b681ca83db0acf19621a2e1378ca68488329e610cbd419502fb05f64bed8da601a6131407e849809d032a879d800c17f636fc2e1862b2e6405e078097862f0e5e4456c160f15f221e04248f9f⟩,
⟨3242,0x34d99d012583cc1e20e9068030416009904381e40d0058,13,0x454154a03f4bc48caa10f0212479d800c0b8618ac7cf8f01⟩,
⟨4968,0x6bdb58e10107983c418207903401840b0005,13,0xd351ad808987b48d7d2ca83db0bc4984632a05d60bb2976d⟩,
⟨5735,0x6bdb58fa6e0db06683300f306d03041740a804d826410e08003c81a00c2058,18,0x9d3140b1f7227744090a4d1116400c79c93702f0c5658bc4984632a05d60bb2976d⟩,
⟨4968,0x1ac7d3767404960f3078834016009904381e40d0058,40,0x25ce54b4981961f1ec23d8c729966731b861dcc5698ac16da2dd027318a330e611505ae93682eb04e940060bfb26e04dd0c92960f0b8618acb9901781f3e03b0b8317152eca5db4bc29787⟩,
⟨6515,0x358c21d0e706981fc0f107303781a00c905f82e816c0a804c823810e04e,12,0x215009709fd94842a8833948b10cee2006003c00618a7⟩,
⟨6516,0x358d9d012587e839c1a60b004041e20e606f03401920c105f82d8150099048821c10007f03e81840b0050,23,0x47a49030dcf196a1a446838cba0c8833dccb9901c30fc629cc3418671f60567831a900326e864a4b079654⟩,
⟨6517,0x19d012586601820bf05b8264122087,6,0x34b86bc0d22502c8189929⟩,
⟨6514,0x6b1b3a024b07983c41a00c1058026410e08003c81a00b0010,63,0x65c865c0cf732e64070c5398671f6065d0acf1975304861447b40f6230886100c2313c7166a65885b6194d1f80653cc48987332246390c680da615463e8c7d68fa0154a5950b29845d08a84e948018f3917f64dc09ba0dbf2c1e170c3159732325064a40bc17152eda5e1cbc88878109264d8c9d0f9f⟩,
⟨6514,0x358d9d012583cc1e20d006082c013208704001e40d0058,23,0x6534cb1194f30866540bec17db01a2369826280fd32e43cec0060dbf2e6405e07808878109264d8c9d0f9f⟩,
⟨3242,0xd3767404960f3078834016009904381e40d0058,40,0x2ae463f87b40e59315e5f6c5b680d11f801314c39845416ba39507b6197210f032a84248ad8326c64e89b40f3b274a00308018f3917f64dc0b078af90b8618acb9901781f3e03b0bc69791⟩,
⟨4968,0x3757a6cce8092c1e60f1068030416009904381e40b0010,21,0x197513ba628cc3989ff1f46294c22e8454274a400c79c93702c1e170c3159732325064a4bc31596⟩,
⟨4968,0x358d9d012583cc1e20d006082c013208703c81a40b000a,44,0x2a70640047a0b680fc0294cacf0a001a2e13782440347098a126027413682fb45e98ca78e691ccc653444b88991156061043c084915b064d8c9d0f3900182fecb078af90b8618acb9901781f3e3c04bc38eb8⟩,
⟨1108,0x6b1f4dd9d012583cc1e20d006082c015009904381e4050010,22,0xcba89dd314661cc4090fa314c4117422a13a520063ce49b819252c1e170c3159732325064a4bc31596⟩,
⟨6514,0x37579a208003cc1e20e806d03401820bc05802a01400990480184080005,20,0x26063d8411a023226024b88a2d956e31fc6370c5798ad16da2dd09b813742f0a5658be21950⟩,
⟨1108,0x69bb3a024b07983c41a00b004c821c0f2058,33,0x4da140039547b48f6314c45950b29997209cc13a022a08a32eb05e249b40eb819545db4bb28f01071400305fd9374325264942e1862b2e6405e07cf80ec⟩,
⟨3242,0x67404960f207883401920b0050026410e010,7,0x3eb4b54045d32ae400cc941929⟩,
⟨4968,0x1a6cce8092c1e40f1068030416009904381e40d0058,45,0x4de2bf82800c87887516da3f00b79994c316261d89bc937b1dee44208710a9c09103f1cc2197a832a05f60bec97db01a600308018bfb26e05cc8274849802f02b60b078af910f021242628caa0b8618ac79c8f9f⟩,
⟨3999,0xd3667404960f207883401820b004c821c0f2058,44,0x1d6036985298a551400137824417a6152257f07b6190f16da3f00b7998b130ec4de49bd910821c4225c44c8eb826d0131443c084915b0400c5fd93701b7e583c57c97321f3e13a424c0caa0b8618ac79c8178⟩,
⟨4968,0xce8092c44a0f20648304132087,9,0x16f326f243902d898732006170c3159732⟩,
⟨6514,0xd3683c81e20e906d03241740b8050026c132087,7,0x4df87da17552d505a90b531003⟩,
⟨376,0x34dd9d012583c41a00b004c821c0f2058,29,0x4da14003d8c72a8f6914aa65209bf10e232e45950b298b6b26d03e7c65504541e724e940060bfb26e04dd0b0785c30c565cc80bc00ec⟩,
⟨376,0x1a6ece8092c1e20d004c821c0f2058,26,0x6a978926d03bf4c9d14fb30ea64d8216953a2a3255e84268b81133c05e02e1960f32523cec79c862b00182fec9b800ec⟩,
⟨1108,0x33a21a807883241740b805802a4110087,2,0x7e714d7⟩,
⟨3669,0x34dd9d10e004001fe0c105c02c0140040,6,0xaa0953216e22db8c98992f⟩,
⟨3999,0x69b849610007983c41a00ba058028013208703c81a00b0010,50,0x9818f6125ce54b4b0f96221ec6394cb338da71b7c1174c8a18dc30ee3e80c5698ac1caa3da4547992d2e0c5c54bc297871c8a4dd0bc497582eda5d94c9d1936326061ccc518878108e1150c4b8b5d17f64e94b97137001d8400c79c8178⟩,
⟨3999,0x34dc24b08003cc1e20d005d02c014009904381e40b0010,13,0xd7b1f3e1150c4b8b5d274a400c79c8bfb26e003b00bc172e⟩,
⟨5735,0x1a6ece884041e60f106081e40b0040,11,0x21e055288471af62de84fd8a552f1264e8c9b1930⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨3999,0xd37092c1e60f106802e81600a004c821c0f2058,54,0x9818f6125ce54b4b0f96221ec66450c6e0e53315a1f9c33b804d0c94190819480d910f0211c6bd84541f3e64b41c50635274a00308018f392e0c3c04b8a97852f0e39149ba17892fb66540bac176d2eca64e8c9b1930312e2dbcb9713702cce05e05fd80ec⟩,
⟨3999,0x69b84960f307883401600a004c821c0f2058,38,0x8668d7b1d702a8072a0f6927fc6464c7018ad31582ae833993be16c62bd87cf8b6f0c6a4e949b817062e5c5c54bc38e4526e85e24bac176d2eca64e8c9b19302cce05e05fd80ec⟩,
⟨3999,0x34dc24b07983c41a00b004c821c0f2058,57,0xf61043c3950b348f6922844ff8c8a18bc3168625cc8c98e0315a62b8c5604de277c2d8cb04159e21e82de8a6b884701b22bcc22f934a269c3e7c79c992d274a00309b817061e025cb8b8a97871c8a4dd0bc497c4304c6540bac176d2eca64e8c9b19302cce05e05fd80ec⟩,
⟨3999,0x1a6e12583cc1e20d004c821c0f2058,18,0x22e950201aa54e8a8c884d250026787cf97891e023cec00600ec327464d8c980178⟩,
⟨6514,0xd3767441e40f106d03401820ba058028013609904381e40b0040,21,0x8a315562a94c230f6c10f065405b5884732905bcc867137e26f24dec88410e232e43ce49b81930⟩,
⟨6514,0x69b84960f106d03401600a004c821c0f2058,13,0x137c1f7e62b4a109972274a400c79c8bfb26e003b00bc0f9f⟩,
⟨6515,0x34dd9d112588942000f107403501a00c906082e81700b00500244110087,12,0x2cd25494b3a14ff2388406c812156e1f2e3ea4c5a18bc⟩,
⟨6515,0x34dd9d112588942000f207883501a00c906082e81700b00500244110087,4,0x2ea05a90b531973⟩,
⟨6515,0x1a6ece8892c2000f207883501a00c906082e81700b00500244110087,9,0x153216dc3e9cc57186932e62fecc98992f⟩,
⟨6516,0x1ac8d4de6e849610007883801b60d005802400f206802c00c0052005,29,0x1560196639640628a8c0f365ab0ca60e48327c6520c2197a832a05f60bec97db01a23cec79c993d327436f49e993cf274a1174b980878⟩,
⟨6517,0x1a6ece8892c2000f207883801b60d005802a014009003c8160080005,32,0x159662c4acf155f196c32cc6760cef018a0aacbd519500f362268cb20eb832e80ab819484a2108e0e28778993a326c64c09e993a515ee1174b98192d⟩,
⟨6515,0x1a6ece8892c2000f207883801b60d006082e01600a0044021c0f2058,16,0x16e055bcc4a8fcf08a83f4ca6b997532e63ce40060bfb2e0619d431a93a5⟩,
⟨6517,0x1fc0f207883501a00c906082e81600a90500264122087,24,0x2a6a5d7cab61669242e48208e214f920483e9c8071070312a63e8c5f98b720283f3c7e81079219c535c8019370⟩,
⟨6518,0x1b2107e03c81e20e904001e40b0038,7,0x5d5855196ac2d485a9875c0f39⟩,
⟨1982,0x36f99fece888444121cc0e403c41d00e406e034019a0ca064824411008703e81d00d0024,15,0x235065608e50f7c1f0460a91c422c839e4bad193d327464d8c98194c⟩,
⟨1982,0xdbe6b233fd9d110888243981c80b003c41d00e006e034019a0ca064824411008704001f40e806803081780b0024,8,0x19d832e88440cb12cc61ef8c9b1930⟩,
⟨1982,0xdbe6b234dd9fece888444121c80b003c41d00e006e034019a0ca06483041740b0050024411008704001f40e806803081780b0024,7,0x53fc9040fa7201c61b0c6507be⟩,
⟨6519,0x6b235360de06803281920b0050024410e04e,7,0x632c6711867203a41c08b10cec⟩,
⟨1982,0xd3767442020f107403801bc0dc06803281820ba058028012208804381e40d005a02c00e805201b,45,0x14ff19583e9cc63186c317662fc3df0cb3197465dc6b30d2d02b83c2cc1217d81ec43da0ca6184430866104c201846327c2a2c724194015462a9479c9945327a64e8c9b193032642b647b616532ca821e00c2000c⟩,
⟨1982,0x69b84960f106802c0140099048821c0f2058,62,0xc5e11c430d2305483811620a4e043cb698d23196c2aac65d0a8114006118c130cf71ec6294c7b4995032ee225c44c889a115a65903df197610f0211ccba8ef1001864f4c9d193632605c0c6de93d327a04f2c33a8635279e4e9457b992d1ed8594cb2a197332e43e7c0bc137426e0400c79c80ec⟩,
⟨6520,0xdbe6b235379ba12588c02f20fe07e03c41c00db068032410e0800308160040011,30,0xb6e0ceb22c45d686760cb209ac1ce43a106dd0c7202e4c1217bf1ec43da0c221841308c18d40061945327a64e89e813cb279e4e94c6518d0⟩,
⟨6521,0x69bb3a20fe07883581a80d006082e81600a9050026c13208703c8100074036,24,0x2a4a59a456b156c2ebe47105a4176c2e125a1885489d413f63cec22a0fcf20064dc0c5b98bf320c4338a6b8f39⟩,
⟨6522,0x1bd7da76c8b58e17804001f40f206102d016006e005,8,0x44a39d06968a9514843c2cc9e8a09⟩,
⟨6523,0x7a03c41ca0cd06482e01600a9,4,0x29485b38b3194d7⟩,
⟨6520,0x3755a9bcdd092c46016007f03f01e20e006d834012008704001e40b0037,32,0xe7232c86b30e791a5a3a146aa0aac14be3d68cbd0a5032f01e6cca60e48328064f8ca40f3900186514c9e993a1b7a4f2c9e793a508ba5cc0c650a09⟩,
⟨6521,0x69b84960f106802c01520a004c821c0f2058,32,0x14a665e05020a0932f24338a6b8bfb327a64e8c9b19302e065c3c33a8635274a2bdcc968f6c2ca65950cb999721f3e05e09ba137020063ce407607be⟩,
⟨6524,0x1baad6383f81f808003c81c00b405801800a4022005,7,0x6114bed0a8b01a22268ca40878⟩,
⟨1982,0x34dc24b07883401600a004c821c0f2058,45,0x6ba006008d03cd84de32c82800bd50aa314a66540cbe0329094421e0423997908ba1ef8b2a16531ed865cc57b973027a650649fb8dbd32e464b41c513a51de200308018f3926e04dd0076193a326c64c00bc0f9f⟩,
⟨6514,0xce8892c2000f207883681920c105802a4132087,6,0xaa490f41fa6535c8019370⟩,
⟨6521,0x11803c81e20da0680324132087,2,0x88416a8⟩,
⟨6525,0x69b44620f207883681920b805802a4132087,6,0x9bf0fd226ce535c801989a⟩,
⟨6526,0x34dc24b07883681a00b004c821c0f2058,47,0x137801a196414005ea85518a5332a065f01948878108e65f4b2a16531ed82608aa493a8268862c4c3e197919043ce41c513a51de200309b81374327464d8c9801781f3e1eb493c934e269436dc2e1062b08be1ef8076192d⟩,
⟨6527,0x1a6ece8892c2000fa07903c41a80d006082e81600a9050826410e079,42,0x98c959e2b285aec5be96d32d0c5520aa1153823884cb0a4294ff2ce8455c8fc0fea24005538ab7156f1e762fec93c934a1fa63f3ca6b989a31426404c4a985e31666258c5f189908a84dc08018f39⟩,
⟨6528,0x34dd9d112588b43ec1f00e206d81fc0fa07883581a80d005f02e81600a904c821c0f2036,26,0xb699022196c53fc66915252ad859a4bb6175f04c04710b84968613d644a085489fb14003cec801800f0018535c79c98be⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨6520,0x34dc24b07883401600a904c821c0f2058,41,0x19781408294c5049980286a5950b298f6c32fe62ccc8098a131346264c4b18951f9e1150a6b992d20063ce49b81374327a64e8c9b193002f03e7c93c87be01d85c0cb8793d30cea65f831a93a5⟩,
⟨6516,0x6b234dd9d112584001e20e006d834016009003c81600740300148080022005,32,0x15583c2c72987fd1ec632d8ab00cef19660d1c15580c5308c5f6cbd519501134659075c1974325a3bc4c9d193632604f4c9e793a510f00610194838a⟩,
⟨1982,0x1a6e12583c41a00b004c821c0f2058,44,0x9bc0878cb20a00304c5f107b18aa314a665407b4997c2ca8594c7b61974055c0ca443c0591108e65e09e9997e15e6117c6db934a269c49e43d687be325a0e289d2862b1de200309ba00ec327464d8c980178⟩,
⟨6516,0x6eab591a6ece883c41c00da068026410e07902d01600ac03a01800a4040011,41,0xf68214e3c3c72a0cec31742a7455782ab2392610cbd410aa22c65f60bec97db1aa83578b56194c01a234b49bf0e481b4c64f844d19481de200308018f39328a64f4c9d1936326021e0194838a⟩,
⟨376,0xd37092c1e20d004c821c0f2058,66,0x14a841f0110098446310a90fc04588acf0a0019d8137815587fe32c80d1c06980342fb65ea8ca819740f5a50b815718b1065265e46dd045d278019cc33a867115ec54080c208782afa54e8a8c884d16f24a00ac10d76133c1ef87cf993a326c64c00bc1935325a0e2831a93a520063ce4007800c17f64dc09ba00ec⟩,
⟨1982,0x329027e12583c41b40cc06482e81600a9050026410e040,3,0x65c085813a5⟩,
⟨3999,0x33a024b08003c41a20c906082c0132087,47,0x5bb4b1611f22da253e45a7112a2042502c88b93a626104800c2f191931c061dc7d90fb9215262b4c56159e16da5a4cacb17872f0c43907e005b126d0628cc398b6f274a400c5fd937026e85a3896216902c1e170c3159732⟩,
⟨4272,0xce8092c2020f3078838019c0cc06082400f2058,16,0xe6e1e746770cb5149428105310a0914005aecbc7978724d45b4cc928f6c⟩,
⟨6516,0x3643a6c08083c81e20e006082a00f206002c00dc022005,12,0x1a221d06ef0a4a1e763db0b2996541412294c42484c5⟩,
⟨6520,0x6b1b3a024b08083c41c00ce066030415009003c816006e005,15,0x1cdc3ce9974326c33b865a993a08ba64a0c948f6c21602810504926a⟩,
⟨1982,0x33a024b07883441820b004c821c0f2058,42,0x424889a326c37383a6079d1c903c10cbc19401408294c52a8a0914005aecafe190f26d042c07b60f9f0f7c3bc40060bfb26e83480b47126b24d44b10b6996901e72583c2e1862b2e64649cc941929⟩,
⟨1982,0xd3767404960f104c821c0f2058,29,0xd52f123bf49b4193a30ea53ecc9b157a2a7454644268b81133c1ef822e99280b86583cc948f3b0c5600305fd937001d84b100bc0f39⟩,
⟨3534,0xd3767444fc24b08003cc1b40cc06082c01500a004c821c0f2058,28,0x1ec64c0cc8c18df1ca63ec85b40a4d2b3c2800b5d97582f1239146bd97872eda5d948018f3926e864e8c9b193030e62dbc9b80bfb⟩,
⟨3534,0x69bb3a227e12584001d00da06603041600a004c821c0f2058,13,0x119326084de4b798dce21c84334c398b6f20063ce45fd9370⟩,
⟨3837,0x1e40e806d03241700b00548280132087,5,0x10d626fa3f448671003⟩,
⟨3999,0x1baad37092c2020f106d02e81500a004c821c0f2058,43,0x33dc65d0f681ec416545020a002d7657f0c890fb419d832cc724137e32803a84ca413a50c563bc48018bfb26e04dd0b47126b24d44b10b69969002f03ce4c9d193632603db0b29965401d821e042387be⟩,
⟨4272,0x1bab13f092c2020f106603040f2058,7,0x3d985000f691ec6294cb299654⟩,
⟨3534,0x34dc24b07883681600a004c821c0f2058,21,0xfbf28424df87cf994821603bf4b338dce20062fec9b800ec2d1c5a58b69969002f03ce4c9807be⟩,
⟨3999,0x19d113f092c2000f106d03301920c105802a4132087,3,0x65c0cb90bfb⟩,
⟨6520,0xd3767444960cc06082a014209903c81c00a0005,23,0x79475097d732a05e98bd500c419660ab819488780b22211c1c5062b326c64c03d6845f325a2bcc9a7134a⟩,
⟨381,0x1a6e12583c41b40b004c821c0f2058,47,0x42a48c9159e02fa32ccc3a96bb1b4c3920ca0189927a865209be8fd1322442c0b2a16531ed865f47cf997032f036dc3d68dce325a4e94778800c20062fec9b8137401d83480b4716962da65a400bc0f39327464d8c9807be⟩,
⟨3534,0x1bd6dd483f81f80e004001e40c2058028013406e020,6,0xc120740308833185280f62⟩,
⟨3999,0x3645ac70b00380100058028013c09a020,5,0xcf419821d083a00e48⟩,
⟨6524,0x1bd6dd4ed3b58e1fc0bc04001fc0f107403801820b805802a410e08003c81840b4058028013406e020,9,0xe8015582a24b110a5f1b9c3da05578a09⟩,
⟨6525,0x34dd9d10ff07002000ff07d03c41bc0c105c02dc160040,5,0x15482a6458a85be95ae⟩,
⟨6524,0xdd4ed3b645ac70fe04001fc0f107403801820b805802a410e08003c81680b0050027813406e020,6,0xc21197c304460987cf8e48⟩,
⟨6526,0x1a6ece887f02000fd07d03c81e20dc064830416e0b0054826c08003a,5,0xad62a5a2de0b9a9622⟩,
⟨6508,0x6a6c1f80e006602000f206002d016006e005,7,0x3d8ccb6194819663920724993a⟩,
⟨6524,0x6eab753a9b0fe04001fc0f1074038019c0cc06082e01600a904382000f205a02c014006e020,8,0x32f833b0659994c328064f8ca4193a⟩,
⟨542,0xdd4ea6f3741fc08003f81f80f107403381980c105802a414209904382000f205a02c014006e020,11,0x878c1317c41ed23d8cca8197c32d800309b81374⟩,
⟨542,0x6ea74dd9d108003e81e40f107403781b80ce06603041740b705802a413609904381e40b40580280100074037,25,0xf311ed23d8cca40e481cac0878cbf197d32286464c4b18950ecc2b2c22a0fd3325a400c79c937026e864e8c9b1930⟩,
⟨6524,0x34dd9d112583f01c00db066024010007902c014009e04d01b80c0010005,23,0x29007b101640d485ea4bd297aa0c720aac14c879b32d818d49d2926b326c64c06de8af701121174b98192d⟩,
⟨6526,0x1a6ece883800f206001d00a4022005,6,0x6c8de71c9064e8c9b1930⟩,
⟨542,0x1a6e12584001e20b004c821c0f2058,60,0x2f543964155879b32fc65f0b0e130b261c3ec8c8a187319d832ccc5698ae055c2b2c19484a232f0211c10f0f3b07143bc4006100317f64dd00760d202d2c49ac935193632601ef86de972e27a019d431a93cf15ee1174b98192d25882800acf16bb27a605f49d2968e2da65a400bc0f39⟩,
⟨381,0xd37092c1e20b004c821c0f2058,34,0x7cf8cec19661e6cca0196c14082954b298f6c043c282450016bb27a636f40be992d274a00309ba00ec1a405a3893512c42da65a400bc0f39327464d8c9807be⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨236,0x69b84960f104c821c0f2058,36,0x1b05e2478090de2b3c280022e942e2c1419d457b150232f055f4a9d1519109a2de4ac1017d327464d8c9807be25885a38690017826e02fec076000c1e7218d49d28ef1⟩,
⟨376,0x1a6e12584001e20c905802a4132086,20,0x2ab45678a4694861f105174bc391b126c83db88ed136a29ae64b4c4c98ff1f205838c938f92⟩,
⟨381,0x34dc24b08003cc1e20a804c81e40b0041,36,0x1ebe5a509bf844f174e1278c2317db1ece3da4ca80baa174c5d60bc48d7b2eda5d9479c8f9115f064e8c9b0f94325264a06d38dbe324e3e487c5992d157820b44bd80ec⟩,
⟨542,0x337424b08003c81e20d00668324160086,11,0x55187c417532a4a5560ab7956e31fe3e40b540f91⟩,
⟨1982,0x7e81f60ef076837c1ba09b,3,0x4f50b9f9738⟩,
⟨6520,0x3f018008604081e408203701800a4040008,10,0x18197db115e2fac38e8f3b327a64e8c9b0f94⟩,
⟨6524,0x66e849610007e83c81c20d80680280132086,11,0x4f5871313f91c203e44c938f921c6a63947c60e5e⟩,
⟨6520,0x19ba12584001e40ef07683841a00cc06002e813208603c8104060029,35,0x65e02560302140065f03be845c23a60d088d1936d2b3c5aec3df17411c6c38d49a28e5e1e7664a89d299271f2464447c818e51f1861e87c78abc26fa3e2c7c88f39⟩,
⟨6527,0x37560f207883801a00b004302040f2041,12,0x2ae03d8c7b48df017bc2f7c5e718ff1f205aa079c8f91⟩,
⟨6520,0x34dc24b08003c41a00c005802640f2058,38,0x54399640f1c2aac388197f308c5fb4ca80bf132f00878ab7156f1e7663fc7c8160e1b7c64b4c9d19361f2864a4c9419271f242af0416897b2d5005f40bc0b871f263ce47c880ec⟩,
⟨376,0x1a6e12584001e20c005802640f2058,30,0xbd502ac065265403be845c17e24b10b4a0d2032f025ec41681781e763ce41c5192a15f064b4c9d19361f2864a4c9419271f242e1c7c980ec⟩,
⟨6520,0x35ec10107983c41da08603c8160082037,22,0xba50def1450658473e8bc11e162e847b1977c1d7c3db0780978930a06540bac176d327464d87ca1765⟩,
⟨6520,0x34dc24b08083c41600a904c81e40b0041,33,0x16d32d765a40b47156c32f027ecacf148d290c3e20a2e978723624d907b711da26d4535c79c989931fe3e40b0719293250369c6df19271f243e2c076192d⟩,
⟨6528,0x358fa6ece884041e60f105401e40b0041,9,0x17841ed22ea85d317582f1235ecbb69765⟩,
⟨6529,0x7f03f018008604001e40b405802080dc060029,18,0x58889192fd83d8850e9845308c2e9051208af122a3cecca2993d327464d87ca0abc⟩,
⟨6528,0x1a6e12583c41c20c005802640f2058,39,0x22bc3878a7b0efa474c8d1136d13f66604ba51749268a3cec79c93a51f223e2cc3d0f8f2c1c36f8c968abc1ed820b44bd998032f005e05c38f93325264a0c938f92327464d87ca00ec⟩,
⟨376,0xd37092c1e20c005802640f2058,29,0xa8732c81e385558710308c5fb4ca80bf1330025ec41699781ed805e079d8dbe325a64e8c9b0f94325264a0c938f9215782e1c7c980ec⟩,
⟨6520,0x3f018008603c8160082030014808002200a,12,0x69a5f6cca60718327c22bc38e8f3b327a64e8c9b0f94⟩,
⟨6528,0x66e849610007e83c81e20e106482e8132086,9,0x197c268a5a509d2987a1f1e4df47c58f91⟩,
⟨6529,0x34dc24b070030015008603c80c0040011,29,0x2801180000017f849c32fc65905e707102fda5f6cca80bf11e762be0c96993a326c3e50c949928324e3e4855e0b871f260ca41c5082d⟩,
⟨376,0x69b84960f106002640f2058,23,0x5f4cc01749330265e03be845c105a4ad87c2899e02f02e1c79c838a325464b47c70f932c1c649c7c900ec⟩,
⟨381,0x101070030410c07903001680b0029,7,0x2a20cb20df0327464d87ca0878⟩,
⟨6520,0xdd5092c1fc0fc04302000f205a02c00c0052008,14,0xbec030730866530545993e115e652079d993d327464d87ca0878⟩,
⟨236,0x34dc24b07882640f2058,46,0x26d02ac14005ea87b48f6314a66540cbc078e02fa1288416834208a04d448d1137d2d50599cb2a16531ed83dfcabe85c226e84dc05fd817832522be06df160e3250649c7c58f911f1e3e307c900ec1e7264a8c96862b⟩,
⟨376,0x1b2212588c01e00e905481e40c0041,4,0x18922f186410f39⟩,
⟨381,0x19d012584001e60f007082c015209904381e40b0041,31,0x1c5cb4a98462fda12f45eb80cd17546540770994802f0125422e8dfc30d2432c75c134332504d8487a960f32524e94006172e2f0e39789bf8f39⟩,
⟨381,0xd37092c2000f307082c015209904381e40b0041,22,0x8cd10a0225042a44fd8a0014a82f5c7651789327464d8c98017d26fe3cec07610031e723c04bb2976d⟩,
⟨6520,0xdd56c874d824b07802640f2041,5,0xe51178c3b80ca40f39⟩,
⟨6530,0x2f00f3078038010007903001680b0041,13,0xd541a682a785cd8bc41b402f2479c97061e025cb8b8a8abc⟩,
⟨1107,0x24b07983c01c00c005802a413208704001e40b0041,39,0x40acacf167a30f262549628fbc219a3f30950845308ba118475c17ee1af41dc8cc113a520063ce49b5172e2f0e2af06df960f15f264a0c9499302fda6118ca81978326c64e89ca978d⟩,
⟨381,0xd37092c2000f306002c015209904381e40b0041,14,0x5dc8bd708a636fcc98193632744e540be8f3b01d85cb8bc6178d⟩,
⟨381,0x69b849610007983001600a904c821c0f2058,10,0x76e993a0b3064d85c30b8a02fa5e3c31580ec⟩,
⟨3001,0x67404960f207803841600a904c821c0f2041,11,0x5e0a6d134326c243d4b99160f274a39789bf8f39⟩,
⟨3450,0x3520f207083681b00ba054826c132087,4,0x268a61dc86b1895⟩,
⟨3450,0x12583c81e00e106d02e81600a904c821c0f2041,15,0x4d149a9187b02f05364a6d0fce1af44e94801936a1cbc4dfc79c8bb9⟩,
⟨4769,0x12583c81e00e106d02c01520a004c821c0f2041,8,0x2f053689a90efd26d439789bf8f39⟩,
⟨6531,0x69bb3a224b078030017608003c8160082020,21,0x194c151864f875c984232a05fa4bf699681e762af0c9d1936326026046dd0673325a19c431a93a5⟩,
⟨6532,0x1a6e12583c81c20da06002c015209904381e40b0041,25,0x11082d2a4d9cacf14dd21de3b745f00bd733061eb495093c0277c35e89d2936a26fe3ce4c9e993a326c64c05dc80ec⟩,
⟨6533,0x2000e106d83601600a9050026c132060,3,0x63a870f9352⟩,
⟨6534,0xd3767444960f207483601600a904c821c10007903001680b0041,11,0x27ec8790a4902f0536879d8f3901d864e8c9b1930⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨6534,0x1a6e12584001c20c005802a413208704001e40b0041,47,0x25147498d7d1dc03ae46900a91306c6108ca816df1d105fa8bf497ed31d4454ccad93671f9c661879d900326d42af0c9e993a326c64c0b818dbd0cea18d43d684b408c066149bf8f391cbc4e9457b9984325a2ee40be80ec⟩,
⟨6533,0xd37092c2000e106002c015209904381e40b0041,44,0x1c43af846a13d22a5864608a993671f9c537438e99501dba2fa45eb9986096811803d6998532642b6457b867527a65c0ccc2193d327464d8c980bb926fe397879d992d0c6a4e94076000c20063ce49b5017d⟩,
⟨6534,0x1b23ce803c81e00da06002c015209904381e40b0041,18,0x38904bd162811843d68a95308c5fb477e8a9317ae6540a6d0ee132903ce49b50abc⟩,
⟨6535,0x1e40f006d03241600a9050026410e070,10,0x62410c81db261c4a6a94d629b03bf4641136a⟩,
⟨6534,0x33a024b07903c01c00da06002c015209904381e40b0041,43,0x1b6835e0d5e0e8442a08550d20232444200670fcc26ce64e861a137e326c2aacbf71846304c5fb4be219501da413a023099870ee439445e70da6171a661857c960f1b7e64a4641000c20063ce49b50abc⟩,
⟨2974,0x34dc24b07903801b40c005802a413208703c81800b0041,26,0xcad84490f5a2f0c5cf0efd17ae2f10a6d0ee11bce2f2479c992d26d42af0bf6984632a04e58c9e993a326c64c0cc300ec⟩,
⟨6536,0x369daf4d63872038817807403901b00d1044021c100079034817c0b0038,8,0x1ace2ab06af0e801fec39e479c993d⟩,
⟨2974,0x1a6e12583c81c00da06002c015209904381e40b0041,43,0x355054a8d451ce84de874419881b9e1d083a00d20155e369888418bf316e19549b387ad26fc30d076e99871dc22aac7288bce173c6118c131950272c64f4c9d193632606618641063501d8400c79c8abc⟩,
⟨6536,0xd6383c01c007903001680b0041,8,0x150e2f5c5e20ee11bce2f2479c8abc⟩,
⟨6537,0x3757a40cfe87f033010007d03701800b8050026412208f04381e4082020,13,0xf632c381b98985930e11e2464480d901e20063ce4bf69950⟩,
⟨6537,0x1babd916b23537a40cfe87f033019008003e81c00dc06002e01600a004c824410e08003c8160082020,13,0xf9f196634808bf1180331233b083810031e7264e8c131950⟩,
⟨6538,0x37afb4ed9169bb4819d10db030012c08703e81e40c205a02c0104050020,18,0x4f58b3513f62028787872932f41b985d60b1100182af0c9d193632605fb4c230bce⟩,
⟨6539,0x1a6ece888743901c407e83c81e00ed07203501a00c905d02a412c091044021c0e4070,15,0x406ca7f825c2a4c44a48b20fea1d94003c006193a326c30d06411930⟩,
⟨6539,0xd37674443a1fc0e4071032018c08003f41f40f207803b41b80d406803241740b0054827012c091044021c0e4070,7,0x4624a9614a8331630d06411930⟩,
⟨6540,0x6c8b591a9b0b003801a20c904882000b0020,7,0x3e7c6598cec25824b08690193a⟩,
⟨6538,0x6eaf4dda40ce888743f81c80e2064031810007903c01b60d006002e81600a904e026c12c091044021c0f20700308160082020,21,0x198b27a43d8ccc50f3911745c0c6de93d3279e2aac5e7184632a02af07708edd327464d8c9818a1⟩,
⟨6533,0x69b849610006002c015209904381e40b0041,59,0x46fc99610af33146630cc498be322862ccc2f1899312c62547e70fcc08ba30d025a0ee1151c2aac49406571ca22f38cc41846304c5fb4ca81396327464d856c9942326064bc57b9730279e19d49e9973327ee5cc86de8b9e330a2af0641192d0c6a4e940761003227805f479c936a⟩,
⟨6537,0xdd5edf769db22d4de7404960f206c03001600a9050826412008704001e40b0037,35,0x3d487b5168c148e33b0677997a0e84123000619401b4c36fc3d684611c904d847e6160f304c6118ca80d2022105cc8c4698991fa24d9c80194dd1e7264f4c9d136a⟩,
⟨6538,0x3f810007e83e81b8095,3,0x5870985930e⟩,
⟨6541,0x34dc1fc0cc04001fa0fa07403701b00c9054826410e040,9,0x161c16c8449085410ad23246628801936a⟩,
⟨250,0x1b22d7a6a6c49610007e83c81e00e807003701b40d805802a413209504381e40b0011,22,0x7d14a81aa83af88a98d741a8a586c982130b261c0030724193a32303f44801936a1a4044209b38f39⟩,
⟨6542,0x1a6e11808a033419808003f41e40f007403681b00c905d02a414209b04c825010e040,23,0x5174a8692e4276059985b213a62dec47147f411242b1e42a085510af215a42a48c9100326d462fcc7a9918⟩,
⟨250,0x34dc24b08003001600a904c821c0f2058,49,0xfe822c64f68b7b00fa26084c04cc70f631ca666244e41877313062547e898df1f9839209b38edf29ba11842cd13611b4c4df876f193d1dba661c770993a0b305cc8b078dbf326c2e1c5c30b8a330a05f49b513a50c5603b08018f39⟩,
⟨381,0x1a6c12583cc1e00a803c81800b0041,6,0x770887b114e2f184248f39⟩,
⟨2971,0x1ac7d37092c1e60f005401e40b0041,20,0x324a34d44238d5410f62a54c230ea815262f5cca80b9b1d945d60bc48f3b15783c04bb2976d⟩,
⟨381,0x1a6e12583cc1800a804c81e40b0041,11,0x5fb4ca8089302fa65e0424993632742e6cbc680ec⟩,
⟨2171,0x36460f003c8160082029,3,0x21ec4550ee1⟩,
⟨1817,0x34d824b07903c01800a804c81e40b0041,24,0x150034b87710a7e1db83b80c2119502fd25fb438c88930ee439445e70bc610f6218057c8dbf109264c079c8abc⟩,
⟨2971,0x34dd9d012584001c20c0054026410e08003c81c00b0041,24,0x22124b0c75c045d151864a0caf8dbf32523ce4007800c15783b74bed97ed308c654076f193a326c1c640be80ec⟩,
⟨2971,0x3645a6e12584001800a804c821c10007903801800b0041,34,0x6ff92c608ba27ec5000dbe08c03da45158a8c069a2ea85d188471d542e6c79d992d07142af0c9e8f0417923ce476e97db308c654076f193a326c1c640be80ec⟩,
⟨3577,0x3645ac7ce8092c2000ff07e83841b40c904c824410e060,6,0x6fc92c32c1e4d846d30dbf⟩,
⟨6533,0xd916b1f3a024b07f83f41e40e907083681b00c905c026410e060,10,0x881959e1c0038f4b328e3730e246948019361⟩,
⟨1360,0x1b22d63e9bb3a024b0a004d82500ff07e83c81d20e106d03601800a804c821c1020790300104060011,26,0x2a806fa148a1b382bc8d5e0d78466487210b81c6e38f4409159e26da66140698eb80018400c79c8abc26c236986df8495⟩,
⟨6533,0xd916a6f4dd9d0125850026c12808804001fe0fd07903841b40d806002a013208704081e40c0041,29,0x1883245061c435e10dd0178102820f959e19d8025c71e968d2d1e34808848550092a11744af8df932504d8457c99291e720030c9d1940⟩,
⟨6542,0xd916b1f37424b08003fc1fa0f207803a41c20da06c03401920b004c821c0c0010,25,0x13e12a1a4f58b39961b08ba4bccc8a18f225dc4d6481d988231cc639cc7517082e084c1070896f721c842e071b8460⟩,
⟨6543,0x1b4ed90e9b849617809403fc1fa0e106881e40d006002c0104052024,11,0x2a4873a07fd0f6a1ec050008661c7a4b0c79c8abc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨6544,0x3645a6e12584001b40c0058026410e07903801800b0041,39,0x639c708935a21c8663871b998f08c003740c208471d5466147b18be017bc2e6cc2317ed2fca5f6cbd519501dbc3b7479d992d001864f49bf0f04327464d838c817d01f42f2479c80ec⟩,
⟨6545,0xdeb6c8b5379d012585f02000f207083681b00d0058026412208703c81c40c0041,20,0x1782373c7858ccd1c6a3d886598fa21bf041049d290031e726514c9e993a32802f5cb079361⟩,
⟨6545,0x6eab645a6ece8092c2000da06002c013208703c81800b0041,45,0x6c50cfc200434f88dd0df61c5024a80e008ba66444a917ec306c5f60c25984530866104c230a8c329864f875c8f3b00182af0c9e993a326c65009bf071902fa2f2479c80ec17ae2658cc800fa1b7e2be4c941929⟩,
⟨6545,0x3645a6ece8092c2000da06002c013208703c81800b0041,30,0x75c0baa221237e0961845d32be6118bf697db32a06644c9413612c1e64a49d2800f001864e8c9b137e0e3205f407d0bc91e7203b05eb9990⟩,
⟨6546,0x6f5b643a6ece883f018007903881a00b004101800a4036005,19,0xed046000600fd8246c32c02f20f605fb0bec1842308a610c5d48f62157865145eb8184⟩,
⟨6547,0x6f5f69db2104001e40d005801c00c0052024,8,0x1ce81ff07428d7d153c1ec0c2317db⟩,
⟨6548,0x6c8b58e10007e83841b40d806803241600a004c824410e060,7,0x61cc87218691c2237f0c75103b⟩,
⟨6549,0x6c8b58fa6ece8e68c40a1980a004a01c20da060028013208703f81e40e204101d00a404201b,17,0x37003261b08323864813f61ae87de90b81e7664b41c5000c20063ce455e0bd7⟩,
⟨6550,0x19908003f41e40e106d03601a00ba050026c132060,4,0x1c20639c70e1873⟩,
⟨6551,0xda76c8b4dc24b08003681a00c0058026410e0790300160082010,47,0x23000c986c22fd85f604fd86ba308a610c7de90b815182be0ccb0dbe2c1c64a022e9994274a400c9bf1992332606105eb8abc108e3aa879d8f0433222658cc8193d327464d838c817d01f4003031a846017923ce4076192d⟩,
⟨6551,0x6d3b645a6e12584001b40c0058026410e0790300160082010,27,0x2a30c210dbe306a11744a912c3332e64b455e193d32802f2479c8bd7132c664075519911e763c10c9d19360e3205f407d00ec⟩,
⟨6551,0x3755b22d37092c2000da06002c013208703c81800b0041,42,0x6ff8db81ed027ec5460ba5145c2548c2198352fb05f5c07019973324664cca6193e325a18d455e1945327a65005e48f3917ae2658cc80eaa1e763c10c9d19360e3205f40760184108e664407d000c⟩,
⟨6544,0x1b22d37092c2000da06002c013208703c81800b0041,35,0x94cbe807f40fd8399448c8e8516281ff06be8a9e0f606118bf697db32a0665c0c208471d5466444cb0bd733203c1079d800f00182af0c9d19360e3205f407d00ec⟩,
⟨6544,0xd37092c2000da06002c013208703c81800b0041,36,0x1bfe118471e881214002a1ccaf8dbf1df63da452a0aa8175c6118bf697db108e2aa45550bd732a021ec770994833203cec79c800f00182af0c9d19360e3205f407d00ec⟩,
⟨6545,0x1a6ece8092c1b40c005802a013208703c81840b0041,34,0x884103b33183ae022e8461176c64a0caf87721b7e64a4007800c179c3b74ca0137e1dc2394479c97db2fda6098c231950272c3978c9e993a326c1c640be80ec⟩,
⟨6544,0x69b849610006d030016009904381e40b0041,30,0x4b0865d33262abc4238eaa33220624c230f0432a03b7477093961ca22f3872f1990327a64e8c9b071902fa2af079d8635274a03b000600fa⟩,
⟨6551,0x1ac707802000f207003401680b0038,5,0x184632a02a3076f0edd⟩,
⟨6552,0x369db22d37092c2000da06002c013208704001e40c0058,51,0x373c1e18ccd1ec438d4659999400da01807d1104112a40bc80d598362fb06008bfe984330826100cc98a8c274a400cb07818400186514c9e99402f124df879c93611c902658ccb88a810f02120c988b87327464d85c50dbf170c664007600fa⟩,
⟨3576,0x1b22d37092c2000da06002c013208704001e40c0058,30,0x6fc12c303565f6c55199501dee6530ccc13a50018583c43c08a8109064c45c380fa01d85e249bf0f391e084d84724193a326c2e285c31990⟩,
⟨6552,0x6c8b4dc24b08003c01b40c0058026410e0790380180080029,34,0xb398e79238608707b198bc196666508848fa32082410096181ab2fb6654076f0edd274a0030801960f327a22a0ca0178926fc3ce49b08e48327464d85c50b86⟩,
⟨1678,0x6c8b58f9d012584402000ff07e83681b00d0064826410e07a0388180060008,24,0xd1c0f8cc75170405341a5c2700e112dee1af0acf10e4217037fcccb13a52c1e5e249b0845d1bf23920c941929⟩,
⟨1678,0x37adb22d37092c2000da060026410e07e03e01e40e20680300100060029,47,0x2cc60a867e21c2351414c136d006a0224acf0cb31c7a5a34690068e15a65ea0c2397d92fac5f5419481ab08ba37e47b10f68071418d457c9928325206100061945327a65009bf0f391b4c36fc9b08e48327464d85c50b86⟩,
⟨3576,0xd9169b849610006d030016009904381e40c0058,45,0x16712dfa61a08e18eea1c6c38d46fe18bc33283e8881d8fa320804b0c0d597db0d1c3b9c7740996333037e09b08e4826fc5e249d2800c20063ce4b078b8611502120c988b8701f403b0ca2993d327464d85c51990⟩,
⟨3577,0xd91e5d82000fd07083681740b0050026c13209104381e40c0029,20,0x2cd459ccb6591c31c6a4d68c5e18b41f443e8c82001be26fe3cec00610031e725f6cca81948⟩,
⟨3818,0xd91ebd358fa3ece8092c1e40da06802c0140099048821c0f20710340160060029,24,0x1cd42a483da0a4513fc357886e90e426fa61cc7d68fa3274a400c79c960f03080030bed8a9c308c6540ca40878⟩,
⟨3576,0x69b849610006d030016009904381e40c0058,48,0x1cd41ed010d0a0019664b189608eea1b4039249ca8df91ed23ba03f3859a15381ec00d598462fb6265854d99501dc265206fc0f39274a18ac6df960f325064a45c30878115064e8c9b0b8a01d806104241931170e664007d000c⟩,
⟨3577,0x6d3b5e9ac7d1f05e01b40d806802e81600a004d826412208703c81a00b0038,18,0x73c96731524470c52290af13fc35788cc90dd21c84d68c5e18731f46400c79c993d⟩,
⟨3818,0x358e0f007002640f206803281840b405802680e006e005,9,0xd2c148a08585490e85308c65409cb193d⟩,
⟨6552,0x22907f83b816e0b0057827c122087,4,0x2466406ca04912a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨3102,0x34dc24b08003681800b004c821c0f2058,72,0x11e823e43da9998274c3b0c9f907dd26f430786a28d2c1aa82a743f20a591ce839e4775187730e861c49ab90dd2b3c28006598cec258c4b049610df90b3406acc2317db1ed236989bf19401ec665407298e541dba3b849cb088e1ca239786fc0184115021e0c9e8848327464c4b078dbf326c2e1c5c30b8a33203cec79c93a50c5603b000600fa⟩,
⟨3576,0x69b849610006002c013208703c81c00c0058,35,0x40ecc75127a2dbe0790cc798462fb62f805d5195017363b7876e99422e662af045a0f3b0308003043d884701f44dfccc40dbd327464d8c980b862e6430780760f39⟩,
⟨3577,0x66e84620d806802c013c09c04c821c082021,3,0x40ec3bd07ad⟩,
⟨3818,0x1bd6d90e9bb3a22310fe04001f40dc06c030013207903881a00b00300148080036005,15,0x27ec0b892dc32986628c9f199232a03cec79c993a326c64c05eb8b86⟩,
⟨3577,0x69b8496100068030016009904381e40c0058,39,0x40ec93d01e42fb63ba86fc991431cc63a8b6f863500184fdca0c93d3279e4e94ca1173312c22bdcc968abc1168211c07d0f3b26fe66206de993a326c64c05c31732183c03b079c8df8⟩,
⟨3576,0x34dc24b080030016009904381e40c0058,33,0x48014001de80d4045d2d2a4b0c6fc8bd71bf0662079c800c1b7a4fdca0c93d3274a649cb98192d15782e1845a084701f403b079d993a326c64c0b990c1e⟩,
⟨250,0x1a6e12584001800b004c821c0f2058,16,0x111c39445e70df8327422d0c9b0847170c64c0b990dbd183c03e879d80ec⟩,
⟨2656,0xd36092c2000f006d030416009904381e40c0058,39,0x3ec8acf130315364b14960845d10f02980cb48849322863707518b3f315a3b84ca40b6d1c8c5e1c7808fc01f8a4da0c398da032502dbc6df992916c064c000610031e722fec9b81374⟩,
⟨3102,0x33a024b08003c81b40c906082c0132087,5,0xb5d26d0583c9d28bfb⟩,
⟨3576,0x6c8c49610007903681920c105802a4132087,6,0xaa490f4294a53689b80c1e⟩,
⟨2656,0x34dc24b080036816009904381e40c0058,31,0x4df07df98ad16da58880f28a9b10f0211c6fc0c1e1d465f6c77099501bce39209cb1395327464d85300e4c01d800308018f3917f64dc09ba00fa⟩,
⟨2887,0x6bd34d9a3e08003cc1e00da06082f01740b0054826c13208703c81840b0040,30,0x8ca145d2606542c7b08f631ca6658875c0a09168e26fc8018f3926e83b945b79785308c65407658f012f1a3944c6e1914315a2db49b80b60⟩,
⟨2887,0xd36092c2000f006d030416009904381e40c2058,44,0x25c6516c981961f1ec23d8c7299962114e21e04248b4732286370c56984616da65407e00ecb30e65e34acb17872f0a3c0456c0da616de307857c960f1b7e2d80c9813a520063ce45fd937026e83b847728e51⟩,
⟨3577,0x1a6d12584001e40da06483041600a904c821c0e4070,7,0x552487a14a5186832089b80c1e⟩,
⟨2656,0x1a6e12584001b40b004c821c0f2058,29,0xfbf26a8079443c0eaa108e37e4bed9950183c3c109cb1395327a64e89bf1936168e3b847288a601e7603b000610031e724dc09ba00fa⟩,
⟨2887,0xdd5e9bb3a224b0e004001f40c105c02c01400710340180074011,9,0x4b12b3c588872a8acb16da4e945fd84ba⟩,
⟨3102,0x6eaf647a6e12587f82000fc06d83040f207203881800b0011,22,0x9e28f0f2b5c35f42580a001dce2b1c5048f6315363cec9e993a5308c6540ca38ea309742bdcc969732⟩,
⟨2887,0x34dc24b08002c015209904381e40c0058,71,0xa5420f809300da09800fc112922c83c3473d175526583af8b0e164a331a4f48b110c1e0f5a2d1c25d045d168c6450c2f19191f986264c4b189522785294a6d113f20063ce4007800c17f64dc09e986750c6a4f3c9d2973015ee64b4c98992f2f5465409cb19421d463b840760e4a2e66653477c0de726e803e8c9d193632605cc8b970a60⟩,
⟨2887,0x1a6e125840016009904381e40c0058,49,0x7c51e1a39e875f161c2c944f48c8a18ad16da01b4b1102f503ca2a6c431018410f0211c5a3994d1d463be07708de71c943cec0060bfb26e05cb89e993cf274a2bdcc9697db32a04e58c9d193632605cc8ca1173314c003b09ba00fa⟩,
⟨3102,0x3757a6ece887002000c105c02c014009b03c81a008003a,6,0x52f09fb2c4439545658b6d⟩,
⟨3577,0xdd5eea769db22d37674438010006082e01600a004d81e40c205a02c0100074005,13,0x197a1ec639584fd96221caa2b2c5b6993a326c64c0c231950⟩,
⟨3818,0x6eaf58f9ba12583f01f40f0070027813809904801e40c205a02c0080022005,18,0x69606da1a9e1d043a004de140065e835d0e5304683d8cc13184632a03b8476e8e51⟩,
⟨4972,0x1a6e12584001600a904c821c0f2058,82,0x53a959e14005aeca418cef24a433f07f5152629fe48f092702602252459076c932c16fa59289b6198d2c443ba86fc879b08ba2d18c5f191431666178c3b986231346264c4b18951f9c3f3089e14a5186832088018f39001e00305fd93702e0636f4b9713f728324f4c33a8635279e4e94b980af7325a64c4c979945272c6508b99937401f43b747820ee11ca22d1c076193a326c64c0b990a60⟩,
⟨250,0xd37092c2000b004c821c0f2058,54,0x80f119122ec66289e9186b32286178c3998b0315a62b87b18c1e1ca607940d4088f10f03aa8423936c1e083b747708e51168e6118bed9950272c64e8c9b194232602bdc9e793d32e664fdcb990dbd14c04dd09b80bfb01f43cecc9693a501d800308018f39⟩,
⟨2191,0x34d99d012583c01800b103c8180082028,12,0x2fda1cd0ca804951dc2652022e8bc6107c3ce4c941929⟩,
⟨2656,0x1a6dce8092c4601000780384152099048021c0f207002c0158060020,32,0xd4619f829280bc00da32cc67600492d1a3480bd5010f220c4424ca80d2d2f123124ca00ee01dc2320879c800c1b7e64f4c9d193608ba64a0c9498bf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨2887,0x1b22d36e74049610007083681920c005882a4132087,47,0x4464b1a9577274c488898092e22a305a54a4290212b1856788d816751fba517c8e28ffa215445348848d5e2f1231246d30c821aec36fcc9d193630e462fc7da13a52c1e620cc3b98a730e26260c3a11a526fe4da89b09003⟩,
⟨2656,0x1a6ece8092c2000da06002a413208703c81800b0041,33,0x48b308c5fb4ca80aa832902d1c5eb8a60092a11747da127d26c24dfccc4193a326c223c9b508ba274a03b08018f39133c35d807d0abc1b7e583cc941929⟩,
⟨4972,0x6c8b58e10007903c01c20da06483001740b1054028013609904381800b4056,24,0x2cd459cc8e18e1a1c6a37f4961926331ce62f4c4f18b330ee61d8c39987430e461c487211631abc3698801937f⟩,
⟨2656,0xd37674049610006d030013208703c81800b0041,42,0x71b92c321be3da422e89fc155429505d7195f308c5fb4bed884817ae654043d8ee132904db09b0937f331064e8c9b071902fa2980c9419242c1e36fcc948f3b1e724e94076000f001835d807d0abc⟩,
⟨5061,0x3757b22d6387f03901a80cc84001d00da06c03141740b8054822010e07902d01600ac04d,21,0x14852a4646c0b0d96742ece517c6e78f631ff4149410b810f1abc34b46d30f3900186540c388c15⟩,
⟨5061,0x6eaf645a9bcdd092c2000f007403681b00c005882a414009904381e40c0058,34,0x4483c008ba19983358dbe278a4994c4f0c15196661d08e28d201fd037f486a9918317e453487111a021ac18d400610031e7235d89b519402f1264e8c031950⟩,
⟨6544,0xcd83fc1fa0f207403841b40c9054826410e060,7,0x38f4acf110821f861f0c3c937f⟩,
⟨6300,0x6c8b4dc24b08003841b40c0054826410e07903801800b0041,43,0x50e49df910c22106450c3998a0313862749329345332035785f00da60e3a656c93d0db808c01eb49e297ed32a030d07700c82325a4e94076099e1aec03e855e193d26fe3ce47821789327464d8c980a60⟩,
⟨2978,0x1b4ed646a6c1c20d103c81c40d005802b010406001b,24,0x182c19983360c2713862e885460d7d174a28c0c21183a300e60d4c198cec12a45a3c6900f39157864f4c9d0bd7⟩,
⟨6552,0x1baad6469bb3a224b07903841b40c005882a413208703c81c40b0041,27,0x4e98cc1987c26964d3c3d6910821c42e88a6e994c327c3ae479d8635274a03b04cf0d76327a64e8c9b193026d44dfc79c8bd7⟩,
⟨5061,0x3757b22d4de6e849610007803681b00c005882a414009904381e40c0058,15,0x5bd098210e42ea24b60c3894d529ac5364a6c13c51e724da8bc4993a⟩,
⟨5061,0x3645a6e12584001c20da06002a413208703c81800b0041,25,0xeb80916656c6dc04600f5a4f14c2317ed32a066605eb989c2f126500c9680ec01f42af0c9d1936326029809bf8f39⟩,
⟨5061,0x1a6e12584001c20da06002a413208703c81800b0041,22,0x4db8afd16283c3c54f09fb15522aa052a18462fda2f5cca80ee132904f149bf8f3b1e7203b055e0a60⟩,
⟨2487,0xd37092c2000da06002a413208703c81800b0041,32,0x136e24a458a0f0f13b227ec5e18a9e1afa28b0c2317ed17ae2f10ca814da1dc2379c9cb139517924f1479c80ec133c03e855e193d327464d8c980a60⟩,
⟨5061,0xd37092c2000da060026410e07903801800b0041,53,0xebe2c3607e0742991426b239d0c7318e72e105c103da8e112dee27ec8720dff1c6e01b423002f201ba663cc2317db175465405f00edd1dc02e6cc96899e01f42af0c9e993a326c64c00be88b41e7606100060b8d1904384843d8847136e29800760f39⟩,
⟨4972,0x3645ac708003c81e00e106d03241800b1054028013609904381800b4056,9,0x189e30e84d94872151f2a7e35789b60da6⟩,
⟨1405,0x1b4ed37092c2000da060028013208703c81800b0041,54,0x6778933306c3d0465998430afa28c085789fb2b3c5bdc8cc90df21c8665833e864d0cdc1aa49b6192d274a18ac801817d1c242e88ca00b8d10f6320879c8d763324664c0c20bd7157822d042389b701d83cec4cf00fa278a64f4c9d1936326029800060635⟩,
⟨1405,0xda769b849610006d030013208703c81800b0041,25,0x18452fb42a300700db808c015f4c96800c157864e8c9b193011683cec5c6887b108e26dc53000ec19043ce45eb93c5⟩,
⟨1405,0x69b849610006d030013208703c81800b0041,49,0x4232f9a193435487121cd04db07428b140ff8118054f0d7d0f600374c2317ed2fb6654077b994c0afa2f5c9e28f04171a21ec0c208b402fa211c4db993a326c64c05300f3b19043ce4c968635274a18ac076000c133c35d807d0abc⟩,
⟨2487,0xd3603c01800b103c81c00c2028,6,0xca817ed1da4253841f099e⟩,
⟨2656,0x1a6ece8092c1b40c005882a413208703c81840b0041,34,0x7f4071a1966458c10b0d541abc34b46d30dbf32520030801899e1aec65003b8137e1dc24e54a6e8edd1e725fb4ca81396327a64e8c9b09b7117439440760e5e⟩,
⟨2656,0xd37092c1b40c005882a413208703c81840b0041,24,0x13b22cd437a8a600e285fb4a6e99501dba4e58c9e993a26fc64d84db877011743ce44cf0e5e179c3b8472880ec⟩,
⟨5061,0x1a6ece8092c1b40c0054026410e0790308160082030,37,0x198c21c44db475c045d08c219fcccb992832be1dc86df99291e76003c0060abc179c65009bf0f391dc23944bed9826308c1a74bf69950272c64f4c9d19360e3205f40760e5e⟩,
⟨1405,0x34dc24b080036818009904381e40b0041,27,0x664c7550847278a0624c2319501e083b749cb193d327464d838c817d14c03b847288bce1cbc15f455e0f3b01d800304cf00fa⟩,
⟨6300,0x19d012584001e00da06483001620a904c821c0c0040,8,0x168e392077085980c5664e8c9b0b8a⟩,
⟨4972,0xd916b1f3a010007803681920c005882a013609904381800b4056,4,0x26d84d84bc48e48⟩,
⟨6550,0x37afaf6d646a6c2000fd07983841b40d005d0280136099048821c0f207103401800b005602200a404e014,16,0x205a32ccc75021a1c6a39c06e787e60a4a355069a800c327461189bf8f39⟩,
⟨1283,0x3647a3e03c81c40d005801b80c0052005,19,0x23900fc08c71cd42c503f007b40a061ec054e184600ca01b417917db32a065200c20878⟩,
⟨6550,0x37afaf6d4d84001fe0fd07083681a00ba05b8280136099048821c0f207103401800b005602200a404e014,5,0x19962e1637fc6fd8f39⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1283,0x34dc24b080036818009904381e40c0058,69,0x9c104345b4c12e18a1264c39a8814187126ae1f98add90e422c64dec6aa0d5e272a34b06d0199621522a684ff0a000a063da477407e70ffc01b4032859a15381ec017901ab308c5f6c54d99501dc265209b60184115021e0424189c274a18ac07610031e72003c006099e1aec03e86df99252c1e2e18c988b87327464d85c5057d⟩,
⟨2497,0x6d3b643a3e07903c01b40d806b83341920b1054826410e070,15,0x5310a8e8ed92a0a44a4893910c233861d87f414dd26d4400c8b190aa⟩,
⟨1283,0x1a6e12584001b40c004c821c0f2058,52,0x20505b4c8720c990ffa11847298e540f6006ac54e80d13326061045408781090270465990aa042c6118bed96f726fc6500ca80d541aac3b747709396272a34b07288e5e0a0664f4c9d19311b7e64d85c38b86171415f479c80ec001826786bb00fa⟩,
⟨1405,0xd90e7fb3a224b08003e81e00e106f03701800b1054826410e0790380104040011,18,0x46a00e22a3a3af8b9a991821fe1c74ca814dd1dbc3b7479c800c133c64e8c9b1930⟩,
⟨4972,0x6ea849610007803841b60a904c821c0f207102c0158082030,26,0xc7510ff2dbe53745d1194c327c3ae479d863527a64f409e793a532845cccc9d193632605cc89bf8f39151c2f5c55e0dbd⟩,
⟨4972,0x34dc24b08003841800a904c821c0f2058,34,0x35d06be0e145fb4ca8136c17ae15f43bd045d254a03b04cf0d7601f44fdca0c93d327a04f3cb9819422e662af05c3173232642b6433a8635274a2bdc281992d⟩,
⟨1356,0x34dc24b080030013208703c81c00c0058,58,0x2a6191931561fc83fa056731ca63a86ff89c62dbe49e8cc78a9d0f6006a0c2317e52fb62ea8ca80be01dbc3b745cd899e2e5c50649e993d00cea18d49d299422e662af09bf8f3911683cec0c2000c1aa834b443d884726d866205c300ec1aec03e86de993a326c64c0b990503⟩,
⟨1356,0x1a6e125840018009904381e40c0058,53,0x6c20c722300320019302e2147c4e3006d08c0653017900e0327c5fb0bec1950308a610cc209846153c2f5c2a6010f1aa834b443d81841168211c9b6137f33103cec79c8635274a03b0006099e1aec03e86de8af7325a2af05c3193a326c64c0b990503⟩,
⟨1283,0xd37092c2000c004c821c0f2058,18,0xbf6995012504e585e70e5e0a9864e8c9b1942170c64c0b9997320a0603b04cf00fa⟩,
⟨1356,0xd9083c01c00da03c81c00c005a01800a4022005,9,0xd111525f6cca099501b3e3b807708878⟩,
⟨2971,0x1a6c12584001e00da06082c413208703c81800b000a,59,0x5678ad70cb716e65b4cb1110a71ec43da07878ee71dd02a7454f10aa006a35506af8d251b3e2a70ca4184332a05f60bec97d52fb6038044e854c316061d4c388b4a065265a46d0042d030821e045d0dbf325221385b019300c5600308018f39133c35d85fd937026e849ac9351280⟩,
⟨4972,0x1babd63892c38019c0cd04001b40c105d02c414009904381e40e807103001680b0038,42,0x8f393ef26025aec90a959e274c5b4cb1813bb2b5c5034853932616e63da478796221dd02a7454d8a8717f63a8c6f38e48308c65408b190aa1f684dec8019370274a61c48720d5e1b404dd06bb0f39⟩,
⟨6505,0x92c44219a08003fc1e40df06d03601a80c105d02dc132096,5,0x13a6261e5050ad713a5⟩,
⟨2061,0x69bb3a024b080036813208704001e40c0058,95,0x485465292501b9e54209e30ebe1f3034802928b73129e3a3440682002c443b0474b8e781e8013907b484b032d232cc99301ce1e1e35f44cf0e491d4660e4c23194d1df0379c57c9924318e6388c878d56021e458c8550fb426f6400c9b813a530e261c88720d5e1b4028004090a0926d835506960d76315c61fcc3c9368272a3ce42e1960f1b7e3b84070842d325218ac00617db32a04e5893512801e762d84724193a326c2e6c076038a26e82fec28180fa⟩,
⟨2061,0x34dd9d012584001b409904381e40c0058,47,0x2dccb1115ae1ec63da47738ee8101a2048504936c1aa80384c57187f30f234b02168b6126d0170cb078dbf32523cec79c862b001835d85fd9370272a3b8472417db32a04e58c9d193617360e28935128001f403b09ba0503⟩,
⟨2913,0x34dc24b080036815209904381e40c0058,53,0xfe8233832cc894821a1d1a39a852c8a9d14122764855116326f635786aa0da01a5836e83398671277c5368a59192d0c6a4e9400610031e7235d87248ea31dc23920c231950272c49a8940194d1df0379c9ca993a326c2e6c07d038a01d84dd0281880d⟩,
⟨2061,0x1a6e12584001b409904381e40c0058,71,0x48f0a9c9414214e097cc328b73264c61c8c3891a31f7e3ed078790e42154458c9bd8a9d1abc35506ab0f691b4034b07740dbe2c1c1f9c3ff162208ba1ec054d81e501aa061043c084716c22034c2317db1d463b84ca80de71c904e589ca993a326c2e6c79d992d07144e9407610031e72003c006099e1aec2fec9b8137424d44a0028180fa⟩,
⟨2061,0xd37092c20009904381e40c0058,16,0x32fc11744258af72e6019d4b99080d325a18d49d2800c26e84a0028180fa⟩,
⟨2913,0x6d43645a6cce8092c25011007803681820b104c821c0f2020,26,0x6a98ef81a56348045488ab1d70122006988ba15b0213879c800c133c35d89b8126a250036fcb078af90b8610b4c94862b⟩,
⟨2971,0x6eac49621d06c035c1820bf04b021c0f206803081600aa038,17,0xcb72b3c5b4cad710a71ec63da47878e531ca82a7453f1846042c0030ca80d54⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨3777,0x1a6ece8092c2000da04c821c0f2058,74,0x6e7874923ce4c0436e8e54274c1af07b4940b2b5c20485048b9b01a63ae090a8fe8277632cc5b994b130fc61dc8551163042c35507df987330e461c46af0d2c272a3ed02d8993a26fc64d85b08da6046c10b43ce85c32c1e36fcc9493a50c5600308018f39133c35d85fd937026e83b94ca00ee12f545f6cc1319501dc03944406926a2500140c07d00ec⟩,
⟨4972,0x1a6e12584001b40a904c821c0f2058,54,0xa6216cf1db244a4886119c30ec3fa065990aa22c608586aa0d5e1dd434b06d3045d1b741e68b0713c00ce619c461a14b2190464b431a93a50018400c6bb137032806540770126a250003e89bf0f39272a4dd02818f04327464d8c980ec11dc2394440680ec⟩,
⟨2971,0xd37092c2000da04c821c0f2058,51,0x61c45cd90e4215435785b98d2c1b4c58886df0f631f7e117472981e501a6664c0c208781d54211c9b60f041dba4e54c9d137e326c64c07608f3b325a00308018f39133c35d85fd937026e83b84bed99501dc03944406926a2500140c07d00ec⟩,
⟨250,0x69b849610004c821c0f2058,24,0x1a622d022e884b2e6019d4b990b9b2fb665407700e51101a49a89400503133c03e879d992d0c6a4e94076000c⟩,
⟨1283,0xd9169b04960f006002e80f2060,3,0x2f185c10f39⟩,
⟨2061,0x358fa6ece8092c1c20da06002c013208703c81c00b0041,30,0x7d1935a25863ae022e999732be2af09d29003001e00307b600fa1b7e583cc94192926fe5f6cbf6984632a03b78cc397891dc24d840760f39⟩,
⟨2971,0xd6383c010007903801680b0029,3,0x665c4540878⟩,
⟨2061,0x1ac7d3767404960e106d030016009904381e40e0058,14,0xc988848170e661c4068f3926c25e247708b9b1b7e3db007d00ec⟩,
⟨3777,0x3757ac8d36892c2020f207083681ae0a9050026410e07903901c00b0055,34,0x7b50f592b38085cacf132619663f74baf96d32dce3fa07fd110621c430d09b50f3b19040030801937f326c65408b190aa30ec6404c389898317a61d08720f39⟩,
⟨2061,0xd3767404960e106d030013208703c81c00c0058,32,0x332e3ae055e0dfd1036498c760989e30ec61d08720d5e1a5a35d84068b9b2f123c1076f193a326c140c6d319401dc23ce40760f6c01f436fcb079361⟩,
⟨4972,0x69b049610107803841800ba03c81c40c0058,9,0xf692e9a2aa8ca40bae1578140c5c10f6c⟩,
⟨6505,0x6b1f3a024b08083c01c20da05802a413208703c81c40c0058,19,0x5d347b48bae2eb02aa80bc14d529ac2af087a93430b304e943158f6c2c1e4dfc79c9361⟩,
⟨6543,0x369dac8d4de74049617007903841b40c9058026412208704001c40d0030,25,0x1239203c3b0c6760cef2d64466449c893331a06310c398cb31f5a3e8c8209040274a400cb07937f26c22548c9e993a⟩,
⟨6550,0xdd56a6f4dd9d012583841b40c005802a013208703c81c40b0041,39,0x200407009011ed05d3446e87180e281c4824a845d331e5fb0c1b17d8308a610cc230a8c329864f875c8f3b1e72003057c992832526514c9e993a132c05f45470abc1b7e3db007d00ec⟩,
⟨4161,0x1a6ece8092c1c20da06002c013208703c81800b0041,63,0x33ec6718e232dec3da4761974d12722a6cb351673203c5ac875c11c32332439085c18e431a063109ad18bc316861cc6598fa21f5a3e8c961904120801174caf984630725fb4bed9950332c2a380be8abc274a400c007800c1ed836fcc94192926fe3ce49b0899632d264e8c9b136c2c1e03e8076080d⟩,
⟨6543,0x1baad4de9bb3a024b07083681800b004c821c0f207102c0100060029,20,0x331e06acc1b17d830862a30ca61789327c652079c800c115064e854708781b7e3db007d00ec⟩,
⟨4161,0xd3767404960e106d030016009904381e40c0058,35,0x348c6b08e851aa81ff07b48d7d153c2aac3d8174d308c5f6c54d9950331e06104540878109064c45c39041132c65a40060f6c1b7e64e8c9b136c101a583c07d00ec⟩,
⟨6505,0x1baad6469b44600f0070836815209904381e40e205802b010406001b,13,0xba2221065306249789327c3ae4ca40f3b19043ce4c9d1936⟩,
⟨6505,0x34dda6dce8092c1c20da06002c415209904381e40e2058,41,0x3751d44240446e8f6909162aac38a07122e9a6118bf6871d32a065a424a8a8e08ba2af09a1927d0b300e2831a93a50c5603b07b600fa1b7e583c57c992832524dfc79c9361327464d84cf0d76⟩,
⟨2978,0x3755ac8d4de7404960f207803841b40c005882a013208703c81c40b0041,34,0x91e94f924c64934c4f025c30e661d0c3891b621c842a88b18ba21abc65306d3193e1d72652079d8635274a400c007800c1b7e583c9bf8f3926c264e84cf0d76⟩,
⟨6543,0xd6384041c207903a81680b0056,3,0x34b46bf8d54⟩,
⟨381,0xd3767404960e106d030013208703c81800b0041,37,0x10e41abc61d86d30dfd15503ae054f045d32be6118bf697db32a02e88547017d15783ce4007800c1ed864a0c94936132d2663c6bb1041327464d89b6080d2c1e03b06df80fa⟩,
⟨381,0x69bb3a024b070836818009904381e40c0058,47,0x53e491e924d04b861ccc3890e42154458c6af07fe1b4c06ac3d819482fb06540c219846153c06104540878109064c45c3817d331e65a46bb099e208264e8c9b136c101a4d849d280ec20063ce4007800c1ed803e86df960f⟩,
⟨2061,0xd91092c1e00e006002e80f2060,4,0x326c64e82818e48⟩,
⟨2978,0x1a6cce8092c1e00e006d030013208704001e40c0058,12,0x330c223c424998210f62e086df984632a06520406960f⟩,
⟨381,0x34dd9d0125836818009904381e40c0058,20,0x109021e0c988a87167e2e1c75199881bce64e8c9b0ba21dc220340be960f1b7e03b07b600fa⟩,
⟨2978,0x1ac708083c01c207903801a00b0041,6,0xba68f6917542e8c770193d⟩,
⟨2979,0x1a6ece885001d00e106c03001520a104c821c100038,5,0x195b08c01eb4c968b86⟩,
⟨3777,0xdd5ec8b4da24b08083841b40a9050026410e07903801680b0056,9,0xec11abc34b46d319401e085e24c9d1936⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨3777,0x69b84960e106d030013208703c81c00c0058,50,0x4483c008ba19983358dbe1d82305465991c52d1a34808a68dfd317e438886b11a0174635d8cc2136a1d543ae05d118062fda6540bc48f0432803b807708f3b325a18d4076000c20063db007d0abc170c64f4c9d1936326005f49bf8f39⟩,
⟨4161,0x1ac708083cc1e00e103c81c40b0041,10,0x7b4974d15542eb8bac17892eda5d947b60abc⟩,
⟨4972,0x1b22d3767442f014008083c81c20da06002a413208703c81680b0056,24,0x2dce4c9887111a017463ae078790aa22c62a785560d5e331e36988018f6c15782e18c9d193632604dfc79c936a⟩,
⟨4972,0x1b22d3767444960e106d030015209904381e40e2058,45,0xcfb19d8374cb4a91061e803da48840c49322462fcba693431ec619f4332864d0cdc19b06dc06a926d86158c2818462fda6540ccc1940190464b431a93a51ed84dfc79c8d7633084104c9d1936326003e80760b86⟩,
⟨6495,0xd9184041e00e103c81c40b0041,7,0x3da4ba68aaa175c65207b60abc⟩,
⟨6505,0x1b4ed646a6c46017907a03701b00d504c81e40e206801c00c0052005,12,0x199632cc0cb8e852cc439e4978937a1e7264f4c9d1304⟩,
⟨369,0xdd56c8b4dd9d1118881428012807083681a00c0058026410e08003f81e40e205801d00a4036010,20,0x332a64a00b8845d13f640ec9ab98761e7600305c3137f1e726530c9f193a326c64c0230192d⟩,
⟨6530,0x1b4ed646a6c46017907e83701b00d504c81e40e206801c00c0052005,2,0xcb49708⟩,
⟨6532,0x369db22d4d872029c14a0a303a41c20df06d03501a00c9053028013208703f81c40b4051,29,0x25907f83a60642041f2eb233ec65c825c2ce633b0c3891c32dae439085511631aee5be86d30c822006003c006193d32744dfcca00dd8⟩,
⟨369,0xdd569b84960e106d030016009904381e40c0058,69,0xfa330e619f422e90e40c9a1aa46df16f73308660871a110831d462fc0b893a520064dfc8209737300e5fc4bfe984012a43ce4ca0046001ba64b43ff07b02fb0248832c17ec308a60d8c218ba51ed05d34cc90635328a664c4cb01840018211c55e0f6c327a6530c9f0eaa26d83cec782195f1d822e1807d193a326c64c0076017d⟩,
⟨6530,0x369db22d4d853829414607903841b80da068032414c0a004c821c0fe07103001680ac051,15,0x661071a110831ce62f4c3b187330e843906ab0d5e1a5a3698c9d137f⟩,
⟨369,0x6eab4dc24b070836818009904381e40c0058,69,0x6f504a6108c4818dd10c9a19b833606a9330435d80b889220ffc118032c09520f600374bf617cd306c5f60bfe97f1300e6144be798453088610cc200ba51ed05cdcba6999233266530c9f0f39325a18d49d2862b001e3db055e1945327a4104ca00eaa1e763c10c9d1936326026580c2084726d8657c5c300fa01d83b040be800c⟩,
⟨369,0x34dc24b070836818009904381e40c0058,44,0x8465f2c35486471ccc34b448c87121d2e35b07428d5416283da46be8a9e01ba5d34c2317ed2fb62ea8ca80171132c3aa8423936c1e08657c7608f3b0c6a18ac076000c1ed803e855e0b86327464d8c98017d⟩,
⟨369,0x1a6e125836818009904381e40c0058,50,0x75f14bd22482f0c659894f1cf45368894194d308c60e40e70e931cfa211c4fd895e1df065405548a9315502eb843d8a541dc219746f39396272a2f24cc40e4902e264f4c9d0abc326c2e18c98017d1e763ce431a93a501d800307b600fa⟩,
⟨381,0x1a6e125830013208703c81c00c0058,44,0x104862607fc187421be56788d40ba32fda3aa875c19501e082e6c5d10ee01dc23cec64110032e065cb89e993d0279e4e94ca1173332762a3855e0f6c01f44dfccc4193a326c64c06de8b862e6405c40760f39⟩,
⟨2707,0x1b4ed90e9bb3a2140070836c1a00c906002a413609904382000c0038,7,0x63a870e91a017465374801937f⟩,
⟨2707,0x1baad37092c18009904381e40c0058,52,0x11ba24644600a1d03263da04e3174d24f466480f2084715262548bf618362fb06114c21984615186530c9f0eb91e7618d49d2800c15ee64b4ca299422e662a3855e0f6c01f44dfccc4193a326c64c06de80ec1e7225d00be93f728322e18b990171⟩,
⟨2978,0x6c8b4dd9d10bc05001c20db060026410007903881a00c0058,13,0xafd138c2c505240a9e1b7a2af05c3193a326c64c09bf8f39⟩,
⟨2981,0x34dd9d10a003a01c20db064830015209e04e026c1320870400180070030,12,0x25861de870e86f531d427188d00ba3325a400c5c3137f⟩,
⟨369,0xd37092c18009904381e40c0058,29,0xeaa174a3ae05d118462fda65405498f0412e8657c0be998832742af0c9b0b86326050649fb97321b7a05c479d8f39274a03b07b600fa⟩,
⟨381,0x6eab4d99d012583c01c00c004c81e40e0058,14,0x93784610e323120274978d1da43b806410f39274a5cc85c1160f⟩,
⟨381,0x1a6ed3667404960c004c821c0f2058,20,0x173c114c4cf0a7c129c5fb4ca8017d0ee42af05c100ec1ed803e872f0e5102e2583c57c9732⟩,
⟨1107,0x34dd9d0125830015209904381e40b0041,10,0x5cf0a602e644e54c9d193602fa03b072f0171⟩,
⟨1817,0xd3767404960da06002a013208703c81840b0041,3,0x26789e29991⟩,
⟨1107,0x1a6ece8092c18009904381e40b0041,4,0xe32114c0b89732⟩,
⟨1817,0x1a6ece8092c1800b004c821c0f2058,41,0x1878312c2720cc4859a1fa24d9c7e60fbc274a18ac801960f26fc5cc89ca93961cbc3b7476f993d26d430d04241931170e114c5cd8dbf1ed803e86410f391e0864e8c9b017d1dc239440b880ec⟩,
⟨381,0xd3767404960c004c821c0f2058,35,0x32cc4e082161aa835786960d760e322120c988b8708a665405cd8edd272c4e54c9e993a26fc64d80be8da62e6436fc79c800c1ed803e872f19401dc239440b880ec⟩,
⟨1107,0x1a6e12583681800a904c821c0f2058,11,0x2e785300b86272a64e8c9b193002fa03b072f0171⟩,
⟨1817,0xdebe9bb3a224b07802a01000790380160082024,17,0x9610cba664c5cd8eaa108e3cec31a93a5157864f476e8f04327464d8c980ee1⟩,
⟨2382,0x369da6ece8887432018c0a003f41d00d006002e81700b0054827012208804001e40ea020,15,0x528cb31918911d239e43720e8516283ce455e0b86327a64e8c9b1930⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨369,0x69b84960c004c821c0f2058,74,0xaa394ff24f83fa8a41912922c83a207460e741e1e2a54556094e2c7258e0c9098be31666178cc6189a31306264c4b189508ba3f387e804b4133c24a032b8af72e6019d49fb970308a630d09b5071903126118c1317ed32a03c1076e9396272a64f4c9d0abc326c2e18c98017d32803b847288e5e02e23cec641192d0c6a4e94076000c20063ce47b600fa⟩,
⟨381,0x33a024b07803681920c1054826410e060,11,0x52c4cc393681c8c3b842cc0bfb26e8583c2e1862b⟩,
⟨1107,0xce803c01c00c1054028010007903801800b0005,24,0x13103c3cb1109ff332635f4551886e115221e042481891dc664d8c230ef8327465407230de81c903b807708e4c⟩,
⟨1817,0x6f5b75397611208742f20da06082e81600a004d826410e08003c81c80e204001d00c005200a,14,0x1bd8f681a402d707d1904408ba034cbec18430018400c79c889d⟩,
⟨2382,0xdd56bc82f00e004001e40e407103401800b0038,4,0x1bb23a1454a0a9e⟩,
⟨2382,0xdd56bcb34422410e83c81b40c105d028013609904382000f207203881800b004001d00c005200a,17,0xd3085a5f6038c9843129c664c722062b32506514726137410f00610006089d⟩,
⟨2382,0x34d99d012584041b40c1054026410e07903881800b000a,34,0x69b8d611aa83da454f1657308c2a6cca8094e30e24da02d88d9f1c8c37a07090aa5113a21e04248997274a400c79c8f6c17f64dd0c948dbf2c1e2be42e1862b⟩,
⟨2497,0x6eaf647ac8d4de9bb3a024b054026410e07903901c40b0031,34,0x10b8d2c1eb235a473c0e6a04345b4c659907020dc26444cf000c1b7e170c315986926d04e54c9d137402e23ce45000a541e7603b06be984632a03db007d0ea3⟩,
⟨2656,0x1af4d638364192099,3,0x5be89bc937b⟩,
⟨2707,0x11206d82020ff07b03681820ba05b82c014009b04c8258080036,5,0x159413de2d70b171370⟩,
⟨2707,0x36479d012588904421b608083d81e00da066830416e0b004c821c0f2072038818006c030,33,0x121223d24e98a059507284c58042581745152611748370f3b1e724e947b60bfb26e04dd0b0785c30c5664a0c948ea330d261e4c3f98ae321e648050010a9⟩,
⟨1107,0x1a6ece8092c1b409904381e40c0058,58,0x4a68e931a403a348db112c22c627ac6af15811aec2a4cc50987230e216c45300cb3039c270485488121e1e21e06be8aa5329a61187518ef814a865409b40de71c904e589ca993a326c2538229817d1b4039247260f3b071403b000610031e723db007d13741b7e170c0b8862b⟩,
⟨2382,0x1a6cce8092c1e00da06082a413208704001e40c2058,40,0x1d0a39c45560a1814be2cd47b48b6c16b862b87e010cd1f983ae0cb118462fca6540765978d1e02661c504884e16c426fc9d290031e722fec9b8160f0b8618ac7728da61dc239446df88ba⟩,
⟨2382,0xce8092c1e00da06082a413208704001e40c2058,17,0x14b1330e61cc9ca85b132744df8c9b094e20063ce49ba160f0b8618ac7708e51⟩,
⟨2497,0x1af407983c010007903801840b0029,9,0x184632a0658876588a72f1a3c047728878⟩,
⟨2708,0xd7966884582240b003f41820bf05e02e814809904882000c205e02c014009a01b,14,0xac8150826c648146a391e9197e373c3488d070c884dc09ba187f⟩,
⟨2688,0x3699b200bc02000f206803081680b0038,3,0x34b85400a7e⟩,
⟨2688,0x1baad636740496101078036818209904381e40c2058,59,0x2a5067b98241ed06110c230a802e8a2db05ae104430ea61c46770cb51a4016c4771107020dc3e8c9400da5189051c476e0eb51da43b8079d8c820c6a4e948018bfb26e04dd0c94960f0b8618acca70ee610f061a4c57192026d027044249936327425386d30ee11b7e39447b60f39⟩,
⟨2974,0x1bab08083040f206803081680b0038,14,0x6918e971ac23da474296571afa2a7853f0aa315566118ca80f6c⟩,
⟨2708,0x1ac6ce8092c2020f006d030416009904381e40c2058,56,0x19ee2a507b4974516d82d706770cb51a4041c08370fa31e7618d49d28bfb26e04dd0c94960f0b8661a4c571920304c51c46d29875208861c42d88c48190418ac801926a11522e7877c0aab308c6540540087826d027044249936327425386d30ee11b7e39447b60f39⟩,
⟨2497,0xd636740496101078036818209904381e40c2058,23,0x10b454a04e911522e7877c0aab308c654054009c110f02124c9b193a0c5664a46d30ee11ca236fc4a70f6c⟩,
⟨2688,0x1babcd1089043a0c105e826410e061,3,0x8d8822000c⟩,
⟨2708,0x1ac7d4de7404962300c803c01c00da058028013209104382000fe07903081600a0038,24,0x1d0a39e4556137a1ad835d06608dcf1a0e33dc6760cb320e041b879c99401dc23b747289826308c65409cb193d⟩,
⟨2708,0x19d012584041e00da06082c013208703c81840b0038,51,0x32cc7f60cc519d81d083a0048c0f3a117454a0d2021c43ae0ccb9928328016bcc131950326c21245cd894e1ed862fc7da13701ed22d7054018710b6229806d30ee11ca236fc80199292c1e4da09ca8f3917f64e942e1862b272c64f44e09374⟩,
⟨2978,0x6b1f5362210db03f81fa0f007002e016e0b0056827413208704001e40e806803081680b0036,24,0x28ca4f8c4f48cb3225808587460d2c1d2e3c3c6b00d7d1e760030ca00ee11dba3944c2319501ed24e58c9e90a9⟩,
⟨2708,0x1a6ece8092c1b40b004c821c0f2058,74,0x961045d19d802f448388fb1a402c948710ac11d702e8836e93a60d7823c4a84140b2a7820485048ac315282cd47b4974516d82d7079d93a500182fecb079924325065004240fbf26e0170cc3c99202f546158ca8193610922e6c4a70f6c30e4628454018710b6229806d30ee11ca236fc315900326d04e5479c9396327a270407d00ec26e8114cc948171⟩,
⟨1107,0xd3767404960da04c821c0f2058,62,0x4e70f0f1024097c6be8595236c3ae0b4611c8196633b08551163042c355026c0d5e1a5810e8ac08d7615286284c5f987430e264d8c2318261f6816c4424995014c02e6c9cb1395327a27044a70da632803b8472884530b86583c6df93a50c5603b08018f39001e00307b600fa17f64dc09ba0171⟩,
⟨1429,0x36a1b2308083d81e40da064830416e0b0054826410e036,8,0x13d650d48dc10c7200642a4a6d1128⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨1429,0x69bb3a2101078036818209904381e40c0058,32,0x26fa276486a158128661654a6d08471e1e21e06be8aa5329a27ec7518ef814a83b846f38e481e763ce47b61395308c65409cb193d327464d8c981374⟩,
⟨2382,0x1a6e12583681600a904c821c0f2058,40,0x2cae291c7b1874232f434804ec9108286a36dc3d69367330e64b40060f6c272a6098c231950272c4dd076e8edf327a4df861a0c821e723c107708e510b2a05c407d00ec327464d8c980453⟩,
⟨2382,0xd37092c1b40a904c821c0f2058,40,0x196633047f4074a229a1e6887111a021ac4a0042594331aec253861a08ba190464b48019370272a6098ca81396327a4dd0ca0137e1e723c107708e510b2a05c407d00ec327464d8c980453⟩,
⟨1107,0x69b84960da04c821c0f2058,41,0xf3c21ba219c4cd899e13f6280033701e5332621c85cd88781d54211c4a701891e084df876e8ee11ca21654c2317db32a04e58c9e993a326c64c02298f3b1e7218d4076000c1ed803e89ba0171⟩,
⟨1429,0x34dd9d10bc04041e40f006082e813208703c81800b0040,26,0xa1a89eb137446e0894084b108e3c3c43c10a91afa2a944fd8ea314a83b846f38e481e76400c79c8f6c26e864e8c9b1930⟩,
⟨2382,0x3757b7dda76c8b643ac712587002020f206082e01600a003c81a40c205a02c00e006e005,18,0x73a0e901d0a2c945560b35148e29847b494262cae3d8ccbd0f3b1ed86118c2b1950⟩,
⟨2382,0xd37092c14009904381e40b0038,55,0x3a6073a17091d0a58b85560b481e1e42a44ea09fb129c665c79d800c2e1e3b7476f94a5320262547e70c3419043c10770884710962e6c7288595308c65409cb19422e664dd0b970bfb1b7a64e8c9b19301ed803e807610031e724dc00b886750c6a4e94b990453⟩,
⟨2382,0x69b84960a004c821c0f2058,79,0x33bc67e12c52d763fa8a93175f04c05868b8496862e8a5420a9e162e1690430885d9128215227505000ac71412253879d800f00185c0cb87941927a64f3c76f989730c46404c4a98b332286258c5f1899324262607e70c3419043c10770884710962e6c7288595308c65409cb19422e664dd0b970bfb1b7a64e8c9b19301ed803e807610031e724dc00b886750c6a4e94b990453⟩,
⟨2490,0x6df769db22d90ea6c3f81780b003f81fa0fa07903801b80bc04001e40c205a02c00e006e020,13,0x16cf1cf258686598e851e1a1ce45560a4714c23cecc9d1940⟩,
⟨2497,0x3757b22d63899849610107d038018207f0308160040011,10,0x65b0cef198a33dc3a0074209bc3db0c131950⟩,
⟨250,0x34dc24b04c821c0f2058,57,0x9ba141228004e08f692cae3ba8a1a045f24f21eb44a71914312c3f3861a084b108e3c105cd8edf1dba3b847288595308c6098ca81396327464d8ca11930279e19d49e994192e664fdcb99172e1b7a114c9ba137017f605c47b600fa200600306410f39325a18d49d280ec⟩,
⟨369,0x6b1f37597712588c02000f307803841b00a004001e40b0041,18,0x7af96951ed23d9c5000aaa175c2950bac0eca2f125e1cbb697651e023cec79c8abc⟩,
⟨1107,0x66e849610007903841920a004c824410c060,20,0x1efa4cc099a936d1c6c46648d112c323a64e947c78f91324e3e48c3898e51f1861b87c6937f⟩,
⟨369,0x1a6e125840018009904001e40c0058,37,0x19502fda3ae4388070f09681df422e045302e23cecc950f9115f064a4c940abc26fe3ce49a29988170e3e4c6df193a326c3e5007613a51f1664b4c3d0f8f2c1c649c7c900fa⟩,
⟨369,0xd37092c2000c004c81e40c0058,48,0x684468c156136d096856783be845c1c7a348022997aa32f85e24ca80f631dc22f805f48bde17ae05c479d992a15f064a4c94193d26fe3ce49a29988170e3e4c6df193a326c3e5007613a51f1664b4c3d0f8f2c1c649c7c900fa⟩,
⟨1107,0xd6384041e60f007081e40b0041,5,0xeca20825db4bb28f01⟩,
⟨1429,0x4960e106c034016c0b0050025c12208804301c40c0010,16,0x1c684cd49078f7d089a49188b89180274a649c7c9186731ca3e30c370f8d⟩,
⟨2382,0xdd569b84960c004c81e40c0058,61,0x166a2ce64fb822691c3231c38d09959333266a35786bb059526da46648d112c323a61df424a070f12bc36987700eb932903cec7c89871316462e8c728f8c15f064a4c94193d15784dfc79c9345274a3e2cc3d0f8f2c1c3db02298171331036f8c938f92325a2e1c7c9993a326c3e5007d00ec⟩,
⟨2490,0x19ba12583c81b00c90548280132086,6,0x8d191da26d43e3cc938f92⟩,
⟨369,0x69b84960c004c81e40c0058,39,0x35847b4998f2e9a2a785d50eaa13742aacc231950129c114c7b60171268a4dfccc40f3b1e724e940760f8b30f43e3cb070dbe325a64e8c9b0f94325264a0c938f9215782e1c7c980fa⟩,
⟨369,0x34dc24b06002640f2058,33,0x99e1edc1c408ed136a2fda3ae04169950332e2e6c9cb13951ca22f383c70e5e02e22af05c38f3901d83e4cb070dbe324e3e48c96993d327464d87ca00fa⟩,
⟨236,0x1a6e12582640f2058,41,0xedd060e0d2025108b410f0117041697db23a60d084dd195023464df49cb13950b844dd09b80171327a64a4c9d0af8325064d8c938f8b1f283e447c78f9201f403b079d8f39071464a8c96862b⟩,
⟨250,0xd36092c1e20e106482a4132087,7,0x43d4a5c14d715b02be4b079930⟩,
⟨369,0x1a6c12582a010006802080e0022005,9,0x17ea2fb01c2c06e84951092258857c9930⟩,
⟨1107,0x347c10007983c41c20da06482e814009b04c824410e060,4,0x1bee4b00b831765⟩,
⟨2382,0x1a6c12582a01000790390104022005,12,0x1cc85f9c44b88990e1605c424a8abc1092258857c9930⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1107,0x69b04960f307883841b00c9060026410e010,42,0x9fe9077314e5400c3390ad08ae11608cc90df217242e0b34974a26b261cc8e198bf316e5dc0bb884531f46410081d902c258011749d290032e6464a0c948ad815f2583cb8317651cbc5a509b09930⟩,
⟨1107,0x69b04960f3078838418009904381e40b200a,44,0x31d2645c71a961c27f24fa434880432fd25ea0bcf0beb2fae5f64bea97db01ba36547b6094e06521254274045312c4212407d13612d28397879d8f391b3c003057c8abc171464a0c9499301e025e14bc3978d⟩,
⟨2708,0x1a6c12583c41b00c90548280132087,8,0x1f7852e0a6b900315b02be4b079930⟩,
⟨2978,0x1a6c12583cc1e20e006c030014009904382000f2060,41,0x8c10d841f8035e09d71f76628cc398fa325881ff822e81f50fac03f40be096210922a5079d93a50018400c79c8abc171464a0c948ad815f2583c78097db2fda6540ca40d9f2e645e306df9930⟩,
⟨2978,0xd36092c1e60f1070036018009904382000f2060,15,0x5fb823087ad17442be455e0b8a2fda6540ca40d9f2e645e306df9930⟩,
⟨2990,0x3647a6c12584001e60f106c02c014009904381f80f8079,28,0x2cd23d588719918320062dc7d1903b2588117407e8a941e764e9400610031e725cc8c94192915b02be4b0799302e0c3c04bb29948⟩,
⟨501,0x69b04960f3078838018009904381e40c0059,38,0xc8f04c626ce27c8a6f94d701fa11845d701f51b2a2f785ef8f6c17445f6cca819481b3e3cec79c8d9e001836fcb990abc171464a0c948ad815f2583cc980f012f0a5e18bc3978c⟩,
⟨501,0x34d824b07983c418009904381e40b200a,25,0x128308ba118453e17ee2fd2349c3b90d631a942f380fa84531e023ce49d28dbf2c1e2be4b990abc171464a0c949930⟩,
⟨250,0xd36092c1e40f107483841920990438200082038,16,0x256c1174655175002e25a90b530eb80018583cc9419292d284d84c9800fa⟩,
⟨1107,0x33a024b07903c41d00e106c026410e079,45,0x147e2e82599871a16bb25de4fc4979959a2de264049ea18bd317662e8c8798e72e945d248e4935a22123cec72f135d21c84e98c3e10b826143ed09d2960f2b3c4d5c85690af233261d8cbc96942e64400c79c9361⟩,
⟨250,0x34d824b07903c41c20d804c821c0f2041,27,0x4fc471a8e0d31ce3db0ba8975001f45a90b530453274c466485c187c30ec65e49b096941cbc4e948018f392c1e5cc8c980abc⟩,
⟨2978,0x347c0f207883681b00c90500264122087,4,0x2076423496012c4⟩,
⟨2990,0x1ac612583c81c00d8054028013209004382000f2041,36,0x192c567867790dc09ac345c69000c501863910bd397d732a05fa8bf497e72fda3ae07848efc2fdc05c44a70f3900182af0424896215f2125422e9928325264c0c9b193a⟩,
⟨2708,0x358c24b07903c41800a004c821c0f2059,41,0x18fd2ae44d685ea96ab1c8865207b40beb32a03480bed80c701ba36545ef8bce175c125422e926a24d62e884b1084915283cec79c800c2e6464a0c948ad815f2583cc9800fa171464d8c9d0d9e⟩,
⟨2978,0x1baad36092c1e40f1070030013208704001e40c0011,15,0x2f14a5c094e2d5637a07220f3900182e2856c0af92c1e64c02749948⟩,
⟨250,0x358c24b078830013208704001e40b200a,57,0x12dc2b3c4c0464b069119de00b0cbc8c0109ac342869000c501860ca40c2081f15643bf074b0e841a4a358c6a50ba22f4e6108c1417d72fde6540bf517e92fd05f9cbf6870b19043ce40060ef1325236fcb990abc01f436783d684b508c22a500fa8af932602e28c9b193a⟩,
⟨2978,0x34dd9d012583c81e20e806002c015209904381e40c0041,3,0x65205e29954⟩,
⟨2990,0x1ac6d37092c1e20c0054826410e079,16,0x174452e0a6b8f3915b02be4b07993003ea2f3807d00ec07142e28c9b193a⟩,
⟨250,0xd6369b84960f1060026410e079,51,0x1f8046087d713fe23744d992dc0df44c0415286910cfc010cbf497a82f3c5f80cbc97d72fb25f5469000d10652031c4248bae1b30365407d04b509d011843d68a9403ea64a055e173215f264a45c51930326c64e879c838a0c6a3678076000c⟩,
⟨677,0x69bb3a024b07983c41800a904c821c0f2041,21,0x71d0f102678cb310f529ae400cb8317582eda5d94b4a0f3926c236806c080ec2e5c5e2007d0dbf⟩,
⟨2708,0x3757a6ed2067401e20e407083681b00d406002e81600a804d826410e08003c8180082010,33,0x8d50d8427f040904570d782978b3490df217242e075c17702e945d249ac90e330e662dc8160df71f4640ec22e90032fda6540c9419292d283ce49b08abc⟩,
⟨2990,0xd3767404960f3078830013208704001e4082011,32,0x19a61d838e870c32ba131024a8f3b1b3c00308018ef12fda6540bac176d2eca64a4b0799242d283ce49b08da01b0203b0b97178801f436fc55e02a5⟩,
⟨2708,0x69bb3a024b07983c418009904382000f2041,41,0x13ee274c59a485c0e352b0e61e8871987331d462dc9b594fc256c4adc95792b1152811745d713a51b3c5c18bac176d2eca583cc92192832525a5079c93611b403604076172e2f1003e86df82a5⟩,
⟨677,0x34dd9d012583cc1e20c004c821c0f2041,64,0x1a220fa41c606ce1eb210282bc86bc2b3c466485c09fc26ae61d842400cd01ba1254044895f08ba32cc6fb8e0f17d83d8c7b48d9517bc2f7c7b60a94054a4e946cf000c20065c18bc5993603ea0e28bd517c92fb66540bac176d2eca583c57c9924325064a4b4a0f3926c236806c080ec2e5c5e2007d0dbf⟩,
⟨2708,0x34dd9d012583c41c20c9054826410e040,3,0x43d45bc94d7⟩,
⟨677,0x1a6ece8092c1e60f1060026410e079,37,0x10df30e627f87d18a5e25805d28ba481ab1678228c4240a9432622e1c15293612d2836806c0960f1b7e4e94076000c20063ce4780972e2f105e24bed99502eb05db407d1765⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨881,0x34dc24b07983c41800a904c821c0f2060,18,0xcb394b51b781e20953099e06e2535c9d297582eda5d945c302a52d28391407d0f39⟩,
⟨2708,0x67441e60f107082e81600a8050026c13209104382000f2060,14,0x86f8f6b30e65d28ba48fa31bee3cec80197062e5c5d94b4a0f39⟩,
⟨2876,0xdd583f018008003c81c80d006002d01640820300138090030005,10,0xbf0d490b3635907b18ab519043ce4ca80abc⟩,
⟨2990,0x1babcdd65dc49623008003cc1c20d806803301920c0050022010e08003e0104070030,22,0x5000a1d2d762464b69869f22c41a408e18f691ebc59a47af9918317e62dcc9517062eca5e1cbf69950⟩,
⟨3011,0x1a6ece8e68c46214007083601920c0050026410003a01c00a404e021,9,0x8c00d841f8035d09fb0f584d5cc968b86⟩,
⟨2990,0x69b84960f3078830013209004382000f2060,39,0x2eb8ba48bc31c1e3d9c59e07b00e202be06df192810cc11743158d9e01d8400c78097ed15785a5079c818408c003746bd884706e25f6cca817582eda5d940060b86054a391407d192d⟩,
⟨2708,0x69b84960f3078830016009904382000f2060,43,0x383c59e16691b741ec08e186730ce22604c5f98b71528410081d8bae0c6a4e943158d9e01d8400cb830f0115785a5079c818408c003746bd884706e25f6cca817582eda5d940060b86054a391407d192d⟩,
⟨3013,0x3cc1c20d806803301920b00500264122087,9,0x11c32cd262fcc5b90402076400cb831765⟩,
⟨2708,0x34dc24b07983c41800b004c821c0f2060,42,0xc7499171c6a3d789fc93a6217061f0c3b0f5f2c1c11745e28e0f1ec63da45ef0bdf1ed82a509d28d9e01d85cb8b4a0f3908c003746bd884706e25f6cca817582eda5d940060b86054a391407d192d⟩,
⟨2990,0x34dc24b07983c418009904382000f2060,48,0x211462fcc5b90301c1e1ec459e059b1b7419cc33892af257019605d70c820c6a4e943158d9e01d83c04b9717ed2d283ce423000dd1c8a64b46bb07b0133c2a50bed99502eb05db407d176515782e186bd81840018211c1b882a5⟩,
⟨3029,0x37afa6ece8892c1e20da06803301920b1050026412208703901800b204101d00e0052027,20,0xf6242282cd98bf316e36e881806730ce24abc95c0c82325a18d49d2862b1b3c06100060d76⟩,
⟨881,0x1a6e12583cc1e20c004c821c0f2060,50,0xcb710b830c26208c3e18761ebe583822e8bd51c1e13d87b18f691b2e2f785ef8f6c175c01943d802f2133c2a5023000dd030835ec42383712d28391479c992d0c6a4e946cf00ec00183c04b9717db32a05d60bb680fa2eca2af05c302a5⟩,
⟨2708,0x69bb3a224b0a003c41b00c906002a414009904382000c205b,15,0x1bd425a09fb0edc117485f90671b78535c5c30dbe325a197431a93a5⟩,
⟨501,0x1a6e12583cc1e20c0050026410e079,52,0x21120f10c5f98b71b6a40ec95c12c400da018022e82f201b206104b08d7b108e2a5079c8d9e00185c18780978b2f1264d80fa838a2fb65fb4c030abc179c36386df192d0cba4e947b186651b020dc4076185032a018d45c302a52eb05db407d1765⟩,
⟨501,0xd37092c1e60f1060026410e079,26,0x50006f509bc12d03a204490f5a07d432e8d81179c0dc45c302a5304c5fb4ca817582f0e5db4bb2992d0c6a4e9407600fa⟩,
⟨677,0x33a024b07903c41b00c90548280132087,8,0x21a04d40a6b960f2e64649cc941929⟩,
⟨881,0x1a6ece8092c1e20e106002c014009904381e40c0041,27,0x3844c73871d0e184390baa975009881254c3b10da2d485a98655197908a65a5007d0abc2c1e5cc8c9202a503ea36780760f39⟩,
⟨2708,0x1a6ece8092c1e20c0058028013208704001e40c0041,38,0x67600bc0cfc5a40690069f326c657837d84c401fa1254bf697aa2074655cca80ec93290379c7240e4906e23cec9d2800c1de203e855e19292c1e5cc8c9202a503ea36780760f39⟩,
⟨2990,0x19d012583c81e20e106c030016209904382000f2041,16,0xef81c2485c110d256e61d8ac3957e32f2114cb4a0f391578583cb99099e⟩,
⟨2708,0xd3767404960f1060028013208704001e40c0041,47,0x200446e84130e281bec04b849532c8348022e891e22104ad8bf697db2f885ea8c3b187332a0439076499481abc379c7240e491b402eb86bb099e1528003077880fa157836fcb078af92e6464a0c9482a503ea36780760f39⟩,
⟨881,0xd3767404960f106002c014009904381e40c0041,37,0x13572b3c121826204952d2e658ccab994d1ec63da4ca80ec91df02fa06f38e481c920dc479d8ef1327a03e855e160f2e64649015281f51b3c3ce47b60bdf17bc365454a00ec⟩,
⟨2990,0x674049610007903c41c20c9058826410e07c,3,0x3d8c881110d⟩,
⟨677,0x69bb3a024b078830014009904381e40c0041,34,0x48f18762fb65f10bd510e432a03b246af0be81bce39207248da0175c35d84cf03711b2a2f787b60a94054a3cec79c8d9e01d83bc4c9e80fa03ea2af06df9732⟩,
⟨881,0xd37674049614006002a010004101c00c0050020,8,0xd8a19f8400869f11ba1c5037d8af9⟩,
⟨1158,0x69bb3a024b078830016009904381e40c0041,53,0x136d2b3c6548b4b96902d1c3480c3e187632c012187b48d9517be3db01b880d40e3a64d826200fd17443cec6cf00ec0018400c55e160f32481eb42308da02e6436fc7248ec91de23ce4ca68ef81bce07d4bd517c42f925fb4ca819481c904d8415280fa⟩,
⟨2708,0x1a6ece8092c2800f807403601800a104c821c10007002080e0060028,8,0xcfe276034f837112521bec37787ad⟩,
⟨2978,0x1af4d646a6f4dd9d0125847823811007903c41d00d806482c41520990438104040011,11,0x6548b48168e1a4061ec7ef995129684da8801960f⟩,
⟨2388,0xd646a6f3a02310e484402000ff07e83c81e20da06c035c1a80c906002e81620a8050826c132087,16,0x2908522ccb517632e9e56ecb8a0954317a62ec9b0899e311c62508861876⟩,
⟨677,0x34dd9d012583c418009904381e40c0041,60,0x26da5678ca916972d203480b3091c9238a2550c3e1876123c2e887b48d9517be3db054a193622c635584278d5e1a42035038e8d76133c1218bf697db2f925f10bd519501d9265206f38e481c92368023093610f5a0a94b99160f1b7e3cec9d28d9e01d800308018f391de203e80fa8abc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨1158,0x6eab58fa6ece8892c1e40f107082c014009904381e40c0041,59,0x480447491ed11804bcc9eb0af80fc062ec22e87b023920d2c43a16f7215e21984fd974a2e923db0872119921704c28af9103b26ba4d5c86c987621c465e470e818431ce61fcc2f8ea1108e4d6879b994c21b464f8ca40f3b325a0e289d28d9e01d800308018ef1327a2af0b4a0f39⟩,
⟨2334,0x24b07903c41c20b0054826410e079,3,0x3cdca6b8f39⟩,
⟨2388,0x69bb3a224b07903c41b00d006482c01500a004c821c082031,7,0x40ec8468af710cc2584c968847⟩,
⟨2978,0x1a6ece885002500f207883a41c20d806483001600a004c821c10003a01c00c0052010,13,0xbc332501bd422e89fb20764d5c3d816a81d705a500c2000c⟩,
⟨2978,0x69bb3a214009b04a01e40f107083001600a004d826410e08003c81800b204101d00c0052010,29,0xd940a921ec03670bc30d7464a037a857908ba27ec8cc90b820764d5cc3b19791c3a639c9ad0ba2325a36788018abc2d283ce40c2000c⟩,
⟨2978,0x1a6e12583c41c20c0058028013208704001e40c0041,34,0x12007ec11ba1bd438a073232ca03741a380d2174419601c50635274a003c55e17db2fca5fb4ca8048601f40610423800c12a82478b4a02a503ea36780760f39⟩,
⟨1158,0xd37092c1e20e106002c014009904381e40c0041,28,0x1e085d546f216a432c63f847b18f6910ec36545ef0bdf1ed82e88423891e2fb6654024316941b3c03b08018f3901f407d455e02a5⟩,
⟨2166,0x6d43647a6ece8892c1e20e806002c01520a004c821c0f2041,31,0x5d8cb0c071d09684c2c22e877a1ff24b6057b9730279e4f4ca0c93f72e066264c8c10c721f24680833936a325a4e946cf00ec20063ce40fa9948⟩,
⟨2388,0x34dd9d112583c81e20d806482c01500a004c821c082031,4,0x258825504330847⟩,
⟨2978,0x69bb3a22310a003601a00c906002c0140099043820008203a01c00a404e010,13,0x6c20d742300c9407e008ba27ec7dd903b26ae61d8c969003⟩,
⟨2990,0x1a6ece8892c28012807903c41d00d806803241800b0054028013208704001a0082038,15,0x7908389108317e2e88c34935a01ba1ec00c2000c108e19604aa0635⟩,
⟨3029,0x1b23d63e9bb3a224b07e83c81e20d105b02000f206801c00c0052024,18,0x55a0e8a14c21ed47a0969713f6567879d99472fb66118ca819482d1c5b4cb480f39⟩,
⟨3052,0x1b2305b82000f207201b80c0052024,6,0x73508590f6a5f6cca81948⟩,
⟨3269,0xd2067f737597712587d836c14007f03e01b00c005b828013e099044021c10004101c00d8060027,14,0x7dd168611e227ac3f60b3512321a7c31d06df0c6a4e943ff10a9⟩,
⟨3424,0x1b50d91e9bb3a39a310e863819c0c906002dc13c096048022010e08003f8104074038014809c04201b,15,0x3e6091e0e8d12161fdc46006480c8e1b0835d192d2fda6158ca81948⟩,
⟨399,0xd91eb234dd9d112583c41800b0050026410e08003c81c80d0041,57,0xcc5320235807ac969714002fb0c50986530e2468c86e90a926da2f5456c8f670e205838c94018f2da61174659969025885a385d706581e7664b431a900301f464bcc9b19302fda03743d809541b3c03b0bed995032902af00c2000c108e21d8ca68ef81d923bc40fa8f39⟩,
⟨399,0x69b84960f106002c014009904381e40c0041,45,0x8dd118014383f007f314005a5ccb18ab709ec3d8c7b48d9717bc2f7c7b6018f00ca0bc83d809540308659042388762fb66534ca80ec91df065206f38e481c92121879c86351b3c03b00060ef101f407d455e02a5⟩,
⟨1158,0xd3767444960f207883601920b10548280132087,25,0x2662b3c48f0c31114d2c145a40c3a187121ac65e486a86730cea527c8d01067296a4da8a6b8635274a400c007800c⟩,
⟨2166,0x3c81e20e907083601920b1050026410e060,17,0x11c32ce238348578e3523326394c5d18762ea25d38ac396a82d485a988019694⟩,
⟨2743,0xdd56bd74dd9d112584a02400da05401e40e006002080dc042018,11,0x108c32686a9069636987509948071418d49d28847⟩,
⟨2743,0xd7ae9bb3a224b0f003f01e20e106002a014009904001e40c005602a010406e030,29,0xdcf161038d42cd974a0cca2c4448a8f63156e1bd431a8ef11c3a5a509d28d9e2fb06054bf617ce302e612cc09859c01d8320879c862b⟩,
⟨2166,0x69b84960f1070830014009904381e40c0041,37,0x19481ec635705ef0f6c156e3558b7898ba2392357885789fb21c846649ab987632de65e470e98e726b421d8b4a192d274a400c07d099e1aec12180c782a503ea36780760f39⟩,
⟨2743,0x69bb3a224b09403c41b60b105401a0070005,5,0x12b803c819d431a93a5⟩,
⟨2990,0x69bb3a224b07882c40b6010,9,0x12b80cfa117432686a91b7c64b431a93a5⟩,
⟨399,0x34dc24b078830014009904381e40c0041,56,0x11e21ecc56c8e6a2c144934744110804b83fe0c3b187121c842a88b187b11abc056c6ab0da00b362eb855b87fe0f605f6cca80ec901aa65905f88de71c9021d80c20847090c35d84cf018f1e76320831a862b1b3c03b08018f39001e003077880fa03ea2af0c9782a5⟩,
⟨1158,0x358e24b07903c41b00d006002c01520a104c821c0f2060,32,0x1e6a598c92e9153279e19d49e9941927ee45808a8195c0c6a4e947eb091e316e62fcc80191832446254c2f1896311a62647e8936a20064d9ca6b8f39⟩,
⟨2029,0x1a6e12583c41b40c005802a413208703c8180082031,88,0xf82365446d17d00e5223001280e980f9c26d44d987ed0a9239e8baa854b1ac430846b21666182a1b386af16f6238a27ec85510af215215e48c913010d2018e8ca98da008ba11102249959325464b431a93a5001e003055e07ad117462fcc3b989530ea62647e8936a20064d9ca6b994d1df0379cbe217e52fda6030ca819481c9034809620cb32d1c33b0b480486031e03e86cf00ec1e7264d8c9802a51c9224780fa8981⟩,
⟨2166,0x92c3400e006d8300142090,3,0x4974a0c93f7⟩,
⟨1158,0x69b84960f106002c015209904381e40c0041,33,0xf5417bc2f7c7b604400fda656443b12c4090c5fb4ca69950311a3be0ca418991bce39207e8891e26ce4da8a6b8d9e01d8400c79c80fa03ea2af0152818f⟩,
⟨2029,0xd6383c41d20c902080a4022005,7,0x6540bed975801ba5a90b530eb8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨2334,0xdd569b84960f1070830016009904381e40c0041,63,0x58789de93a8268a5d68c8b187c1fc255c47f88f682dbe3f8c5f58bdf1ed81af831b80432fd25ea0bdc179e2fae5f64bea97db01ba3a84c9f0f3b0c6a4e946cf00ec20063bc4ca2993d03ea2af03d685920c565a506dc127a06520e289eb0af326964d3c3f68460031e64b44238486054a03e80060f39⟩,
⟨2334,0x69b84960f1070830016009904381e40c0041,33,0x134532d061f06ca910801ba5b7c7f197ed2fb61c30ca8091e0fda1180b4a192d274a3678076000c20063ce407d01f515781eb44238592090c18ac152818f⟩,
⟨3029,0x6b1c2000ff07e83c81e20e006c03401920b0044021c0c005a,13,0x172d1b405d54c8b0fe21fc255c47648ef11c90653477c0de7⟩,
⟨1158,0x34dc24b078830016009904381e40c0041,46,0x46e88c00a1c1f803f98a002d2e2f547b48d9717be3db003284400f600bc8bf697db0888112438e995001a865905f88de71c9024780c20592108e121879d992d0c563678076000c20063ce407d01f515780a943d6818f⟩,
⟨2334,0x69b84960f1068030015209904381e40c0041,11,0x653079c193e329065aca6b8f3901f407d41528486⟩,
⟨3269,0x6eab4dc24b078838418009904381e40c0041,58,0xb6413d027a65b2ccb78beb1ed81af865986372fd200d8bdc002d2fae5f64beb17d52fb6303006e8d2d1d42652079d8635274a36780760ef1327a07d455e193632601eb44cf0d76090c36e00c2032907141fb407d00da108e2478b4a0f39054a2bcc9a5934f08c0063cc96800c⟩,
⟨2334,0x34dc24b078838418009904381e40c0041,31,0x18e434f86be0e64365406e996f2fda5f6c38e9950198a1fb4423891e08c05a5079c992d0c6a4e94076000c01f407d455e02a50f5a063c4cf0486⟩,
⟨3269,0x34dc24b078830015209904381e40c0041,26,0x87e188b2b3c4974b0506730ce265ac95314b50c6a4e946cf00ec054a063c24319481d92379c7788e48123c03e80fa8f39⟩,
⟨399,0x1a6e12583c418009904381e40c0041,66,0xa9396de24c048f0920124d04c26280c3306df221010c08d61697073642a88b18f690f6235246af0bdf1ed8348403000651b401ff8220044905e42adc3d800d432c806104238cc50c9c5fb4bed97c40e3a654076499481bce392048f0d76133c12183d6818f054a64b431a80ec20063ce4007800c1de203e80fa8abc⟩,
⟨677,0x69bb3a024b07883001600a904c821c0f2041,37,0x81f15643a587420d28304e0dd81b984aa09502a50c2317ed32a065206c199571f782be46df8f3b19040e286cf10031de203e80fa8abc179c35286b1818f01d822e8a6b8f39⟩,
⟨1158,0x69b84960f106002c01520a004c821c0f2041,27,0x5fb4ca80928329012d06c1845d15ee36f48d10efd20ce64b407d0bce031e62607e893671b3c03b0801936a03ea535c79c82a5⟩,
⟨2334,0x1b22d37674449623007883001520a104c821c0f2041,23,0x6090bf5875432b665e42248dbd1b0c6500c968d9e01d803e80fa8abc1cbc2f380c794d71e7264d8c9807ad⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<102 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xfe01f803e807c00f601e803c807800ee01d803a807400e601c8038807000de01b8036806c00d601a8034806800ce0198032806400c60188030806000be017802e805c00b6016802c805800ae015802a805400a601480288050009e0138026804c009601280248048008e01180228044008601080208040 else 0x17e02f805e80bc017602e805c80b8016e02d805a80b4016602c805880b0015e02b805680ac015602a805480a8014e029805280a40146028805080a0013e027804e809c0136026804c8098012e025804a8094012602480488090011e0238046808c011602280448088010e02180428084010602080408080)) else (if page<4 then 0x1f603e407c00f701ec03d407a00f301e403c407800ef01dc03b44a700eb01d403a40b8997401d0039c07300e501c8038c07100e101c01fb406f80de01ba037006d80da01b265f806c00d701ac035406a00d301a4153006880d0019e033806680cc0196032806480c8018e031806280c40186030806080c0 else (if page<5 then 0x27404e409c0137026c04d409a0133026404c4098012f025c04b4096012b025404a40940127024c0494092012302440484090011f023c047408e011b1678046808c8118022e045808a8114022604480888110021e0438086810c021604280848108020e0418082810402060408080810001fe03f807e80fc else 0x2f405e40bb817602ea05d00b9817202e005bccac195a02dc05b40b6016b02d405a40b4016702cc05940b2016302c405840b0015f02bc05740ae015b02b405640ac015702ac05540aa015302a405440a8014f029c05340a6014b029405240a40147028c05140a20143028405040a0013f027c04f409e013b))) else (if page<9 then (if page<7 then 0x37606e80dc81b8036e06d80da81b4036606c80d881b0035e06b80d681ac035606a80d481a8034e06980d281a4034606880d081a0033e06780ce819c033606680cc99690330065c0cb01950328064c0c90191032006380c6818c031606280c48188030e06180c28184030606080c0818002fe05f8264817b else (if page<8 then 0x3f207e00fb81f603e807cc0f901f103e007bc0f701ed03d807ac0f501e903d0079c0f30df903ca07900f181e203c207800ef997a32d807780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8038e07180e281c4038607080e081c0037e06f80de81bc else 0x47408e411c0237046c08d411a0233046408c4118022f045c08b4116022b045408a41140227044c0894112022304440884110021f043a087010d821a0432086010b8216042a0850109821204220840107820e041a0830105820a041208201038206040a08101018202040208000ff81fe03fa07f00fd81fa)) else (if page<10 then 0x4f409e413c027704ec09d413a027304e409c4138026f04dc09b4136026b04d409a4134026704cc0994132026304c40984130025f04bc097412e025b04b4096412c025704ac095412a025304a40944128024f049c0934126024b049409241240247048c0914122024304840904120023f047c08f411e023b else (if page<11 then 0x5760ae815c82b8056e0ad815a82b405660ac815882b0055e0ab815682ac05560aa815482a8054e0a9815202a305440a84150029f053c0a7414e029b05340a6414c0297052c0a5414a029305240a44148028f051c0a34146028b05140a241440287050c0a14142028305040a04140027f04fc09f413e027b else 0x5f60be817c82f805ee0bd817a82f405e60bc817882f005de0bb817682ec05d60ba817482e805ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b4816882d0059e0b3816682cc05960b2816482c8058e0b1816282c405860b0816082c0057e0af815e82bc)))) else (if page<18 then (if page<15 then (if page<13 then 0x6760ce819c8338066e0cd819a833406660cc81988330065e0cb8196832c06560ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06160c281848308060e0c18182830406060c08180830005fe0bf817e82fc else (if page<14 then 0x6f60de81bc837806ee0dd81ba837406e60dc81b8036f06dc0db41b6036b06d41c641b4836806ce0d981b2836406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a08340067e0cf819e833c else 0x7760ee81dc83b8076e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398072e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388070e0e181c2838407060e081c0838006fe0df81be837c)) else (if page<16 then 0x7f60fe81fc83f807ee0fd81fa83f407e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c407860f081e083c0077e0ef81de83bc else (if page<17 then 0x87410e421c0437086c2e8821a8434086610c82188430085e10b8216842c085610a82148428084e10982128424084610882108420083e107820e841c0836106820c8418082e105820a8414082610482088410081e1038206840c081610282048408080e1018202840408061008200840007fe0ff81fe83fc else 0x8ee11d823a847408e611c8238847008de11b8236846c08d611a8234846808ce1198232846408c61188230846008be117822e845c08b6116822c845808ae1158cab8455195411482288450089e1138226844c089666382ca8bae089411242240447088c1114222044308841104220043f087c10f421e043b))) else (if page<21 then (if page<19 then 0x96212c025784ae095a154025604ab095412a425404a7094c129425204a309441284250049f093c127424e049b0934126424c0497092c125424a049309241244248048f13821238246848c0afa122c245195b2fdc65c424499810910121c242848409061208240848008fe11f823e847c08f611e823c8478 else (if page<20 then 0x9e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135426a04d309a4134426804cf099c133426604cb0994132026384c6098a131026184c20982130025f84be097a12f025d84ba097212e025b84b6096a12d025984b2 else 0xa6614c829885300a5e14b8296852c0a5614a829485280a4e149829285240a46148829085200a3e147828e851c0a36146828c85180a2e145828a85140a26144828885100a1e1438286850c0a16142828485080a0e141828285040a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427a04f3)) else (if page<23 then (if page<22 then 0xaea15d02b985720ae215c02b7856e0ada15b02b5856a0ad215a02b385660aca15902b185620ac215802af855e0aba15702ad855a0ab215602ab85560aaa15502a985520aa2153c2a7054d0a9615282a485480a8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c85380a6e14d829a8534 else 0xb6e16d82da85b40b6616c82d885b00b5e16b82d685ac0b5616a82d485a80b4e16982d285a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca05930b2416442c8058f0b1c16342c6058b0b1416242c405870b0c16142c205830b0416042c0057f0afc15f02bd857a0af215e02bb8576) else (if page<24 then 0xbee17d82fa85f40be617c82f885f00bde17b82f685ec0bd617a82f485e80bce17982f285e40bc617882f085e00bbe17782ee85dc0bb617682ec85d80bae17582ea85d40ba617482e885d00b9e17382e685cc0b9617282e485c80b8e17182e285c40b8617082e085c00b7e16f82de85bc0b7616e82dc85b8 else 0xc6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c36186830c86180c2e185830a86140c26184830886100c1e1838306860c0c16182830486080c0e181830286040c06180830086000bfe17f82fe85fc0bf617e82fc85f8))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then 0xcee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce199833286640cc6198833086600cbe197832e865c0cb6196832c86580cae195832a86540ca6194832886500c9e1938326864c0c96192832486480c8e191832286440c86190832086400c7e18f831e863c0c7618e831c8638 else (if page<27 then 0xd701adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c346868c0d161a2834486880d0e1a1834286840d061a0834086800cfe19f833e867c0cf619e833c8678 else 0xdec1bd437a06f30de41bc437806ef0ddc1bb437606eb0dd41ba437406e70dcc1b9437206e30dc41b841b886e00dbe1b7836e86dc0db61b6836c86d80dae1b5836a86d40da61b4836886d00d9e1b3836686cc0d961b2836486c80d8e1b1836286c40d861b0836086c00d7e655435f06bd0d781aec35d06b9)) else (if page<29 then 0x33061ccc39907310e601cbc397072d0e581cac39507290e5029f06e707270e4c1c9439207230e441c84390071f0e3c1c7438e071b0e341c6038b87160e2a1c5038987120e221c40387870e0e1a1c30385870a0e121c20cb407070e0c1c1438207030e041c0438006ff0dfc1bf437e06fb0df41be437c06f7 else (if page<30 then 0xedc1db43b6076b0ed41da4cb687680ece1d983b287640ec61d883b087600ebe1d783ae875c0eb61d683ac875817861d5c3ab0b610eaa1d503a987520ea21d403a7874e0e9a66303a6074b0e941d243a407470e8c1d143a207430e841d043a0073f0e7c1cf439e073b0e741ce439c07371f3e1cd839a8734 else 0xf5a1eb03d587aa0f521ea03d387a60f4a1e905d807a30f441e843d0079f0f3c1e743ce079b0f341e643cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c6078b0f141e243c407870f0c1e143c207830f041e043c0077f0efc1df43be077b0ef41de43bc07770eec1dd43ba07730ee41dc43b8076f))) else (if page<34 then (if page<32 then 0xfdc1fb03f587ea0fd21fa03f387e60fca1f903f187e20fc21f803ef87de0fba1f703ed87da0fb21f603eb87d60faa1f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c20f821f003df87bd0f781eec3dd07b90f701edc3db0bec0f6a1ed03d987b20f621ec03d787ae else (if page<33 then 0x105a20b0415882a105220a04db8827104c2094412082310442084410081f103c223c40e881c1036206840c8818102e205840a8814102620484088810101e2038406080b101420244040807100c201440208031004200440007ff0ffc1ff43fe07fb0ff41fe43fc07f70fec1fd43fa07f30fe41fc43f807ef else 0x10d821ac435086910d0219c433086510c8218c431086110c0217c42f068e10ba217042d885a10b2216042b885610aa2150429885210a22140427884e109a2130425884a109221204238846108a211042188421082210041f883e107a20f041d883a107220e041b8836106a20d04198832106220c0417882e)) else (if page<36 then (if page<35 then 0x115822ac45508a91150229c45308a51148228c45108a11140227c44f089d1138226c44d08991130225c44b08951128224ccb2089211222240447088d1118222c5cd888a111222204438886110a221044188821102220043f887e10fa21f043d887a10f221e043b887510e821cc439087110e021bc437086d else 0x11d823ac47508e911d0239c47308e511c8238c47108e111c0237c46f08dd11b8236c46d08d911b0235c46b08d511a8234c46908d111a0233c46708cd1198232c46508c91190231c46308c51188230c46108c1118022fc45f08bd117822ec45d08b9117022dc45b08b5116822cc45908b1116022bc45708ad) else (if page<37 then 0x125624a84948928124e24984928924124624884908920174a247c48e891c1236246848c8918122e245848a8914122624484888910121e2438486890c1526242c48509091210241c48309051208240c4810901120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47908f111e023bc47708ed else 0x12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af895e12ba25704ad895a12b225604ab895612aa254c4a9095112a0253c4a6894c129625284a48948128e25184a28944128625084a08940127e24f849e893c127624e849c8938126e24d849a8934126624c84988930125e24b8496892c)))) else (if page<44 then (if page<41 then (if page<39 then 0x135826ac4d509a91350269c4d309a51348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c909911320263c4c7098d1318262c4c509891310261c4c309851308260c4c10981130025fc4bf097d12f825504bd897a12f225e04bb897612ea25d04b9897212e225c04b7896e else (if page<40 then 0x13de27b84f689ec13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d813ae27584ea89d413a627484e889d0139e27384e689cc139627284e489c8138e27184e289c4138627084e009bf137c26f44de09bb137226e04db09b5136826cc4d909b1136026bc4d709ad else 0x145e28b85168a2c145628a85148a28144e28985128a24144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10141e28385068a0c141628285048a08140e28185028a04140628085008a0013fe27f84fe89fc13f627e84fc89f813ee27d84fa89f413e627c84f889f0)) else (if page<42 then 0x14de29b85368a6c14d629a85348a6814ce29985328a6414c629885308a5f14bc297452e0a5b14b4296452c0a5714ac295452a0a5314a429445280a4f149c29345260a4b149465845248a48148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d851a8a34146628c85188a30 else (if page<43 then 0x155e2ab8cbb0aad15582aac5550aa915502a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d0a9915302a5c54b0a9515242a44cb10a90151e2a385468a8c15162a28ccb8a89173c2a205438a86150a2a105418a82150229fc53f0a7d14f629e853c8a7814ee29d853a8a7414e629c85388a70 else 0x15dc2bb45760aeb15d42ba45740ae715cc2b945720ae315c42b845700adf15bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb159430785648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae85d18ab915702ad855a8ab415662ac85588ab0))) else (if page<47 then (if page<45 then 0x165a2cb05958b2a16522ca05938b26164a2c905918b2216422c8058f8b1e163a2c7058d8b1a16322c6058b8b16162a2c50589995616242c445880b0f161c2c345860b0b16142c245840b07160c2c145820b0316042c045800aff15fc2bf457e0afb15f42be457c0af715ec2bd457a0af315e42bc45780aef else (if page<46 then 0x16da2db05b58b6a16d22da05b38b6616ca2d905b18b6216c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d3c5a70b4d16982d2c5a50b49169066345a30b4516882d0c5a10b4116802cfc59f0b3d1676627059d0b3916702cdcb338b36166a2cd05998b3216622cc05978b2e else 0x175a2eb05d58baa17522ea05d38ba617482e845d00b9f33102e745ce0b9a17322e605cb8b96172a2e505c98b9217224c405c80b8f171c2e345c60b8b17142e245c40b87170c2e145c20b8317042e045c00b7f16fc2df45be197d16f665c05bd0b7916f02ddc5bb0b7516e82dcc5b90b711caa2dc05b78b6e)) else (if page<49 then (if page<48 then 0x17ce2f985f28be417c62f885f0997817720a946bd091e254212185f0197f17be2f785ee8bdc17b62f685ec8bd817ae2f585ea0bd317a42f445e80bcf1e6c2f385e68bcc17962f285e48bc8178e2f180bc018f330a2f105e10bc117802efc5df0bbd17782eec5dd0bb8176e2ed85da8bb417662ec85d88baf else 0x185230a06138c26184a30906118c221842308060f8c1d1838306c60d0c191830305c60b0c151828304c6090c111820303c6070c0d1818302c6050c091810301c6030c051808300c6010c0118002ffc5ff0bfd17f82fec5fd0bf917f02fdc5fb0bf517e82fcc5f90bf117e02fbc5f70bed17d62fa85f48be8) else (if page<50 then 0x18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c5218a231406278c4e189a31306258c4a189231206238c46188a31106218c421882310061f8c3e187a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a else 0x195232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a1932326064b8c96192a32506498c92192232406478c8e191a32306458c8a191232206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a)))))) else (if page<76 then (if page<63 then (if page<57 then (if page<54 then (if page<52 then 0x19d433a46740ce719cc33946720ce319c433846700cdf19bc3374cbb8cdc19b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccc199633286648cc8198e33186620cc3198433046600cbf197c32f465e0cbb197432e465c0cb7196c32d465a0cb3196432c46580caf195c32b46560cab else (if page<53 then 0x1a5434a46940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a0d131a2434446880d0f1a1c34346860d0b1a1434246840d071a0c34146820d031a0434046800cff19fc33f467e0cfb19f433e467c0cf719ec33d467a0cf319e433c46780cef19dc33b46760ceb else 0x1ad635a86b48d681ace35986b28d641ac635886b08d5f1abc35746ad8d5a1ab235606ab998f1aac35546aa0d531aa435446a80d4f1a9c35346a60d4b1a9435246a40d471a8c35146a20d431a8435046a00d3f1a7c34f469e0d3b1a7434e469c0d371a6c34d469a0d331a6434c46980d2f1a5c34b46960d2b)) else (if page<55 then 0x1b5436a46d40da71b4c36946d20da31b4436846d00d9f17aa36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d80216003b0cb98d7f1afa35f06bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c else (if page<56 then 0x101a37ac6f50de91bd0379c6f30de51bc637886f08de01bbe37780be0ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd11ba0373c6e68dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc01b7e36f86de8dbc1b7636e86dc8db81b6e36d86da0db31b6436c46d80daf1b5c36b46d60dab else 0x1c50389c7130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e01332005f4cae0e001bfe35f86ff0dfd1bf837ec6fd19941bec37d46fa0df31be437c46f80def1bdc37b46f60503))) else (if page<60 then (if page<58 then 0x1cd0399c7330e651cc8398c7310e611cc0397c72f0e5d1cb8396c72d0a801cb2396072b8e561ca8394c7290e511ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e351c6838cc7190e311c6038bc7170e2d1c5838ac7150e29 else (if page<59 then 0x1d503a9c7530ea51d483a8c7510ea11d403a7c74f0e9d1d383a6c74d0e991d303a5c74b0e951d283a4c7490e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e811d0039fc73f0e7d1cf839ec73d0e791cf039dc73b0e751ce839cc7390e711ce039bc7370e6d1cd839ac7350e69 else 0x1dcc3b947720ee31dc43b847700edf1dbc3b7476e0edb1db43b6476c0ed71dac3b5476a0ed31da4661c7688ed01d9e3b387668ecc1d963b287648ec833163b1c7630ec51d883b0c7610ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb41d663ac87588d7b1d603abc7570ead1d583aac7550ea9)) else (if page<61 then 0x1e503c9c7930f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f191e303c5c78b0f151e283c4c7890f111e203c3c7870f0d1e183c2c7850f091e103c1c7830f051e083c0c7810f011e003bfc77f0efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba47740ee7 else (if page<62 then 0x1ed83dac7b50f691ed03d9c7b30f651ec83d8c7b10f611ec03d787ae8f5c1eb63d687ac8f581eae3d547a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f421e823d0079f8f3e1e7a3cec79d0f3908a603e80fa8f351e683ccc7990f311e603cbc7970f2d1e583cac7950f29 else 0x1f543ea47d40fa71f4c3e947d20fa31f443e847d00f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f921f223e407c78f8e1f1a3e307c58f8a1f1208787c40f871f0c3e147c20f831f043e047c00f7f330026e87bf0f7d1ef83dec7bd0f791ef03ddc7bb0f751ee83dcc7b90f711ee03dbc7b70f6d)))) else (if page<69 then (if page<66 then (if page<64 then 0x1fd43fa47f40fe71fcc3f947f20fe31fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd21fa23f407e78fce1f9a3f307e58fca08a83f247e40fc71f8c3f147e20fc31f843f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf1f5c3eb47d60fab else (if page<65 then 0x205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1017202c405480a101320244044808100f201c4034806100b201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb else 0x20d641a8834906820ce4198832906420c64188830906020be417882e905c20b6416882c905820ae415882a905420a641488289050209e4138826904c209641288249048208e4118822904420864108820103f207c40f481e103b178a40e481c103732ea40d881a9034206640c88189030205e40b8816902b)) else (if page<67 then 0x215642a885490a8214e429885290a42146428885090a0213e427884e909c2136426884c9098212e425884a9094212642488489090211e4238846908c211642288449088210e4218842908421064208840908020fe41f883e907c20f641e883c907820ee41d883a907420e641c8838907020de41b8836906c else (if page<68 then 0x21e043bc87710ed21d843ac87510e921d0439c87310e521c8438887090e021be437886e90dc21b6436086b90d621aa435086990d221a2433c86710cd2198432c86510c92190431c8630efd218a431086190c22182430085f90be217a42f085d90ba217042dc85b10b5216842cc85910b1215e42b885690ac else 0x225a44b0895912a225244a08939126224a449089191222242448088f911e223a447088d911a2232446088b9116222a4450889911222224440887910e2218442c885110932f244208839106220a44109b411032202440087f90fe21fa43f087d90fa168e43e487c10f721ec43d46fc197221e843cc87910f1))) else (if page<72 then (if page<70 then 0x22da45b08b5916a22d245a08b3916622ca45908b1916222c245808af915e22ba45708ad915a22b245608ab915622aa45508a9915222a245408a7914e229a45308a5914a229245208a39146228a45108a191422282450089f913e227a44f089d913a227244e089b9136226a44d08999132226244c0897912e else (if page<71 then 0x235a46b08d591aa235246a08d391a6234a46908d191a2234246808cf919e233a46708cd919a233246608cb9196232a46508c99192232246408c7918e231a46308c5918a231246208c39186230a46108c19182230246008bf917e22fa45f08bd917a22f245e08bb917622ea45d08b9917222e245c08b7916e else 0x23da47b08f591ea23d247a08f391e623ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb91d623aa47508e991d223a247408e791ce239a47308e591ca239247208e391c6238a47108e191c2238247008df91be237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d791ae)) else (if page<74 then (if page<73 then 0x245a48b0915922a245248a09139226244a489091192222442488090f921e243a487090d921a2432486090b9216242a4850909921224224840907920e241a4830905920a241248209039206240a48109019202240248008ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d08f991f223e247c08f791ee else 0x24d849ac935126924d0499c933126524c8498c931126124c0497c92f087624ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a249249209239246248a491092192422482490091f923e247a48f091d923a247248e091b9236246a48d09199232246248c0917922e) else (if page<75 then 0x255a4ab095592aa25524aa095392a6254a4a9095192a225404a7c94f129d25384a6c94d129925304a5c94b129525284a4c949129125204a3c947128d25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b127524e849cc939127124e049bc937126d else 0x25da4bb097592ea25d24ba097392e625ca4b9097192e225c24b8096f92de25ba4b7096d92da25b24b6096b92d625aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae))))) else (if page<89 then (if page<82 then (if page<79 then (if page<77 then 0x265a4cb0995932a26524ca09939326264a4c90991932226424c8098f931e263a4c7098d931a26324c6098b9316262a4c50989931226224c3c987198a261a4c30985930a26124c209839306260a4c10981930226024c0097f92fe25fa4bf097d92fa25f24be097b92f625ea4bd097992f225e24bc097792ee else (if page<78 then 0x26e24dc09b7936e26da4da89b4936726cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4997932e else 0x27604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd139927304e5c9cb139527284e4c9c9139127204e3c9c7138d27184e2c9c5138927104e1c9c3138527084e0c9c1138114c04e009bf937e26fa4df09bd937a26f24de09bb937626ea4dd09b99372)) else (if page<80 then 0x27e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a81ef89e993d227a24f409e793ce279a4f309e593ca27924f209e393c627884f0c9e113c127804efc9df13bd27784eec9dd13b927704edc9db13b527684ecc9d913b1 else (if page<81 then 0x286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f1 else 0x28e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431))) else (if page<85 then (if page<83 then 0x295e52b8a5694ac295652a8a5494a8294e5298a52997b2948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca391471 else (if page<84 then 0x29e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c05378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0 else 0x2a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f1)) else (if page<87 then (if page<86 then 0x2ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca991531 else 0x2b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957d2af855ecabd15792af055dcabb15752ae855ccab91571) else (if page<88 then 0x2be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b2 else 0x2c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f2)))) else (if page<95 then (if page<92 then (if page<90 then 0x2ce659c8b3896702cde59b8b36966c2cd659a8b3496682ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1b96362c6a58d0b199632 else (if page<91 then 0x2d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a9674 else 0x2de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b4)) else (if page<93 then 0x2e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f4 else (if page<94 then 0x2ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a9734 else 0x2f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba9774))) else (if page<98 then (if page<96 then 0x2fe85fccbf917f12fe05fbcbf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b4 else (if page<97 then 0x306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f5 else 0x30ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835)) else (if page<100 then (if page<99 then 0x316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b9876 else 0x31ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7) else (if page<101 then 0x326c64d4c9a1933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f7 else 0xca8194f329c6534ca6194b32946524ca41947328c6514ca2194332846504ca0193f327c64f4c9e193b327464e4c9c1937))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 26, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6490) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6481, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank70611) j)) : ∀ i<6490, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
